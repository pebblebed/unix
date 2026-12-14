-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir

/-! Rename (PEB-1060). One name-lock section, including both final
searches. Reuse the source record, so even on a full mount there
is no allocation or other fallible operation after the first cut. -/

set_option warningAsError true

namespace Files.TmpfsDir.Rename
open Model Concurrency.Adaptive.Spec

def scanStep (name len nm : String) : Stmt := seqs [
    .call s!"ok = tmpfs_name_eq(cur, {name}, {len})" (seqs [
      .load "k" (enameOf (v "cur")),
      .ite (.eq (v "k") (v nm)) (.assign "ok" (.lit 1)) (.assign "ok" (.lit 0))]),
    .ite (.eq (v "ok") (.lit 0))
      (.seq (.assign "prev" (v "cur")) (.load "cur" (enextOf (v "cur")))) .skip]

def searching : Cond := .and (.ne (v "cur") NONE) (.eq (v "ok") (.lit 0))

def scan (dir name len nm : String) : Stmt := seqs [
  .assign "prev" NONE, .assign "ok" (.lit 0),
  .load "cur" (dheadOf (v dir)),
  .«while» searching (scanStep name len nm)]

/-- Up to the root or the forbidden node. -/
def climb : Stmt :=
  .«while» (.and (.ne (v "p") NONE) (.ne (v "p") (v "stop"))) (seqs [
    .load "q" (parentOf (v "p")),
    .ite (.eq (v "q") (v "p")) (.assign "p" NONE) (.assign "p" (v "q"))])

def cut : Stmt := seqs [
  .load "nx" (enextOf (v "cur")),
  .ite (.eq (v "prev") NONE)
    (.xchg "_" (dheadOf (v "d")) (v "nx"))
    (.xchg "_" (enextOf (v "prev")) (v "nx"))]

def publish : Stmt := seqs [
  .call "tmpfs_ent_name(cur, dn, dl)" (.xchg "_" (enameOf (v "cur")) (v "dnm")),
  .load "c" (dnextcOf (v "dd")),
  .xchg "_" (dnextcOf (v "dd")) (.add (v "c") (.lit 1)),
  .xchg "_" (ecookieOf (v "cur")) (v "c"),
  .load "nx" (dheadOf (v "dd")),
  .xchg "_" (enextOf (v "cur")) (v "nx"),
  .xchg "_" (dheadOf (v "dd")) (v "cur")]

def linkDelta (x : String) (inc : Bool) : Stmt :=
  .seq (.load "c" (nlinkOf (v x)))
    (.xchg "_" (nlinkOf (v x)) (if inc then .add (v "c") (.lit 1) else .sub (v "c") (.lit 1)))

def reparent : Stmt := seqs [
  vnodeGet "dd", linkDelta "dd" true,
  .xchg "_" (parentOf (v "x")) (v "dd"),
  linkDelta "sd" false]

def retire : Stmt := seqs [
  .xchg "_" (enodeOf (v "removed")) NONE,
  linkDelta "nd" false,
  .ite (.eq (v "ds") LIVE)
    (seqs [.xchg "_" (dstateOf (v "nd")) DEAD, linkDelta "nd" false, linkDelta "dd" false])
    .skip]

/-- A second source scan after cutting the victim also handles the
case where the victim immediately preceded the source in one list. -/
def splice : Stmt := seqs [
  .ite (.ne (v "cur") NONE) (.seq (.assign "d" (v "dd")) cut) .skip,
  .assign "d" (v "sd"), scan "sd" "sn" "sl" "snm", cut, publish]

def finish : Stmt := seqs [
  .ite (.ne (v "removed") NONE) retire .skip,
  .ite (.and (.eq (v "ds") LIVE) (.ne (v "sd") (v "dd")))
    (seqs [reparent, .assign "drop" (v "sd")]) .skip,
  vnodeGet "x", .assign "moved" (v "x")]

def move : Stmt := seqs [.assign "removed" (v "cur"), splice, finish]

/-- A refusal ends the decision before any change. -/
def guard (c : Cond) (e : String) (no : Nat) (next : Stmt) : Stmt :=
  .ite c (.assign "er" (.sym s!"ERR({e})" (2^64 - no))) next

def walk (kind dir node err : String) (no : Nat) : Stmt :=
  .ite (.eq (v kind) LIVE) (seqs [
    .assign "p" (v dir), .assign "stop" (v node), climb,
    guard (.ne (v "p") NONE) err no .skip]) .skip

def inspect : Stmt := seqs [
  .load "busy" (.at "mounted" (v "x")),
  .assign "state" (.lit 0), .assign "covered" (.lit 0), .assign "nx" NONE,
  .ite (.ne (v "nd") NONE) (seqs [
    .load "state" (dstateOf (v "nd")),
    .load "covered" (.at "mounted" (v "nd")),
    .load "nx" (dheadOf (v "nd"))]) .skip]

def commit : Stmt :=
  .ite (.eq (v "er") (.lit 0)) (
    guard (.and (.ne (v "nd") NONE) (.lt (v "ds") (v "state"))) "EISDIR" 21 <|
    guard (.and (.ne (v "nd") NONE) (.lt (v "state") (v "ds"))) "ENOTDIR" 20 <|
    guard (.or (.ne (v "busy") (.lit 0)) (.ne (v "covered") (.lit 0))) "EBUSY" 16 <|
    guard (.ne (v "nx") NONE) "ENOTEMPTY" 39 move) .skip

def decideMove : Stmt :=
  guard (.and (.ne (v "cur") NONE) (.ne (v "noreplace") (.lit 0))) "EEXIST" 17 <|
  guard (.and (.eq (v "ds") (.lit 0)) (.ne (v "slash") (.lit 0))) "ENOTDIR" 20 <|
  .ite (.ne (v "x") (v "nd")) (seqs [
    walk "ds" "dd" "x" "EINVAL" 22,
    .ite (.eq (v "er") (.lit 0)) (seqs [inspect, walk "state" "sd" "nd" "ENOTEMPTY" 39, commit]) .skip]) .skip

def validate : Stmt := seqs [
  .load "x" (enodeOf (v "cur")), .load "ds" (dstateOf (v "x")),
  .load "state" (dstateOf (v "dd")),
  guard (.ne (v "state") LIVE) "ENOENT" 2 (seqs [
    scan "dd" "dn" "dl" "dnm",
    .ite (.ne (v "cur") NONE) (.load "nd" (enodeOf (v "cur"))) .skip,
    decideMove])]

def locked : Stmt :=
  .seq (scan "sd" "sn" "sl" "snm") (guard (.eq (v "cur") NONE) "ENOENT" 2 validate)

def body : Stmt := seqs [
  .assign "er" (.lit 0), .assign "nd" NONE, .assign "moved" NONE,
  .assign "drop" NONE, .assign "removed" NONE,
  lockT absAcquire, locked, unlockT absRelease,
  .ite (.ne (v "drop") NONE) (vnodePut "drop") .skip,
  .ite (.ne (v "moved") NONE)
    (.call "tmpfs_renamed(sd, dd, moved, removed, nd)" (seqs [
      vnodePut "moved", .ite (.ne (v "removed") NONE)
        (.seq (vnodePut "nd") (entFree "removed")) .skip])) .skip]

def prog : List Instr := compile body 0

end Files.TmpfsDir.Rename
