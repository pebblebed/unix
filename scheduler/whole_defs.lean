-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.wakelist

/-!
# scheduler/whole_defs.lean

What scheduler/whole2.lean builds the loop's real program with:
renaming a statement's locals and words (`Stmt.ren`), the renamings
of the run queue's bodies into the loop's namespace (`renE`, `renP`),
the wake list's drain with its enqueue a parameter and its push
(`drainWith`, `pushR`, each scheduler/wakelist.lean's statement
renamed: `drain_is`), and replacing the bodies of a statement's
calls (`Stmt.recall`).

These were scheduler/whole.lean's, the first family's program (the
loop over the singly linked run queue), and keep its namespace so
that nothing built on them changed when that family was deleted
(2026-11-12; PLAN.md, "In flight").
-/

set_option warningAsError true

namespace Scheduler.Whole
open Model

/-! ## Renaming a statement's locals and words -/

def Expr.ren (f : String → String) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var (f x)
  | .add a b => .add (Expr.ren f a) (Expr.ren f b)
  | .mul a b => .mul (Expr.ren f a) (Expr.ren f b)
  | .cpu => .cpu
  | .sym s v => .sym s v
  | .mod a b => .mod (Expr.ren f a) (Expr.ren f b)
  | .sub a b => .sub (Expr.ren f a) (Expr.ren f b)

def Ref.ren (f w : String → String) (r : Ref) : Ref :=
  { name := w r.name, idx := r.idx.map (Expr.ren f) }

def Cond.ren (f : String → String) : Cond → Cond
  | .tt => .tt
  | .eq a b => .eq (Expr.ren f a) (Expr.ren f b)
  | .ne a b => .ne (Expr.ren f a) (Expr.ren f b)
  | .lt a b => .lt (Expr.ren f a) (Expr.ren f b)
  | .and a b => .and (Cond.ren f a) (Cond.ren f b)
  | .or a b => .or (Cond.ren f a) (Cond.ren f b)

/-- Rename a statement's locals by `f` and its shared words by `w`. -/
def Stmt.ren (f w : String → String) : Stmt → Stmt
  | .skip => .skip
  | .seq a b => .seq (Stmt.ren f w a) (Stmt.ren f w b)
  | .assign x e => .assign (f x) (Expr.ren f e)
  | .load x r => .load (f x) (Ref.ren f w r)
  | .store r e => .store (Ref.ren f w r) (Expr.ren f e)
  | .fetchAdd x r e => .fetchAdd (f x) (Ref.ren f w r) (Expr.ren f e)
  | .cas x r a b => .cas (f x) (Ref.ren f w r) (Expr.ren f a) (Expr.ren f b)
  | .xchg x r e => .xchg (f x) (Ref.ren f w r) (Expr.ren f e)
  | .choose x b => .choose (f x) (Expr.ren f b)
  | .ite c t e => .ite (Cond.ren f c) (Stmt.ren f w t) (Stmt.ren f w e)
  | .«while» c b => .«while» (Cond.ren f c) (Stmt.ren f w b)
  | .label n => .label n
  | .prim n => .prim n
  | .fence => .fence
  | .switch a b => .switch (Expr.ren f a) (Expr.ren f b)
  | .ctxinit t pc => .ctxinit (Expr.ren f t) pc
  | .call txt b => .call txt (Stmt.ren f w b)
  | .ghost b => .ghost (Stmt.ren f w b)
  | .block b => .block (Stmt.ren f w b)
  | .ret => .ret

/-! ## The real bodies, in the loop's namespace -/

/-- The home enqueue's locals: the thread `et`, its queue `eq`, its
level `ep`. -/
def renE : String → String
  | "t" => "et" | "q" => "eq" | "p" => "ep" | "i" => "ei" | "hh" => "eh" | "tl" => "el"
  | "tk" => "ek" | "sv" => "es" | x => x

/-- The pick's locals: the queue is the loop's candidate `q` and the
thread taken is the loop's `next`. -/
def renP : String → String
  | "t" => "next" | "p" => "pp" | "i" => "pi" | "tk" => "pk" | "sv" => "ps" | x => x

/-- The wake list's two words under names of their own: loop.lean has
a per-CPU `next` (the thread being switched to), and the model's
words are one namespace. -/
def renWW : String → String
  | "next" => "wnext" | "head" => "whead" | x => x

def wheadOf (d : Expr) : Ref := Ref.at "whead" d
def wnextOf (t : Expr) : Ref := Ref.at "wnext" t

/-- scheduler/wakelist.lean's drain with the enqueue a parameter: the
chain's cursor is `wc` and the link read `wn` here. -/
def drainWith (enq : Stmt) : Stmt :=
  .seq (.xchg "wc" (wheadOf .cpu) Scheduler.WakeList.cNONE)
       (.«while» (.ne (.var "wc") Scheduler.WakeList.cNONE)
         (.seq (.load "wn" (wnextOf (.var "wc")))
         (.seq (.«while» (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" Scheduler.WakeList.PENDING))
                 (.load "wn" (wnextOf (.var "wc"))))
         (.seq (.call "sched_enqueue_home(cur)" enq)
               (.assign "wc" (.var "wn"))))))

def renD : String → String
  | "cur" => "wc" | "nxt" => "wn" | x => x

/-- The drain is wakelist.lean's, its state store the abstract enqueue. -/
theorem drain_is :
    drainWith (.store (Scheduler.WakeList.stateOf (.var "wc")) (.lit Scheduler.WakeList.RUNNABLE)) =
      Stmt.ren renD renWW Scheduler.WakeList.drain := rfl

/-- `wakelist_push(t, d)`, wakelist.lean's, the old head in `wp`. -/
def pushR : Stmt :=
  Stmt.ren (fun x => if x = "prev" then "wp" else x) renWW Scheduler.WakeList.push

/-! ## The bodies of a statement's calls -/

/-- Replace the bodies of a statement's calls: `f` is given a call's
text and its body, itself already treated. -/
def Stmt.recall (f : String → Stmt → Stmt) : Stmt → Stmt
  | .seq a b => .seq (Stmt.recall f a) (Stmt.recall f b)
  | .ite c t e => .ite c (Stmt.recall f t) (Stmt.recall f e)
  | .«while» c b => .«while» c (Stmt.recall f b)
  | .call txt b => .call txt (f txt (Stmt.recall f b))
  | .ghost b => .ghost (Stmt.recall f b)
  | .block b => .block (Stmt.recall f b)
  | s => s

end Scheduler.Whole
