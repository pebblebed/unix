-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.pci.pci

/-! The printer's entry point for devices/pci/pci_cfg.c, kept apart
from the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports the module
that holds the theorems, so no C is emitted from a failed proof.

Emitted: devices/pci/pci.lean's five functions, each of its
parameters with locals only: the configuration address word and data
port, and a base address register's kind, base and size. The port
traffic that uses them is devices/pci/pci.c (trusted). -/

namespace Devices.Pci
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"

def fns : List Fn :=
  [ { name := "pci_cfg_addr",
      params := "uint64_t bus, uint64_t dev, uint64_t fn, uint64_t off",
      paramNames := ["bus", "dev", "fn", "off"], body := addrS,
      retType := "uint64_t", retVal := some (.var "a") },
    { name := "pci_cfg_port",
      params := "uint64_t off, uint64_t size",
      paramNames := ["off", "size"], body := portS,
      retType := "uint64_t", retVal := some (.var "p") },
    { name := "pci_bar_kind",
      params := "uint64_t lo",
      paramNames := ["lo"], body := kindS,
      retType := "uint64_t", retVal := some (.var "k") },
    { name := "pci_bar_base",
      params := "uint64_t lo, uint64_t hi, uint64_t kind",
      paramNames := ["lo", "hi", "kind"], body := baseS,
      retType := "uint64_t", retVal := some (.var "base") },
    { name := "pci_bar_size",
      params := "uint64_t m, uint64_t kind",
      paramNames := ["m", "kind"], body := sizeS,
      retType := "uint64_t", retVal := some (.var "s") } ]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/pci/pci.lean by `lake build pci_gen`. Do not
 * edit. The Lean file holds the functions below and their proofs:
 * the address word's fields recovered and its reserved bits clear
 * (`addr_bus` .. `addr_inj`, `addr_reserved`), the data port inside
 * 0xCFC..0xCFF and aligned (`port_window`), and a write-ones probe's
 * readback decoded as the region's size (`size_probe`);
 * devices/pci/pci_gen.lean is the printer that produced this text.
 * The port traffic is devices/pci/pci.c (trusted).
 */
#include <stdint.h>
#include \"devices/pci/pci.h\"
"

end Devices.Pci

def main : IO Unit :=
  IO.print (Model.emit Devices.Pci.ctx Devices.Pci.header Devices.Pci.fns)
