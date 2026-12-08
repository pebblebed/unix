# Copyright 2026 Pebblebed Management Company, LLC.
"""Tests for test/diff/filter.py (PEB-1151).

Exercises the exact filter code that test/diff/run.sh runs on both the
reference Linux kernel's serial log and this kernel's serial log,
including reference-kernel panic and printk messages injected mid-line.
"""
import runpy
import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

FILTER_PATH = Path(__file__).resolve().parent / "filter.py"


def load_filter():
    return runpy.run_path(str(FILTER_PATH))


def t_lines(filtered):
    return [line for line in filtered.splitlines() if line.startswith("t: ")]


class DiffFilterTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mod = load_filter()

    def test_ref_midline_single_panic_before_newline(self):
        # The PEB-1151 t_fusemount sighting: a Linux panic line lands on
        # a program line before its newline, with the newline after.
        raw = (
            "t: mount again: 0\r\n"
            "t: umount2: 0[    2.256233] Kernel panic - not syncing: "
            "Attempted to kill init! exitcode=0x00000000\r\n"
            "\r\n"
            "t: done\r\n"
        )
        out = self.mod["filter_log"]("ref", raw)
        self.assertEqual(
            t_lines(out),
            ["t: mount again: 0", "t: umount2: 0", "t: done"],
        )

    def test_ref_midline_multiline_panic_splits_program_line(self):
        # The PEB-1151 t_grow shape with a multi-line Linux panic dump
        # interleaved in the middle of a program line, and the program's
        # remaining bytes resuming after the dump.
        raw = (
            "t: select: child 0\r\n"
            "t: select parent: bit 100 of 128 not open: 0 EBADF"
            "[    2.689123] Kernel panic - not syncing: "
            "Attempted to kill init! exitcode=0x00000000\r\n"
            "[    2.689456] CPU: 2 UID: 0 PID: 1 Comm: t_grow "
            "Not tainted 6.12.115-0-virt #1-Alpine\r\n"
            "[    2.689600] Call Trace:\r\n"
            "[    2.689710]  <TASK>\r\n"
            "[    2.689820]  dump_stack_lvl+0x5d/0x90\r\n"
            "[    2.689930]  panic+0x113/0x2d6\r\n"
            "[    2.690040]  </TASK>\r\n"
            "[    2.690500] Kernel Offset: 0x32000000 from 0xffffffff81000000\r\n"
            " 0 left set 1\r\n"
            "t: parent: 64 -1 EBADF 1\r\n"
            "t: done\r\n"
        )
        out = self.mod["filter_log"]("ref", raw)
        self.assertEqual(
            t_lines(out),
            [
                "t: select: child 0",
                "t: select parent: bit 100 of 128 not open: 0 EBADF 0 left set 1",
                "t: parent: 64 -1 EBADF 1",
                "t: done",
            ],
        )

    def test_ref_multiple_injections_in_one_line_and_width_variants(self):
        # Multiple timestamped messages inside one program line, spanning
        # 1-digit to 6-digit second fields and an empty message line.
        raw = (
            "t: a"
            "[    0.000001] early\n"
            "b"
            "[   12.345678] mid\n"
            "c"
            "[12345.678901]\n"
            "d"
            "[123456.000000] \n"
            "e\n"
        )
        out = self.mod["filter_log"]("ref", raw)
        self.assertEqual(out, "t: abcde\n")

    def test_ref_preserves_program_brackets_and_drops_cut_tail(self):
        # Only whole printk lines ("[ seconds.micro]" + space/newline to
        # "\n") are stripped; bracketed program text is untouched, and an
        # incomplete trailing line (program or printk) is dropped.
        raw = (
            "t: brackets [0] [1.23] [1.234567]nospace [abc.123456] ok\n"
            "[    1.787737] Kernel Offset: 0x3200"
        )
        out = self.mod["filter_log"]("ref", raw)
        self.assertEqual(
            out,
            "t: brackets [0] [1.23] [1.234567]nospace [abc.123456] ok\n",
        )

    def test_ref_cut_program_line_before_panic_is_not_compared_cut(self):
        # If the machine stopped mid-line after a panic with no program
        # newline following, stripping the panic leaves the cut fragment
        # without a newline, which whole_lines drops rather than comparing.
        raw = (
            "t: first\r\n"
            "t: cut[    2.256233] Kernel panic - not syncing: Attempted to kill init!\r\n"
            "[    2.256400] CPU: 0 PID: 1\r\n"
        )
        out = self.mod["filter_log"]("ref", raw)
        self.assertEqual(out, "t: first\n")

    def test_own_midline_punix_messages(self):
        # Existing own_lines behaviour for Punix's serial log: strip known
        # runtime messages wherever they land, keep unknown lines, drop
        # any cut trailing line.
        raw = (
            "t: nocldstop stop 1 0"
            "vm: region pool high-water 2 of 11 records; most slots out: "
            "stacks 40 of 1064, tables 0 of 1025\r\n"
            "\r\n"
            "t: enosys "
            "syscall: 313 is not implemented (ENOSYS), from pid 1\r\n"
            "ok\r\n"
            "user: thread 42 killed by a page fault at 10000000, rip 4000d9\r\n"
            "proc: pid 1 exited with status 0 and no parent\r\n"
            "note: rounds 5\r\n"
            "t: truncated"
        )
        out = self.mod["filter_log"]("own", raw)
        self.assertEqual(
            out,
            "t: nocldstop stop 1 0\n"
            "t: enosys ok\n"
            "note: rounds 5\n",
        )

    def test_own_keeps_timestamp_shaped_text(self):
        # Only `ref` takes out "[ seconds.micro]" lines. This kernel
        # prints none, so in `own` text of that shape is a program's
        # and stays, whole lines and mid-line alike.
        raw = (
            "t: a\n"
            "[    1.234567] a program's line, not a kernel's\n"
            "t: b[    2.000000] and mid-line\n"
            "t: c [12345.678901]\n"
        )
        out = self.mod["filter_log"]("own", raw)
        self.assertEqual(out, raw)

    def test_cli_invocation_matches_run_sh(self):
        # Invoke filter.py as a subprocess the exact way test/diff/run.sh
        # does, including non-UTF-8 bytes handled via latin-1.
        payload = (
            b"t: raw \xff"
            b"[    1.111111] Kernel panic - not syncing: test\r\n"
            b" end\r\n"
        )
        res = subprocess.run(
            [sys.executable, "-I", str(FILTER_PATH), "ref"],
            input=payload,
            capture_output=True,
            check=True,
        )
        self.assertEqual(res.stdout, b"t: raw \xff end\n")


if __name__ == "__main__":
    unittest.main()
