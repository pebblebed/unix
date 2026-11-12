# Copyright 2026 Pebblebed Management Company, LLC.
# Hostile executables for the differential test (test/diff/run.sh,
# user/t_exec.c): copies of a small static program (user/bin/hello.elf,
# which prints a line and exits 7) with one thing wrong each, a header
# field or a program header's, as the table below names them. The
# reference kernel is the oracle for what each should do: run, fail
# the exec with an error, or die of a signal.
#
# Not in the table, because this kernel cannot yet answer as the
# reference does: a segment whose file pages lie wholly past the
# file's end and are then touched (Linux: SIGBUS; here those pages
# are zero, so the program runs on or dies of SIGSEGV); a segment
# writable and executable (Linux runs it; here ERR(ENOEXEC), by
# choice); an ET_DYN image.
#
# Usage: mkhostile.py BASE.elf OUTDIR [MANIFEST]
# Writes OUTDIR/NAME for every row. With a manifest, checks that it
# lists exactly these names under x/ (the initramfs is built from the
# manifest, which is edited by hand).
import os, struct, sys

EH = dict(e_type=(16, 'H'), e_machine=(18, 'H'), e_entry=(24, 'Q'), e_phoff=(32, 'Q'),
          e_phentsize=(54, 'H'), e_phnum=(56, 'H'))
PH = dict(p_type=(0, 'I'), p_flags=(4, 'I'), p_offset=(8, 'Q'), p_vaddr=(16, 'Q'),
          p_filesz=(32, 'Q'), p_memsz=(40, 'Q'), p_align=(48, 'Q'))
PHOFF, PHSIZE = 64, 56
RO, TEXT, BSS = 1, 2, 3                # hello.elf's PT_LOAD headers: .rodata, .text, .bss

def eh(b, field, v):
    off, fmt = EH[field]
    struct.pack_into('<' + fmt, b, off, v)

def ph(b, i, field, v):
    off, fmt = PH[field]
    struct.pack_into('<' + fmt, b, PHOFF + PHSIZE * i + off, v)

def get_ph(b, i, field):
    off, fmt = PH[field]
    return struct.unpack_from('<' + fmt, b, PHOFF + PHSIZE * i + off)[0]

def swap(b, i, j):
    a = bytes(b[PHOFF + PHSIZE * i:PHOFF + PHSIZE * (i + 1)])
    c = bytes(b[PHOFF + PHSIZE * j:PHOFF + PHSIZE * (j + 1)])
    b[PHOFF + PHSIZE * i:PHOFF + PHSIZE * (i + 1)] = c
    b[PHOFF + PHSIZE * j:PHOFF + PHSIZE * (j + 1)] = a

def byte(b, off, v):
    b[off] = v

W = 1 << 64
# name, what is wrong: a function of the image's bytes (a bytearray),
# or a length to cut the file to
ROWS = [
    ('ok',            lambda b: None),
    ('short32',       32),
    ('short63',       63),
    ('magic',         lambda b: byte(b, 1, ord('F'))),
    ('class32',       lambda b: byte(b, 4, 1)),
    ('bigendian',     lambda b: byte(b, 5, 2)),
    ('type_rel',      lambda b: eh(b, 'e_type', 1)),
    ('machine',       lambda b: eh(b, 'e_machine', 3)),
    ('phentsize',     lambda b: eh(b, 'e_phentsize', 55)),
    ('phnum0',        lambda b: eh(b, 'e_phnum', 0)),
    ('phnum_huge',    lambda b: eh(b, 'e_phnum', 0xffff)),
    ('phoff_eof',     lambda b: eh(b, 'e_phoff', len(b))),
    ('phoff_wrap',    lambda b: eh(b, 'e_phoff', W - 56)),
    ('entry0',        lambda b: eh(b, 'e_entry', 0)),
    ('entry_unmap',   lambda b: eh(b, 'e_entry', 0x400000)),
    ('entry_top',     lambda b: eh(b, 'e_entry', 0x800000000000)),
    ('entry_kernel',  lambda b: eh(b, 'e_entry', 0xffffffff80000000)),
    ('fsz_gt_msz',    lambda b: ph(b, RO, 'p_memsz', get_ph(b, RO, 'p_filesz') - 1)),
    ('off_wrap',      lambda b: ph(b, RO, 'p_offset', W - 4096)),
    ('fsz_eof',       lambda b: (ph(b, RO, 'p_filesz', 0x100000), ph(b, RO, 'p_memsz', 0x100000))),
    ('fsz_wrap',      lambda b: (ph(b, RO, 'p_filesz', W - 1), ph(b, RO, 'p_memsz', W - 1))),
    ('misalign',      lambda b: ph(b, RO, 'p_offset', 0x10)),
    ('va_zero',       lambda b: ph(b, BSS, 'p_vaddr', 0)),
    ('va_top',        lambda b: ph(b, BSS, 'p_vaddr', 0x7ffffffff000)),
    ('va_kernel',     lambda b: ph(b, BSS, 'p_vaddr', 0xffff800000000000)),
    ('va_wrap',       lambda b: (ph(b, BSS, 'p_vaddr', W - 0x1000), ph(b, BSS, 'p_memsz', 0x2000))),
    ('msz_huge',      lambda b: ph(b, BSS, 'p_memsz', 1 << 63)),
    ('msz_wrap',      lambda b: ph(b, BSS, 'p_memsz', W - 1)),
    ('msz_stack',     lambda b: (ph(b, BSS, 'p_vaddr', 0x7fffffff0000), ph(b, BSS, 'p_memsz', 0x20000))),
    ('unsorted',      lambda b: swap(b, RO, TEXT)),
    ('overlap',       lambda b: ph(b, BSS, 'p_vaddr', get_ph(b, RO, 'p_vaddr'))),
    ('share_bss',     lambda b: ph(b, BSS, 'p_vaddr', get_ph(b, TEXT, 'p_vaddr') + 0x800)),
    ('share_file',    lambda b: (ph(b, BSS, 'p_vaddr', get_ph(b, TEXT, 'p_vaddr') + 0x800),
                                 ph(b, BSS, 'p_offset', get_ph(b, TEXT, 'p_offset') + 0x800),
                                 ph(b, BSS, 'p_filesz', 0x10), ph(b, BSS, 'p_memsz', 0x10))),
]

def main():
    base, out = sys.argv[1], sys.argv[2]
    img = open(base, 'rb').read()
    assert img[:4] == b'\x7fELF' and struct.unpack_from('<H', img, 56)[0] == 5, 'not the base expected'
    os.makedirs(out, exist_ok=True)
    for name, what in ROWS:
        b = bytearray(img)
        if isinstance(what, int):
            b = b[:what]
        else:
            what(b)
        with open(os.path.join(out, name), 'wb') as f:
            f.write(b)
    if len(sys.argv) > 3:
        listed = [l.split()[1][2:] for l in open(sys.argv[3]) if l.startswith('file x/')]
        want = [n for n, _ in ROWS]
        if sorted(listed) != sorted(want):
            sys.exit('mkhostile: %s lists %s under x/, the table has %s' %
                     (sys.argv[3], sorted(set(listed) - set(want)), sorted(set(want) - set(listed))))

main()
