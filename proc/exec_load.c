/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_load.lean by `lake build exec_load_gen`.
 * Do not edit. The Lean file holds the loader's walk of an image, the
 * proofs that for every image no arithmetic wraps (no_wrap), every
 * header read stays in bounds (ehdr_within, phdrs_within,
 * field_index, interp_within) and each segment request describes its
 * intervals, offset and clipping (segment_interval, byte_source,
 * clipped_tail).
 * proc/exec_load_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include "proc/exec_load_prims.h"

uint64_t exec_elf_load(struct load *L, struct elf64_ehdr *eh, struct elf64_phdr *ph);

uint64_t exec_elf_load(struct load *L, struct elf64_ehdr *eh, struct elf64_phdr *ph)
{
    uint64_t len;
    uint64_t ok;
    uint64_t phoff;
    uint64_t phnum;
    uint64_t entry;
    uint64_t ptype;
    uint64_t pw;
    uint64_t px;
    uint64_t poff;
    uint64_t pva;
    uint64_t pfsz;
    uint64_t pmsz;
    uint64_t base;
    uint64_t r;
    uint64_t end;
    uint64_t phdr;
    uint64_t phbytes;
    uint64_t i;
    uint64_t vo;
    uint64_t fo;
    uint64_t prot;
    uint64_t top;
    uint64_t page;
    uint64_t stop;
    uint64_t split;
    uint64_t limit;
    uint64_t fend;
    r = 0;
    end = 0;
    phdr = 0;
    len = exec_image_size(L);
    if (len < ELF_EHDR_SIZE) {
        r = ERR(ENOEXEC);
    } else {
        ok = exec_read_ehdr(L, eh);
        if (ok == 0) {
            r = ERR(ENOEXEC);
        } else {
            ok = elf_ehdr_valid(eh);
            if (ok == 0) {
                r = ERR(ENOEXEC);
            } else {
                phoff = elf_eh_phoff(eh);
                phnum = elf_eh_phnum(eh);
                entry = elf_eh_entry(eh);
                if (phnum == 0 || ELF_PHNUM_MAX < phnum || len < phoff) {
                    r = ERR(ENOEXEC);
                } else {
                    phbytes = phnum * ELF_PHDR_SIZE;
                    if (len - phoff < phbytes) {
                        r = ERR(ENOEXEC);
                    } else {
                        ok = exec_read_phdrs(L, ph, phoff, phnum);
                        if (ok == 0) {
                            r = ERR(ENOEXEC);
                        } else {
                            base = elf_bias(L, eh);
                            if (base < USER_TOP) {
                                i = 0;
                                while (i < phnum && r == 0) {
                                    ptype = elf_ph_type(ph, i);
                                    poff = elf_ph_offset(ph, i);
                                    pfsz = elf_ph_filesz(ph, i);
                                    if (ptype == PT_LOAD) {
                                        pw = elf_ph_w(ph, i);
                                        px = elf_ph_x(ph, i);
                                        pva = elf_ph_vaddr(ph, i);
                                        pmsz = elf_ph_memsz(ph, i);
                                        if (pva < USER_TOP) {
                                            pva = base + pva;
                                            vo = (pva) % (PAGE_SIZE);
                                            fo = (poff) % (PAGE_SIZE);
                                            if (pw == 1 && px == 1) {
                                                r = ERR(ENOEXEC);
                                            } else {
                                                if (pmsz < pfsz) {
                                                    r = ERR(EINVAL);
                                                } else {
                                                    if (EXEC_STACK_BASE < pva || pva == EXEC_STACK_BASE) {
                                                        r = ERR(EINVAL);
                                                    } else {
                                                        if (EXEC_STACK_BASE - pva < pmsz) {
                                                            r = ERR(EINVAL);
                                                        } else {
                                                            if (pva < EXEC_MIN_ADDR) {
                                                                r = ERR(EINVAL);
                                                            } else {
                                                                if (EXEC_OFF_MAX < poff || poff == EXEC_OFF_MAX) {
                                                                    r = ERR(EINVAL);
                                                                } else {
                                                                    if (vo != fo) {
                                                                        r = ERR(EINVAL);
                                                                    } else {
                                                                        prot = 0;
                                                                        if (pw == 1) {
                                                                            prot = SPACE_PROT_W;
                                                                        }
                                                                        if (px == 1) {
                                                                            prot = SPACE_PROT_X;
                                                                        }
                                                                        top = pva + pmsz;
                                                                        if (end < top) {
                                                                            end = top;
                                                                        }
                                                                        page = pva - vo;
                                                                        fo = poff - vo;
                                                                        stop = top + 4095 - (top + 4095) % (PAGE_SIZE);
                                                                        split = page;
                                                                        if (0 < pfsz) {
                                                                            split = pva + pfsz + 4095 - (pva + pfsz + 4095) % (PAGE_SIZE);
                                                                        }
                                                                        limit = UINT64_MAX;
                                                                        if (pfsz < pmsz) {
                                                                            limit = poff + pfsz;
                                                                        }
                                                                        ok = 1;
                                                                        if (0 < pmsz) {
                                                                            ok = exec_segment(L, page, split, stop, fo, limit, prot);
                                                                        }
                                                                        if (ok == 0) {
                                                                            r = ERR(ENOMEM);
                                                                        } else {
                                                                            fend = poff + pfsz;
                                                                            if ((poff < phoff || poff == phoff) && phoff < fend) {
                                                                                phdr = pva + phoff - poff;
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        } else {
                                            r = ERR(EINVAL);
                                        }
                                    } else {
                                        if (ptype == PT_INTERP) {
                                            if (pfsz < 2 || EXEC_PATH_MAX < pfsz) {
                                                r = ERR(ENOEXEC);
                                            } else {
                                                if (len < poff) {
                                                    r = ERR(EIO);
                                                } else {
                                                    if (len - poff < pfsz) {
                                                        r = ERR(EIO);
                                                    } else {
                                                        ok = exec_interp(L, poff, pfsz);
                                                        if (ok == 0) {
                                                            r = ERR(ENOEXEC);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    i = i + 1;
                                }
                                if (entry < USER_TOP - base) {
                                    entry = entry + base;
                                } else {
                                    if (r == 0) {
                                        r = ERR(EINVAL);
                                    }
                                }
                            } else {
                                r = ERR(ENOEXEC);
                            }
                        }
                    }
                }
            }
        }
    }
    if (r == 0) {
        exec_load_set(L, entry, phdr, end, phnum);
    }
    return r;
}
