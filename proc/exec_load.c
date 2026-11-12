/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exec_load.lean by `lake build exec_load_gen`.
 * Do not edit. The Lean file holds the loader's walk of an image, the
 * proofs that for every image no arithmetic wraps (no_wrap), every
 * read is inside the file and its buffer or frame (ehdr_within,
 * phdrs_within, field_index, read_within) and every page asked for
 * is a page of its segment below the stack (frame_page), and the
 * printer that produced this text. The primitives are
 * proc/exec_load_prims.h (proc/exec.c).
 */
#include <stdint.h>
#include "proc/exec_load_prims.h"

uint64_t exec_elf_load(struct load *L, struct vnode *img, struct elf64_ehdr *eh, struct elf64_phdr *ph);

uint64_t exec_elf_load(struct load *L, struct vnode *img, struct elf64_ehdr *eh, struct elf64_phdr *ph)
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
    struct frame *fr;
    uint64_t rd;
    uint64_t r;
    uint64_t end;
    uint64_t phdr;
    uint64_t phbytes;
    uint64_t i;
    uint64_t prot;
    uint64_t top;
    uint64_t a;
    uint64_t left;
    uint64_t src;
    uint64_t po;
    uint64_t page;
    uint64_t nb;
    uint64_t fend;
    r = 0;
    end = 0;
    phdr = 0;
    len = exec_image_size(img);
    if (len < ELF_EHDR_SIZE) {
        r = ERR(ENOEXEC);
    } else {
        ok = exec_read_ehdr(img, eh);
        if (ok == 0) {
            r = ERR(ENOEXEC);
        } else {
            ok = elf_ehdr_static(eh);
            if (ok == 0) {
                r = ERR(ENOEXEC);
            } else {
                phoff = elf_eh_phoff(eh);
                phnum = elf_eh_phnum(eh);
                entry = elf_eh_entry(eh);
                if (ELF_PHNUM_MAX < phnum || len < phoff) {
                    r = ERR(ENOEXEC);
                } else {
                    phbytes = phnum * ELF_PHDR_SIZE;
                    if (len - phoff < phbytes) {
                        r = ERR(ENOEXEC);
                    } else {
                        ok = exec_read_phdrs(img, ph, phoff, phnum);
                        if (ok == 0) {
                            r = ERR(ENOEXEC);
                        } else {
                            i = 0;
                            while (i < phnum && r == 0) {
                                ptype = elf_ph_type(ph, i);
                                if (ptype == PT_LOAD) {
                                    pw = elf_ph_w(ph, i);
                                    px = elf_ph_x(ph, i);
                                    poff = elf_ph_offset(ph, i);
                                    pva = elf_ph_vaddr(ph, i);
                                    pfsz = elf_ph_filesz(ph, i);
                                    pmsz = elf_ph_memsz(ph, i);
                                    if (pw == 1 && px == 1) {
                                        r = ERR(ENOEXEC);
                                    } else {
                                        if (pmsz < pfsz || len < poff) {
                                            r = ERR(ENOEXEC);
                                        } else {
                                            if (len - poff < pfsz) {
                                                r = ERR(ENOEXEC);
                                            } else {
                                                if (EXEC_STACK_BASE < pva || pva == EXEC_STACK_BASE) {
                                                    r = ERR(ENOEXEC);
                                                } else {
                                                    if (EXEC_STACK_BASE - pva < pmsz) {
                                                        r = ERR(ENOEXEC);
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
                                                        a = pva;
                                                        left = pfsz;
                                                        src = poff;
                                                        ok = 1;
                                                        while (0 < left && ok == 1) {
                                                            po = (a) % (PAGE_SIZE);
                                                            page = a - po;
                                                            nb = PAGE_SIZE - po;
                                                            if (left < nb) {
                                                                nb = left;
                                                            }
                                                            fr = exec_page_frame(L, page, prot);
                                                            if (fr == 0) {
                                                                ok = 0;
                                                            } else {
                                                                rd = exec_image_read(img, src, fr, po, nb);
                                                                if (rd == 0) {
                                                                    ok = 0;
                                                                } else {
                                                                    a = a + nb;
                                                                    left = left - nb;
                                                                    src = src + nb;
                                                                }
                                                            }
                                                        }
                                                        if (ok == 1) {
                                                            left = pmsz - pfsz;
                                                            while (0 < left && ok == 1) {
                                                                po = (a) % (PAGE_SIZE);
                                                                page = a - po;
                                                                nb = PAGE_SIZE - po;
                                                                if (left < nb) {
                                                                    nb = left;
                                                                }
                                                                fr = exec_page_frame(L, page, prot);
                                                                if (fr == 0) {
                                                                    ok = 0;
                                                                } else {
                                                                    a = a + nb;
                                                                    left = left - nb;
                                                                }
                                                            }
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
                                i = i + 1;
                            }
                            if (r == 0 && (entry == 0 || USER_TOP < entry || entry == USER_TOP)) {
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
