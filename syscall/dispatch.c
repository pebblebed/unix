/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/dispatch.lean by `lake build dispatch_gen`.
 * Do not edit. The Lean file holds the dispatcher, the proof that each
 * of the seven calls which touch user memory is reached only with a
 * checked range inside the user half (sites_checked), and the printer
 * that produced this text. The primitives are syscall/dispatch_prims.h;
 * the HAL calls syscall_dispatch from its syscall entry with the user's
 * registers (arch/x86_64/hal/user_entry.S).
 */
#include <stdint.h>
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "arch/x86_64/boot/layout.h"

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4);

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4)
{
    uint64_t left;
    uint64_t w;
    uint64_t st;
    uint64_t p;
    uint64_t n;
    uint64_t ret;
    uint64_t v;
    uint64_t e;
    uint64_t i;
    uint64_t argc;
    uint64_t j;
    uint64_t envc;
    if (nr == SYS_write) {
        p = a1;
        n = a2;
        if (n < SYS_WRITE_MAX + 1 && p < USER_TOP - n + 1) {
            left = sys_write_user(p, n);
            if (left == 0) {
                ret = n;
            } else {
                ret = ERR(EFAULT);
            }
        } else {
            ret = ERR(EFAULT);
        }
    } else {
        if (nr == SYS_execve) {
            p = a0;
            v = a1;
            e = a2;
            if (p < USER_TOP - EXEC_STR_MAX + 1 && v < USER_TOP - EXEC_ARGV_BYTES + 1 && e < USER_TOP - EXEC_ARGV_BYTES + 1) {
                exec_begin();
                left = exec_path(p);
                if (left != 0) {
                    ret = left;
                } else {
                    ret = 0;
                    i = 0;
                    argc = EXEC_ARGV_MAX;
                    while (i < EXEC_ARGV_MAX && ret == 0) {
                        left = copy_in_word(v + 8 * i, &w);
                        if (left != 0) {
                            ret = left;
                        } else {
                            if (w == 0) {
                                argc = i;
                                i = EXEC_ARGV_MAX;
                            } else {
                                if (w < USER_TOP - EXEC_STR_MAX + 1) {
                                    left = exec_arg(i, w);
                                    if (left != 0) {
                                        ret = left;
                                    }
                                    i = i + 1;
                                } else {
                                    ret = ERR(EFAULT);
                                }
                            }
                        }
                    }
                    if (ret == 0 && argc == EXEC_ARGV_MAX) {
                        ret = ERR(E2BIG);
                    }
                    if (ret == 0) {
                        j = 0;
                        envc = EXEC_ARGV_MAX;
                        while (j < EXEC_ARGV_MAX && ret == 0) {
                            left = copy_in_word(e + 8 * j, &w);
                            if (left != 0) {
                                ret = left;
                            } else {
                                if (w == 0) {
                                    envc = j;
                                    j = EXEC_ARGV_MAX;
                                } else {
                                    if (w < USER_TOP - EXEC_STR_MAX + 1) {
                                        left = exec_env(j, w);
                                        if (left != 0) {
                                            ret = left;
                                        }
                                        j = j + 1;
                                    } else {
                                        ret = ERR(EFAULT);
                                    }
                                }
                            }
                        }
                        if (ret == 0 && envc == EXEC_ARGV_MAX) {
                            ret = ERR(E2BIG);
                        }
                    }
                    if (ret == 0) {
                        ret = sys_exec_image(argc, envc);
                    }
                }
            } else {
                ret = ERR(EFAULT);
            }
        } else {
            if (nr == SYS_wait4) {
                p = a1;
                if (p == 0 || p < USER_TOP - 4 + 1) {
                    ret = sys_wait4(a0, a2, a3, &st);
                    if (p != 0 && ret < ERR_FIRST) {
                        left = copy_out_word(p, st);
                        if (left != 0) {
                            ret = ERR(EFAULT);
                        }
                    }
                } else {
                    ret = ERR(EFAULT);
                }
            } else {
                if (nr == SYS_exit) {
                    sys_exit(a0);
                    ret = 0;
                } else {
                    if (nr == SYS_exit_group) {
                        sys_exit_group(a0);
                        ret = 0;
                    } else {
                        if (nr == SYS_getpid) {
                            ret = sys_getpid();
                        } else {
                            if (nr == SYS_gettid) {
                                ret = sys_gettid();
                            } else {
                                if (nr == SYS_clone) {
                                    ret = sys_clone(a0, a1, a2, a3, a4);
                                } else {
                                    if (nr == SYS_fork) {
                                        ret = sys_fork();
                                    } else {
                                        if (nr == SYS_vfork) {
                                            ret = sys_vfork();
                                        } else {
                                            if (nr == SYS_kill) {
                                                ret = sys_kill(a0, a1);
                                            } else {
                                                ret = ERR(ENOSYS);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return ret;
}
