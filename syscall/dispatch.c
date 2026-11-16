/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/dispatch.lean by `lake build dispatch_gen`.
 * Do not edit. The Lean file holds the dispatcher, the proof that each
 * call which touches user memory is reached only with a checked range
 * inside the user half (sites_checked), and the printer
 * that produced this text. The primitives are syscall/dispatch_prims.h;
 * the HAL calls syscall_dispatch from its syscall entry with the user's
 * registers (arch/x86_64/hal/user_entry.S).
 */
#include <stdint.h>
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "arch/x86_64/boot/layout.h"

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5);

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5)
{
    uint64_t left;
    uint64_t w;
    uint64_t st;
    uint64_t len;
    uint64_t rec;
    uint64_t p;
    uint64_t n;
    uint64_t ret;
    uint64_t v;
    uint64_t c;
    uint64_t j;
    uint64_t tot;
    uint64_t ok;
    uint64_t i;
    uint64_t k;
    uint64_t e;
    uint64_t argc;
    uint64_t envc;
    uint64_t q;
    uint64_t t0;
    uint64_t t1;
    uint64_t m;
    if (nr == SYS_write) {
        p = a1;
        n = a2;
        if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
            ret = sys_write(a0, p, n);
        } else {
            ret = ERR(EFAULT);
        }
    } else {
        if (nr == SYS_writev) {
            v = a1;
            c = a2;
            if (c < WRITEV_IOV_MAX + 1 && v < USER_TOP - WRITEV_IOV_BYTES + 1) {
                rec = sys_fd_record(a0);
                if (rec == 0) {
                    j = 0;
                    tot = 0;
                    ok = 1;
                    ret = 0;
                    while (j < c && ok == 1) {
                        left = copy_in_word(v + 16 * j, &w);
                        if (left != 0) {
                            ok = 0;
                            ret = ERR(EFAULT);
                        } else {
                            p = w;
                            left = copy_in_word(v + 16 * j + 8, &w);
                            if (left != 0) {
                                ok = 0;
                                ret = ERR(EFAULT);
                            } else {
                                n = w;
                                if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                    ret = sys_write(a0, p, n);
                                    if (ret < ERR_FIRST) {
                                        tot = tot + ret;
                                        if (ret != n) {
                                            ok = 0;
                                        }
                                        j = j + 1;
                                    } else {
                                        ok = 0;
                                    }
                                } else {
                                    ok = 0;
                                    ret = ERR(EFAULT);
                                }
                            }
                        }
                    }
                    if (tot != 0) {
                        ret = tot;
                    } else {
                        if (ok == 1) {
                            ret = 0;
                        }
                    }
                } else {
                    if (RECORD_MSG_MAX < rec) {
                        ret = rec;
                    } else {
                        j = 0;
                        tot = 0;
                        ok = 1;
                        ret = 0;
                        while (j < c && ok == 1) {
                            left = copy_in_word(v + 16 * j, &w);
                            if (left != 0) {
                                ok = 0;
                                ret = ERR(EFAULT);
                            } else {
                                p = w;
                                left = copy_in_word(v + 16 * j + 8, &w);
                                if (left != 0) {
                                    ok = 0;
                                    ret = ERR(EFAULT);
                                } else {
                                    n = w;
                                    if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                        if (n < rec + 1 && tot < rec - n + 1) {
                                            i = 0;
                                            left = 0;
                                            while (i < n && left == 0) {
                                                k = n - i;
                                                if (SYS_WRITE_MAX < k) {
                                                    k = SYS_WRITE_MAX;
                                                }
                                                left = vfs_copy_in_chunk(p + i, k);
                                                if (left == 0) {
                                                    record_put(tot + i, k);
                                                    i = i + k;
                                                }
                                            }
                                            if (left == 0) {
                                                tot = tot + n;
                                                j = j + 1;
                                            } else {
                                                ok = 0;
                                                ret = ERR(EFAULT);
                                            }
                                        } else {
                                            ok = 0;
                                            ret = record_too_long();
                                        }
                                    } else {
                                        ok = 0;
                                        ret = ERR(EFAULT);
                                    }
                                }
                            }
                        }
                        if (ok == 1 && tot != 0) {
                            ret = sys_write_record(a0, tot);
                        }
                        record_done();
                    }
                }
            } else {
                ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT);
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
                if (nr == SYS_wait4 && a3 == 0) {
                    p = a1;
                    if (p == 0 || p < USER_TOP - 4 + 1) {
                        ret = sys_wait4(a0, a2, a3, &st);
                        if (p != 0 && ret != 0 && ret < ERR_FIRST) {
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
                                    if (nr == SYS_getppid) {
                                        ret = sys_getppid();
                                    } else {
                                        if (nr == SYS_clone) {
                                            p = a2;
                                            q = a3;
                                            if ((p == 0 || p < USER_TOP - 4 + 1) && (q == 0 || q < USER_TOP - 4 + 1)) {
                                                ret = sys_clone(a0, a1, a2, a3, a4);
                                                if (p != 0 && ret < ERR_FIRST) {
                                                    left = clone_settid(p, ret);
                                                    if (left != 0) {
                                                        ret = ERR(EFAULT);
                                                    }
                                                }
                                            } else {
                                                ret = ERR(EFAULT);
                                            }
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
                                                        if (nr == SYS_rt_sigaction) {
                                                            p = a1;
                                                            q = a2;
                                                            if ((p == 0 || p < USER_TOP - SIGACTION_LEN + 1) && (q == 0 || q < USER_TOP - SIGACTION_LEN + 1)) {
                                                                left = 0;
                                                                if (p != 0) {
                                                                    left = copy_in_scratch(p, SIGACTION_LEN);
                                                                }
                                                                if (left != 0) {
                                                                    ret = ERR(EFAULT);
                                                                } else {
                                                                    ret = sys_rt_sigaction(a0, p != 0, q != 0, a3);
                                                                    if (q != 0 && ret < ERR_FIRST) {
                                                                        left = copy_out_scratch(q, SIGACTION_LEN);
                                                                        if (left != 0) {
                                                                            ret = ERR(EFAULT);
                                                                        }
                                                                    }
                                                                }
                                                            } else {
                                                                ret = ERR(EFAULT);
                                                            }
                                                        } else {
                                                            if (nr == SYS_rt_sigprocmask) {
                                                                p = a1;
                                                                q = a2;
                                                                if ((p == 0 || p < USER_TOP - SIGSET_LEN + 1) && (q == 0 || q < USER_TOP - SIGSET_LEN + 1)) {
                                                                    left = 0;
                                                                    if (p != 0) {
                                                                        left = copy_in_scratch(p, SIGSET_LEN);
                                                                    }
                                                                    if (left != 0) {
                                                                        ret = ERR(EFAULT);
                                                                    } else {
                                                                        ret = sys_rt_sigprocmask(a0, p != 0, q != 0, a3);
                                                                        if (q != 0 && ret < ERR_FIRST) {
                                                                            left = copy_out_scratch(q, SIGSET_LEN);
                                                                            if (left != 0) {
                                                                                ret = ERR(EFAULT);
                                                                            }
                                                                        }
                                                                    }
                                                                } else {
                                                                    ret = ERR(EFAULT);
                                                                }
                                                            } else {
                                                                if (nr == SYS_prlimit64) {
                                                                    p = a2;
                                                                    q = a3;
                                                                    if ((p == 0 || p < USER_TOP - RLIMIT_LEN + 1) && (q == 0 || q < USER_TOP - RLIMIT_LEN + 1)) {
                                                                        left = 0;
                                                                        if (p != 0) {
                                                                            left = copy_in_scratch(p, RLIMIT_LEN);
                                                                        }
                                                                        if (left != 0) {
                                                                            ret = ERR(EFAULT);
                                                                        } else {
                                                                            ret = sys_prlimit64(a0, a1, p != 0, q != 0);
                                                                            if (q != 0 && ret < ERR_FIRST) {
                                                                                left = copy_out_scratch(q, RLIMIT_LEN);
                                                                                if (left != 0) {
                                                                                    ret = ERR(EFAULT);
                                                                                }
                                                                            }
                                                                        }
                                                                    } else {
                                                                        ret = ERR(EFAULT);
                                                                    }
                                                                } else {
                                                                    if (nr == SYS_clock_gettime) {
                                                                        q = a1;
                                                                        if (q < USER_TOP - TIMESPEC_LEN + 1) {
                                                                            ret = sys_clock_gettime(a0);
                                                                            if (ret < ERR_FIRST) {
                                                                                left = copy_out_scratch(q, TIMESPEC_LEN);
                                                                                if (left != 0) {
                                                                                    ret = ERR(EFAULT);
                                                                                }
                                                                            }
                                                                        } else {
                                                                            ret = ERR(EFAULT);
                                                                        }
                                                                    } else {
                                                                        if (nr == SYS_nanosleep) {
                                                                            p = a0;
                                                                            if (p < USER_TOP - TIMESPEC_LEN + 1) {
                                                                                left = copy_in_scratch(p, TIMESPEC_LEN);
                                                                                if (left != 0) {
                                                                                    ret = ERR(EFAULT);
                                                                                } else {
                                                                                    ret = sys_nanosleep();
                                                                                }
                                                                            } else {
                                                                                ret = ERR(EFAULT);
                                                                            }
                                                                        } else {
                                                                            if (nr == SYS_uname) {
                                                                                q = a0;
                                                                                if (q < USER_TOP - UTS_LEN + 1) {
                                                                                    ret = sys_uname();
                                                                                    if (ret < ERR_FIRST) {
                                                                                        left = copy_out_scratch(q, UTS_LEN);
                                                                                        if (left != 0) {
                                                                                            ret = ERR(EFAULT);
                                                                                        }
                                                                                    }
                                                                                } else {
                                                                                    ret = ERR(EFAULT);
                                                                                }
                                                                            } else {
                                                                                if (nr == SYS_getrandom && (a2) % (GRND_FLAGS_WORD) < GRND_FLAGS_END) {
                                                                                    p = a0;
                                                                                    n = a1;
                                                                                    if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                        i = 0;
                                                                                        left = 0;
                                                                                        while (i < n && left == 0) {
                                                                                            k = n - i;
                                                                                            if (SYS_WRITE_MAX < k) {
                                                                                                k = SYS_WRITE_MAX;
                                                                                            }
                                                                                            left = copy_out_random(p + i, k);
                                                                                            if (left == 0) {
                                                                                                i = i + k;
                                                                                            }
                                                                                        }
                                                                                        if (left == 0) {
                                                                                            ret = n;
                                                                                        } else {
                                                                                            if (i == 0) {
                                                                                                ret = ERR(EFAULT);
                                                                                            } else {
                                                                                                ret = i;
                                                                                            }
                                                                                        }
                                                                                    } else {
                                                                                        ret = ERR(EFAULT);
                                                                                    }
                                                                                } else {
                                                                                    if (nr == SYS_arch_prctl) {
                                                                                        if (a0 == ARCH_GET_FS) {
                                                                                            q = a1;
                                                                                            if (q < USER_TOP - 8 + 1) {
                                                                                                ret = sys_arch_prctl_get_fs();
                                                                                                if (ret < ERR_FIRST) {
                                                                                                    left = copy_out_scratch(q, 8);
                                                                                                    if (left != 0) {
                                                                                                        ret = ERR(EFAULT);
                                                                                                    }
                                                                                                }
                                                                                            } else {
                                                                                                ret = ERR(EFAULT);
                                                                                            }
                                                                                        } else {
                                                                                            ret = sys_arch_prctl(a0, a1);
                                                                                        }
                                                                                    } else {
                                                                                        if (nr == SYS_set_tid_address) {
                                                                                            p = a0;
                                                                                            if (p == 0 || p < USER_TOP - 4 + 1) {
                                                                                            } else {
                                                                                                p = 0;
                                                                                            }
                                                                                            ret = sys_set_tid_address(p);
                                                                                        } else {
                                                                                            if (nr == SYS_set_robust_list) {
                                                                                                ret = sys_set_robust_list(a0, a1);
                                                                                            } else {
                                                                                                if (nr == SYS_brk) {
                                                                                                    ret = sys_brk(a0);
                                                                                                } else {
                                                                                                    if (nr == SYS_mmap) {
                                                                                                        ret = sys_mmap(a0, a1, a2, a3, a4, a5);
                                                                                                    } else {
                                                                                                        if (nr == SYS_munmap) {
                                                                                                            ret = sys_munmap(a0, a1);
                                                                                                        } else {
                                                                                                            if (nr == SYS_madvise) {
                                                                                                                ret = sys_madvise(a0, a1, a2);
                                                                                                            } else {
                                                                                                                if (nr == SYS_ioctl) {
                                                                                                                    n = sys_ioctl_len(a1);
                                                                                                                    if (n == 0) {
                                                                                                                        ret = sys_ioctl(a0, a1, a2);
                                                                                                                    } else {
                                                                                                                        p = a2;
                                                                                                                        if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                            left = copy_in_scratch(p, n);
                                                                                                                            if (left != 0) {
                                                                                                                                ret = ERR(EFAULT);
                                                                                                                            } else {
                                                                                                                                ret = sys_ioctl(a0, a1, a2);
                                                                                                                                if (ret < ERR_FIRST) {
                                                                                                                                    left = copy_out_scratch(p, n);
                                                                                                                                    if (left != 0) {
                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                    }
                                                                                                                                }
                                                                                                                            }
                                                                                                                        } else {
                                                                                                                            ret = ERR(EFAULT);
                                                                                                                        }
                                                                                                                    }
                                                                                                                } else {
                                                                                                                    if (nr == SYS_sched_yield) {
                                                                                                                        ret = sys_sched_yield();
                                                                                                                    } else {
                                                                                                                        if (nr == SYS_getuid) {
                                                                                                                            ret = sys_getuid();
                                                                                                                        } else {
                                                                                                                            if (nr == SYS_geteuid) {
                                                                                                                                ret = sys_getuid();
                                                                                                                            } else {
                                                                                                                                if (nr == SYS_getgid) {
                                                                                                                                    ret = sys_getgid();
                                                                                                                                } else {
                                                                                                                                    if (nr == SYS_getegid) {
                                                                                                                                        ret = sys_getgid();
                                                                                                                                    } else {
                                                                                                                                        if (nr == SYS_sigaltstack) {
                                                                                                                                            p = a0;
                                                                                                                                            q = a1;
                                                                                                                                            if ((p == 0 || p < USER_TOP - STACK_T_LEN + 1) && (q == 0 || q < USER_TOP - STACK_T_LEN + 1)) {
                                                                                                                                                left = 0;
                                                                                                                                                if (p != 0) {
                                                                                                                                                    left = copy_in_scratch(p, STACK_T_LEN);
                                                                                                                                                }
                                                                                                                                                if (left != 0) {
                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                } else {
                                                                                                                                                    ret = sys_sigaltstack(p != 0, q != 0);
                                                                                                                                                    if (q != 0 && ret < ERR_FIRST) {
                                                                                                                                                        left = copy_out_scratch(q, STACK_T_LEN);
                                                                                                                                                        if (left != 0) {
                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                        }
                                                                                                                                                    }
                                                                                                                                                }
                                                                                                                                            } else {
                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                            }
                                                                                                                                        } else {
                                                                                                                                            if (nr == SYS_rt_sigreturn) {
                                                                                                                                                p = sys_sigreturn_sp();
                                                                                                                                                if (p < USER_TOP - SIGFRAME_UC_LEN + 1) {
                                                                                                                                                    left = copy_in_scratch(p, SIGFRAME_UC_LEN);
                                                                                                                                                    if (left != 0) {
                                                                                                                                                        ret = sys_sigreturn_fail();
                                                                                                                                                    } else {
                                                                                                                                                        w = sys_sigreturn_fpstate();
                                                                                                                                                        if (w == 0) {
                                                                                                                                                        } else {
                                                                                                                                                            if (w < USER_TOP - FPSTATE_LEN + 1) {
                                                                                                                                                                left = copy_in_fpu(w);
                                                                                                                                                            } else {
                                                                                                                                                                left = 1;
                                                                                                                                                            }
                                                                                                                                                        }
                                                                                                                                                        if (left != 0) {
                                                                                                                                                            ret = sys_sigreturn_fail();
                                                                                                                                                        } else {
                                                                                                                                                            ret = sys_rt_sigreturn();
                                                                                                                                                        }
                                                                                                                                                    }
                                                                                                                                                } else {
                                                                                                                                                    ret = sys_sigreturn_fail();
                                                                                                                                                }
                                                                                                                                            } else {
                                                                                                                                                if (nr == SYS_mprotect) {
                                                                                                                                                    ret = sys_mprotect(a0, a1, a2);
                                                                                                                                                } else {
                                                                                                                                                    if (nr == SYS_futex) {
                                                                                                                                                        w = a0;
                                                                                                                                                        if (w < USER_TOP - 4 + 1) {
                                                                                                                                                            if (a1 == FUTEX_WAIT || a1 == (FUTEX_WAIT | FUTEX_PRIVATE_FLAG)) {
                                                                                                                                                                p = a3;
                                                                                                                                                                if (p == 0 || p < USER_TOP - TIMESPEC_LEN + 1) {
                                                                                                                                                                    left = 0;
                                                                                                                                                                    if (p != 0) {
                                                                                                                                                                        left = copy_in_scratch(p, TIMESPEC_LEN);
                                                                                                                                                                    }
                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                    } else {
                                                                                                                                                                        ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5);
                                                                                                                                                                    }
                                                                                                                                                                } else {
                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                }
                                                                                                                                                            } else {
                                                                                                                                                                ret = sys_futex(w, a1, a2, false, a3, a4, a5);
                                                                                                                                                            }
                                                                                                                                                        } else {
                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                        }
                                                                                                                                                    } else {
                                                                                                                                                        if (nr == SYS_tkill) {
                                                                                                                                                            ret = sys_tkill(a0, a1);
                                                                                                                                                        } else {
                                                                                                                                                            if (nr == SYS_tgkill) {
                                                                                                                                                                ret = sys_tgkill(a0, a1, a2);
                                                                                                                                                            } else {
                                                                                                                                                                if (nr == SYS_clock_nanosleep) {
                                                                                                                                                                    p = a2;
                                                                                                                                                                    if (p < USER_TOP - TIMESPEC_LEN + 1) {
                                                                                                                                                                        left = copy_in_scratch(p, TIMESPEC_LEN);
                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                        } else {
                                                                                                                                                                            ret = sys_clock_nanosleep(a0, a1);
                                                                                                                                                                        }
                                                                                                                                                                    } else {
                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                    }
                                                                                                                                                                } else {
                                                                                                                                                                    if (nr == SYS_read) {
                                                                                                                                                                        p = a1;
                                                                                                                                                                        n = a2;
                                                                                                                                                                        if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                            ret = sys_read(a0, p, n);
                                                                                                                                                                        } else {
                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                        }
                                                                                                                                                                    } else {
                                                                                                                                                                        if (nr == SYS_readv) {
                                                                                                                                                                            v = a1;
                                                                                                                                                                            c = a2;
                                                                                                                                                                            if (c < WRITEV_IOV_MAX + 1 && v < USER_TOP - WRITEV_IOV_BYTES + 1) {
                                                                                                                                                                                j = 0;
                                                                                                                                                                                tot = 0;
                                                                                                                                                                                ok = 1;
                                                                                                                                                                                ret = 0;
                                                                                                                                                                                while (j < c && ok == 1) {
                                                                                                                                                                                    left = copy_in_word(v + 16 * j, &w);
                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                    } else {
                                                                                                                                                                                        p = w;
                                                                                                                                                                                        left = copy_in_word(v + 16 * j + 8, &w);
                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                            ok = 0;
                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                        } else {
                                                                                                                                                                                            n = w;
                                                                                                                                                                                            if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                ret = sys_read(a0, p, n);
                                                                                                                                                                                                if (ret < ERR_FIRST) {
                                                                                                                                                                                                    tot = tot + ret;
                                                                                                                                                                                                    if (ret != n) {
                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                    }
                                                                                                                                                                                                    j = j + 1;
                                                                                                                                                                                                } else {
                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                }
                                                                                                                                                                                            } else {
                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                            }
                                                                                                                                                                                        }
                                                                                                                                                                                    }
                                                                                                                                                                                }
                                                                                                                                                                                if (tot != 0) {
                                                                                                                                                                                    ret = tot;
                                                                                                                                                                                } else {
                                                                                                                                                                                    if (ok == 1) {
                                                                                                                                                                                        ret = 0;
                                                                                                                                                                                    }
                                                                                                                                                                                }
                                                                                                                                                                            } else {
                                                                                                                                                                                ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT);
                                                                                                                                                                            }
                                                                                                                                                                        } else {
                                                                                                                                                                            if (nr == SYS_open) {
                                                                                                                                                                                p = a0;
                                                                                                                                                                                if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                    left = vfs_path_in(p);
                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                        ret = left;
                                                                                                                                                                                    } else {
                                                                                                                                                                                        ret = sys_openat(AT_FDCWD, a1, a2);
                                                                                                                                                                                    }
                                                                                                                                                                                } else {
                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                }
                                                                                                                                                                            } else {
                                                                                                                                                                                if (nr == SYS_openat) {
                                                                                                                                                                                    p = a1;
                                                                                                                                                                                    if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                        left = vfs_path_in(p);
                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                            ret = left;
                                                                                                                                                                                        } else {
                                                                                                                                                                                            ret = sys_openat(a0, a2, a3);
                                                                                                                                                                                        }
                                                                                                                                                                                    } else {
                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                    }
                                                                                                                                                                                } else {
                                                                                                                                                                                    if (nr == SYS_close) {
                                                                                                                                                                                        ret = sys_close(a0);
                                                                                                                                                                                    } else {
                                                                                                                                                                                        if (nr == SYS_lseek) {
                                                                                                                                                                                            ret = sys_lseek(a0, a1, a2);
                                                                                                                                                                                        } else {
                                                                                                                                                                                            if (nr == SYS_fstat) {
                                                                                                                                                                                                q = a1;
                                                                                                                                                                                                if (q < USER_TOP - STAT_LEN + 1) {
                                                                                                                                                                                                    ret = sys_fstat(a0);
                                                                                                                                                                                                    if (ret < ERR_FIRST) {
                                                                                                                                                                                                        left = copy_out_scratch(q, STAT_LEN);
                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                        }
                                                                                                                                                                                                    }
                                                                                                                                                                                                } else {
                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                }
                                                                                                                                                                                            } else {
                                                                                                                                                                                                if (nr == SYS_stat) {
                                                                                                                                                                                                    p = a0;
                                                                                                                                                                                                    if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                        left = vfs_path_in(p);
                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                            ret = left;
                                                                                                                                                                                                        } else {
                                                                                                                                                                                                            q = a1;
                                                                                                                                                                                                            if (q < USER_TOP - STAT_LEN + 1) {
                                                                                                                                                                                                                ret = sys_stat(AT_FDCWD, 0);
                                                                                                                                                                                                                if (ret < ERR_FIRST) {
                                                                                                                                                                                                                    left = copy_out_scratch(q, STAT_LEN);
                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                    }
                                                                                                                                                                                                                }
                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                            }
                                                                                                                                                                                                        }
                                                                                                                                                                                                    } else {
                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                    }
                                                                                                                                                                                                } else {
                                                                                                                                                                                                    if (nr == SYS_lstat) {
                                                                                                                                                                                                        p = a0;
                                                                                                                                                                                                        if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                            left = vfs_path_in(p);
                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                ret = left;
                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                q = a1;
                                                                                                                                                                                                                if (q < USER_TOP - STAT_LEN + 1) {
                                                                                                                                                                                                                    ret = sys_stat(AT_FDCWD, AT_SYMLINK_NOFOLLOW);
                                                                                                                                                                                                                    if (ret < ERR_FIRST) {
                                                                                                                                                                                                                        left = copy_out_scratch(q, STAT_LEN);
                                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                        }
                                                                                                                                                                                                                    }
                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                }
                                                                                                                                                                                                            }
                                                                                                                                                                                                        } else {
                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                        }
                                                                                                                                                                                                    } else {
                                                                                                                                                                                                        if (nr == SYS_newfstatat) {
                                                                                                                                                                                                            p = a1;
                                                                                                                                                                                                            if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                left = vfs_path_in(p);
                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                    ret = left;
                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                    q = a2;
                                                                                                                                                                                                                    if (q < USER_TOP - STAT_LEN + 1) {
                                                                                                                                                                                                                        ret = sys_stat(a0, a3);
                                                                                                                                                                                                                        if (ret < ERR_FIRST) {
                                                                                                                                                                                                                            left = copy_out_scratch(q, STAT_LEN);
                                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                            }
                                                                                                                                                                                                                        }
                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                    }
                                                                                                                                                                                                                }
                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                            }
                                                                                                                                                                                                        } else {
                                                                                                                                                                                                            if (nr == SYS_getdents64) {
                                                                                                                                                                                                                p = a1;
                                                                                                                                                                                                                n = a2;
                                                                                                                                                                                                                if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                    ret = sys_getdents64(a0, p, n);
                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                }
                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                if (nr == SYS_dup) {
                                                                                                                                                                                                                    ret = sys_dup(a0);
                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                    if (nr == SYS_dup2) {
                                                                                                                                                                                                                        ret = sys_dup2(a0, a1);
                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                        if (nr == SYS_dup3) {
                                                                                                                                                                                                                            ret = sys_dup3(a0, a1, a2);
                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                            if (nr == SYS_fcntl) {
                                                                                                                                                                                                                                ret = sys_fcntl(a0, a1, a2);
                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                if (nr == SYS_access) {
                                                                                                                                                                                                                                    p = a0;
                                                                                                                                                                                                                                    if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                                        left = vfs_path_in(p);
                                                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                                                            ret = left;
                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                            ret = sys_faccessat(AT_FDCWD, a1, 0);
                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                    if (nr == SYS_faccessat) {
                                                                                                                                                                                                                                        p = a1;
                                                                                                                                                                                                                                        if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                                            left = vfs_path_in(p);
                                                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                                                ret = left;
                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                ret = sys_faccessat(a0, a2, 0);
                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                        if (nr == SYS_getcwd) {
                                                                                                                                                                                                                                            q = a0;
                                                                                                                                                                                                                                            n = a1;
                                                                                                                                                                                                                                            if (SCRATCH_LEN < n) {
                                                                                                                                                                                                                                                n = SCRATCH_LEN;
                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                            if (n < USER_TOP + 1 && q < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                left = sys_getcwd(n, &len);
                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                    ret = left;
                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                    left = copy_out_scratch(q, len);
                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                        ret = len;
                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                            if (nr == SYS_chdir) {
                                                                                                                                                                                                                                                p = a0;
                                                                                                                                                                                                                                                if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                                                    left = vfs_path_in(p);
                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                        ret = left;
                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                        ret = sys_chdir();
                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                if (nr == SYS_readlinkat) {
                                                                                                                                                                                                                                                    q = a2;
                                                                                                                                                                                                                                                    n = (a3) % (INT_ARG_SPAN);
                                                                                                                                                                                                                                                    if (n == 0 || INT_ARG_MAX < n) {
                                                                                                                                                                                                                                                        ret = ERR(EINVAL);
                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                        if (SCRATCH_LEN < n) {
                                                                                                                                                                                                                                                            n = SCRATCH_LEN;
                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                        p = a1;
                                                                                                                                                                                                                                                        if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                                                            left = vfs_path_in(p);
                                                                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                                                                ret = left;
                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                len = sys_readlinkat(a0);
                                                                                                                                                                                                                                                                if (len < ERR_FIRST) {
                                                                                                                                                                                                                                                                    if (n < len) {
                                                                                                                                                                                                                                                                        len = n;
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                    if (len < USER_TOP + 1 && q < USER_TOP - len + 1) {
                                                                                                                                                                                                                                                                        left = copy_out_scratch(q, len);
                                                                                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                            ret = len;
                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                    ret = len;
                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                    if (nr == SYS_readlink) {
                                                                                                                                                                                                                                                        q = a1;
                                                                                                                                                                                                                                                        n = (a2) % (INT_ARG_SPAN);
                                                                                                                                                                                                                                                        if (n == 0 || INT_ARG_MAX < n) {
                                                                                                                                                                                                                                                            ret = ERR(EINVAL);
                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                            if (SCRATCH_LEN < n) {
                                                                                                                                                                                                                                                                n = SCRATCH_LEN;
                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                            p = a0;
                                                                                                                                                                                                                                                            if (p < USER_TOP - EXEC_STR_MAX + 1) {
                                                                                                                                                                                                                                                                left = vfs_path_in(p);
                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                    ret = left;
                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                    len = sys_readlinkat(AT_FDCWD);
                                                                                                                                                                                                                                                                    if (len < ERR_FIRST) {
                                                                                                                                                                                                                                                                        if (n < len) {
                                                                                                                                                                                                                                                                            len = n;
                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                        if (len < USER_TOP + 1 && q < USER_TOP - len + 1) {
                                                                                                                                                                                                                                                                            left = copy_out_scratch(q, len);
                                                                                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                ret = len;
                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                        ret = len;
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                        if (nr == SYS_pipe2) {
                                                                                                                                                                                                                                                            q = a0;
                                                                                                                                                                                                                                                            if (q < USER_TOP - 8 + 1) {
                                                                                                                                                                                                                                                                ret = sys_pipe2(a1);
                                                                                                                                                                                                                                                                if (ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                    left = copy_out_scratch(q, 8);
                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                        ret = sys_pipe2_abort();
                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                        sys_pipe2_commit();
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                            if (nr == SYS_pipe) {
                                                                                                                                                                                                                                                                q = a0;
                                                                                                                                                                                                                                                                if (q < USER_TOP - 8 + 1) {
                                                                                                                                                                                                                                                                    ret = sys_pipe2(0);
                                                                                                                                                                                                                                                                    if (ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                        left = copy_out_scratch(q, 8);
                                                                                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                                                                                            ret = sys_pipe2_abort();
                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                            sys_pipe2_commit();
                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                if (nr == SYS_poll) {
                                                                                                                                                                                                                                                                    p = a0;
                                                                                                                                                                                                                                                                    n = a1 * 8;
                                                                                                                                                                                                                                                                    if (a1 < POLL_MAX_FDS + 1 && n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                        ret = sys_poll(p, a1, a2);
                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                        ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT);
                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                    if (nr == SYS_setpgid) {
                                                                                                                                                                                                                                                                        ret = sys_setpgid(a0, a1);
                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                        if (nr == SYS_getpgid) {
                                                                                                                                                                                                                                                                            ret = sys_getpgid(a0);
                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                            if (nr == SYS_getpgrp) {
                                                                                                                                                                                                                                                                                ret = sys_getpgid(0);
                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                if (nr == SYS_setsid) {
                                                                                                                                                                                                                                                                                    ret = sys_setsid();
                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                    if (nr == SYS_getsid) {
                                                                                                                                                                                                                                                                                        ret = sys_getsid(a0);
                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                        if (nr == SYS_pause) {
                                                                                                                                                                                                                                                                                            ret = sys_pause();
                                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                                            if (nr == SYS_rt_sigsuspend) {
                                                                                                                                                                                                                                                                                                p = a0;
                                                                                                                                                                                                                                                                                                if (p < USER_TOP - SIGSET_LEN + 1) {
                                                                                                                                                                                                                                                                                                    left = copy_in_scratch(p, SIGSET_LEN);
                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                        ret = sys_rt_sigsuspend(a1);
                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                if (nr == SYS_select || nr == SYS_pselect6) {
                                                                                                                                                                                                                                                                                                    ok = 1;
                                                                                                                                                                                                                                                                                                    t0 = 0;
                                                                                                                                                                                                                                                                                                    t1 = 0;
                                                                                                                                                                                                                                                                                                    m = 0;
                                                                                                                                                                                                                                                                                                    v = 0;
                                                                                                                                                                                                                                                                                                    c = 0;
                                                                                                                                                                                                                                                                                                    if (nr == SYS_pselect6) {
                                                                                                                                                                                                                                                                                                        p = a5;
                                                                                                                                                                                                                                                                                                        if (p != 0) {
                                                                                                                                                                                                                                                                                                            if (p < USER_TOP - 16 + 1) {
                                                                                                                                                                                                                                                                                                                q = p;
                                                                                                                                                                                                                                                                                                                left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    v = w;
                                                                                                                                                                                                                                                                                                                    q = p + 8;
                                                                                                                                                                                                                                                                                                                    left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        c = w;
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                    if (ok == 1) {
                                                                                                                                                                                                                                                                                                        p = a4;
                                                                                                                                                                                                                                                                                                        if (p != 0) {
                                                                                                                                                                                                                                                                                                            if (p < USER_TOP - 16 + 1) {
                                                                                                                                                                                                                                                                                                                q = p;
                                                                                                                                                                                                                                                                                                                left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    t0 = w;
                                                                                                                                                                                                                                                                                                                    q = p + 8;
                                                                                                                                                                                                                                                                                                                    left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        t1 = w;
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                    if (ok == 1) {
                                                                                                                                                                                                                                                                                                        if (v != 0) {
                                                                                                                                                                                                                                                                                                            if (c != SIGSET_LEN) {
                                                                                                                                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                                                                                                                                ret = ERR(EINVAL);
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                p = v;
                                                                                                                                                                                                                                                                                                                if (p < USER_TOP - SIGSET_LEN + 1) {
                                                                                                                                                                                                                                                                                                                    q = p;
                                                                                                                                                                                                                                                                                                                    left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        m = w;
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                    if (ok == 1) {
                                                                                                                                                                                                                                                                                                        n = sys_select_len(a0);
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            p = a1;
                                                                                                                                                                                                                                                                                                            if (p != 0 && n != 0) {
                                                                                                                                                                                                                                                                                                                if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    left = copy_in_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        sys_select_set(0);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            p = a2;
                                                                                                                                                                                                                                                                                                            if (p != 0 && n != 0) {
                                                                                                                                                                                                                                                                                                                if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    left = copy_in_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        sys_select_set(1);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            p = a3;
                                                                                                                                                                                                                                                                                                            if (p != 0 && n != 0) {
                                                                                                                                                                                                                                                                                                                if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    left = copy_in_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        sys_select_set(2);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            ret = sys_select(a0, a1 != 0, a2 != 0, a3 != 0, a4 != 0, t0, t1, nr == SYS_pselect6, v != 0, m);
                                                                                                                                                                                                                                                                                                            if (ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                                                                p = a1;
                                                                                                                                                                                                                                                                                                                if (p != 0 && n != 0 && n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    sys_select_get(0);
                                                                                                                                                                                                                                                                                                                    left = copy_out_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                p = a2;
                                                                                                                                                                                                                                                                                                                if (p != 0 && n != 0 && n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    sys_select_get(1);
                                                                                                                                                                                                                                                                                                                    left = copy_out_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                p = a3;
                                                                                                                                                                                                                                                                                                                if (p != 0 && n != 0 && n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    sys_select_get(2);
                                                                                                                                                                                                                                                                                                                    left = copy_out_scratch(p, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                            q = a4;
                                                                                                                                                                                                                                                                                                            if (q != 0 && q < USER_TOP - TIMESPEC_LEN + 1) {
                                                                                                                                                                                                                                                                                                                sys_time_left();
                                                                                                                                                                                                                                                                                                                left = copy_out_scratch(q, TIMESPEC_LEN);
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                    if (nr == SYS_ppoll) {
                                                                                                                                                                                                                                                                                                        ok = 1;
                                                                                                                                                                                                                                                                                                        t0 = 0;
                                                                                                                                                                                                                                                                                                        t1 = 0;
                                                                                                                                                                                                                                                                                                        m = 0;
                                                                                                                                                                                                                                                                                                        v = 0;
                                                                                                                                                                                                                                                                                                        c = 0;
                                                                                                                                                                                                                                                                                                        p = a2;
                                                                                                                                                                                                                                                                                                        if (p != 0) {
                                                                                                                                                                                                                                                                                                            if (p < USER_TOP - 16 + 1) {
                                                                                                                                                                                                                                                                                                                q = p;
                                                                                                                                                                                                                                                                                                                left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    t0 = w;
                                                                                                                                                                                                                                                                                                                    q = p + 8;
                                                                                                                                                                                                                                                                                                                    left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        t1 = w;
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            v = a3;
                                                                                                                                                                                                                                                                                                            if (v != 0) {
                                                                                                                                                                                                                                                                                                                if (a4 != SIGSET_LEN) {
                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                    ret = ERR(EINVAL);
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    p = v;
                                                                                                                                                                                                                                                                                                                    if (p < USER_TOP - SIGSET_LEN + 1) {
                                                                                                                                                                                                                                                                                                                        q = p;
                                                                                                                                                                                                                                                                                                                        left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                        if (left != 0) {
                                                                                                                                                                                                                                                                                                                            ok = 0;
                                                                                                                                                                                                                                                                                                                            ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                                                                            m = w;
                                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        ok = 0;
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                        if (ok == 1) {
                                                                                                                                                                                                                                                                                                            p = a0;
                                                                                                                                                                                                                                                                                                            n = a1 * 8;
                                                                                                                                                                                                                                                                                                            if (a1 < POLL_MAX_FDS + 1 && n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                ret = sys_ppoll(p, a1, a2 != 0, t0, t1, v != 0, m);
                                                                                                                                                                                                                                                                                                                q = a2;
                                                                                                                                                                                                                                                                                                                if (q != 0 && q < USER_TOP - TIMESPEC_LEN + 1) {
                                                                                                                                                                                                                                                                                                                    sys_time_left();
                                                                                                                                                                                                                                                                                                                    left = copy_out_scratch(q, TIMESPEC_LEN);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT);
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                        if (nr == SYS_sched_getaffinity) {
                                                                                                                                                                                                                                                                                                            q = a2;
                                                                                                                                                                                                                                                                                                            ret = sys_sched_getaffinity(a0, a1);
                                                                                                                                                                                                                                                                                                            if (ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                                                                n = ret;
                                                                                                                                                                                                                                                                                                                if (CPUMASK_LEN < n) {
                                                                                                                                                                                                                                                                                                                    n = CPUMASK_LEN;
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                if (n < USER_TOP + 1 && q < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                    left = copy_out_scratch(q, n);
                                                                                                                                                                                                                                                                                                                    if (left != 0) {
                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                                                            if (nr == SYS_getrandom) {
                                                                                                                                                                                                                                                                                                                ret = ERR(EINVAL);
                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                if (nr == SYS_eventfd2) {
                                                                                                                                                                                                                                                                                                                    ret = sys_eventfd2(a0, a1);
                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                    if (nr == SYS_epoll_create1) {
                                                                                                                                                                                                                                                                                                                        ret = sys_epoll_create1(a0);
                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                        if (nr == SYS_epoll_ctl) {
                                                                                                                                                                                                                                                                                                                            p = a3;
                                                                                                                                                                                                                                                                                                                            if (p == 0 || p < USER_TOP - EPOLL_EVENT_LEN + 1) {
                                                                                                                                                                                                                                                                                                                                left = 0;
                                                                                                                                                                                                                                                                                                                                if (p != 0) {
                                                                                                                                                                                                                                                                                                                                    left = copy_in_scratch(p, EPOLL_EVENT_LEN);
                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                                    ret = sys_epoll_ctl(a0, a1, a2, p != 0);
                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                                                                            if (nr == SYS_epoll_wait || nr == SYS_epoll_pwait) {
                                                                                                                                                                                                                                                                                                                                ok = 1;
                                                                                                                                                                                                                                                                                                                                t0 = 0;
                                                                                                                                                                                                                                                                                                                                t1 = 0;
                                                                                                                                                                                                                                                                                                                                m = 0;
                                                                                                                                                                                                                                                                                                                                v = 0;
                                                                                                                                                                                                                                                                                                                                c = 0;
                                                                                                                                                                                                                                                                                                                                if (nr == SYS_epoll_pwait) {
                                                                                                                                                                                                                                                                                                                                    v = a4;
                                                                                                                                                                                                                                                                                                                                    if (v != 0) {
                                                                                                                                                                                                                                                                                                                                        if (a5 != SIGSET_LEN) {
                                                                                                                                                                                                                                                                                                                                            ok = 0;
                                                                                                                                                                                                                                                                                                                                            ret = ERR(EINVAL);
                                                                                                                                                                                                                                                                                                                                        } else {
                                                                                                                                                                                                                                                                                                                                            p = v;
                                                                                                                                                                                                                                                                                                                                            if (p < USER_TOP - SIGSET_LEN + 1) {
                                                                                                                                                                                                                                                                                                                                                q = p;
                                                                                                                                                                                                                                                                                                                                                left = copy_in_word(q, &w);
                                                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                                                    ok = 0;
                                                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                                                    m = w;
                                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                                                ok = 0;
                                                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                                if (ok == 1) {
                                                                                                                                                                                                                                                                                                                                    p = a1;
                                                                                                                                                                                                                                                                                                                                    c = a2;
                                                                                                                                                                                                                                                                                                                                    if (EPOLL_WATCH_MAX < c) {
                                                                                                                                                                                                                                                                                                                                        c = EPOLL_WATCH_MAX;
                                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                                    n = c * EPOLL_EVENT_LEN;
                                                                                                                                                                                                                                                                                                                                    if (n < USER_TOP + 1 && p < USER_TOP - n + 1) {
                                                                                                                                                                                                                                                                                                                                        ret = sys_epoll_pwait(a0, p, a2, c, a3, v != 0, m, true);
                                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                                        ret = sys_epoll_pwait(a0, 0, a2, c, a3, v != 0, m, false);
                                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                                if (nr == SYS_wait4) {
                                                                                                                                                                                                                                                                                                                                    p = a1;
                                                                                                                                                                                                                                                                                                                                    q = a3;
                                                                                                                                                                                                                                                                                                                                    if (p == 0 || p < USER_TOP - 4 + 1) {
                                                                                                                                                                                                                                                                                                                                        ret = sys_wait4(a0, a2, a3, &st);
                                                                                                                                                                                                                                                                                                                                        if (p != 0 && ret != 0 && ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                                                                                            left = copy_out_word(p, st);
                                                                                                                                                                                                                                                                                                                                            if (left != 0) {
                                                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                                                        if (ret != 0 && ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                                                                                            if (q < USER_TOP - RUSAGE_LEN + 1) {
                                                                                                                                                                                                                                                                                                                                                left = copy_out_scratch(q, RUSAGE_LEN);
                                                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                                        ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                    }
                                                                                                                                                                                                                                                                                                                                } else {
                                                                                                                                                                                                                                                                                                                                    if (nr == SYS_getrusage) {
                                                                                                                                                                                                                                                                                                                                        q = a1;
                                                                                                                                                                                                                                                                                                                                        ret = sys_getrusage(a0);
                                                                                                                                                                                                                                                                                                                                        if (ret < ERR_FIRST) {
                                                                                                                                                                                                                                                                                                                                            if (q < USER_TOP - RUSAGE_LEN + 1) {
                                                                                                                                                                                                                                                                                                                                                left = copy_out_scratch(q, RUSAGE_LEN);
                                                                                                                                                                                                                                                                                                                                                if (left != 0) {
                                                                                                                                                                                                                                                                                                                                                    ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                                }
                                                                                                                                                                                                                                                                                                                                            } else {
                                                                                                                                                                                                                                                                                                                                                ret = ERR(EFAULT);
                                                                                                                                                                                                                                                                                                                                            }
                                                                                                                                                                                                                                                                                                                                        }
                                                                                                                                                                                                                                                                                                                                    } else {
                                                                                                                                                                                                                                                                                                                                        sys_enosys(nr);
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
                }
            }
        }
    }
    return ret;
}
