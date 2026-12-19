/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted syscall/dispatch.c
 * (syscall/dispatch.lean names each by the text of its call). Those
 * that touch user memory do so through the HAL's user-access sites
 * (arch/x86_64/hal/user.c, uaccess_site.S), each under the precondition
 * the dispatcher proves at its call (dispatch.lean, sites_checked):
 * the range is inside the user half and bounded. Each returns the
 * bytes it could not copy, 0 when the range was mapped and
 * accessible. All run in thread context with no core lock held
 * (arch/INVARIANTS.md, "User memory access"). The others take no
 * pointer: proc/proc.c, proc/exec.c and proc/sys.c. The primitives
 * that make a copy themselves (copy_in_scratch, copy_out_scratch,
 * copy_in_word, copy_out_word, copy_out_random, exec_path) are not
 * trusted text: they are emitted (syscall/ucopy.c, from
 * syscall/ucopy.lean; syscall/ucopy_prims.h), and the rest reach user
 * memory only through them. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* The file calls (files/calls.c). read, write and getdents64 take
 * the descriptor and the whole checked range [p, p + n) and hand it
 * to the emitted copies (files/rw.c), whose proof keeps every chunk
 * inside it; the result is the count moved or an error. */
uint64_t sys_read(uint32_t fd, uint64_t p, uint64_t n, bool vector);
uint64_t sys_write(uint32_t fd, uint64_t p, uint64_t n);
uint64_t sys_getdents64(uint32_t fd, uint64_t p, uint64_t n);
/* writev on a record file (files/netdev_glue.c; dispatch.lean's
 * `gather`). sys_fd_record: 0 when fd names no FILE_RECORD file open
 * for writing; else the room of the stage it took for the call,
 * 1..RECORD_MSG_MAX (the device's message size, or less), or an error
 * above RECORD_MSG_MAX with nothing taken (ENOMEM); holds no
 * reference after. vfs_copy_in_chunk: the file layer's chunk copy
 * (emitted, syscall/ucopy.c; precondition n <= SYS_WRITE_MAX and
 * p + n <= USER_TOP), the bytes not copied. record_put(off, k): the k
 * bytes it copied, from the thread's chunk buffer to its record stage
 * at off (off + k <= the room, which the dispatcher proves; a panic
 * otherwise). record_too_long(): the device's answer to a message
 * longer than the room. sys_write_record(fd, tot): the stage's first
 * tot bytes handed to fd's write once, its answer (EBADF when fd no
 * longer names a record file open for writing). record_done(): the
 * stage's frames given back, once on every path after a room was
 * answered (record_done_once). */
uint64_t sys_fd_record(uint32_t fd);
uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n);
void record_put(uint64_t off, uint64_t k);
uint64_t record_too_long(void);
uint64_t sys_write_record(uint32_t fd, uint64_t tot);
void record_done(void);
/* A path into the thread's path buffer (exec's copy; precondition
 * p + EXEC_STR_MAX <= USER_TOP): 0, EFAULT, or ENAMETOOLONG. */
uint64_t vfs_path_in(uint64_t p);
/* Every dirfd here is already sign-extended from the low 32 bits
 * by dispatch, including both arguments of linkat and renameat2. */
/* Over the path buffer: open at a directory descriptor or AT_FDCWD;
 * stat into the scratch area (STAT_LEN); access; chdir; readlinkat
 * (a link's text into the scratch area, no NUL, and its length, at
 * most SCRATCH_LEN; EINVAL for a path that is no link). */
uint64_t sys_openat(uint64_t dirfd, uint64_t flags, uint64_t mode);
uint64_t sys_stat(uint64_t dirfd, uint64_t atflags);
/* Validate before path input. Return 1 for a prepared empty path,
 * 0 for normal input or a negative errno. statx fills 256 bytes. */
uint64_t statx_begin(int32_t fd, bool null_path, uint32_t flags, uint32_t mask);
uint64_t sys_statx(uint64_t dirfd, uint32_t flags, uint32_t mask);
uint64_t sys_faccessat(uint64_t dirfd, uint64_t mode, uint64_t atflags);
uint64_t sys_chdir(void);
uint64_t sys_fchdir(uint32_t fd);
uint64_t sys_chroot(void);
uint64_t sys_pivot_root(void);
uint64_t sys_mknodat(uint64_t dirfd, uint64_t mode);
uint64_t sys_readlinkat(uint64_t dirfd);
/* statfs of the path buffer's vnode, and fstatfs of a descriptor's
 * file: the struct statfs into the scratch area (STATFS_LEN). */
uint64_t sys_statfs(uint64_t dirfd);
uint64_t sys_fstatfs(uint32_t fd);
/* mount and umount2 (files/mountcall.c). mount_type_in: mount's type
 * into the thread's chunk buffer (precondition p + EXEC_STR_MAX <=
 * USER_TOP), 0 or EFAULT (a type with no NUL within EXEC_STR_MAX is
 * kept as the empty type, which no filesystem is); mount_data_in: its
 * data string into the scratch area (p + SCRATCH_LEN <= USER_TOP), 0,
 * EFAULT, or EINVAL with no NUL within SCRATCH_LEN. Each hands p
 * unchanged to the emitted copy_in_str with that bound and that
 * buffer. sys_mount: the target in the path buffer, told which of
 * the source, the type and the data were given; sys_umount2_flags:
 * EINVAL for a flag the reference kernel does not know, before the
 * path; sys_umount2: the target in the path buffer. */
uint64_t mount_type_in(uint64_t p);
uint64_t mount_data_in(uint64_t p);
uint64_t sys_mount(bool have_src, bool have_type, uint64_t flags, bool have_data);
uint64_t sys_umount2_flags(uint64_t flags);
uint64_t sys_umount2(uint64_t flags);
/* files/calls.c: unlink and unlinkat of the path in the path buffer
 * (a name that is not a directory's; AT_REMOVEDIR is ENOSYS until
 * rmdir is: PLAN.md, w2d). */
uint64_t sys_unlink(void);
uint64_t sys_unlinkat(uint64_t dirfd, uint64_t flags);
uint64_t sys_mkdir(uint64_t mode);
uint64_t sys_mkdirat(uint64_t dirfd, uint64_t mode);
uint64_t sys_rmdir(void);
/* files/calls.c: rename and links (PLAN.md, w2e and w2f).
 * vfs_path2_in: rename's or link's first path, or symlink's target,
 * into the thread's chunk buffer
 * (precondition p + EXEC_STR_MAX <= USER_TOP; the emitted
 * copy_in_str): 0, EFAULT, or ENAMETOOLONG. sys_linkat_flags: EINVAL
 * for a flag but AT_SYMLINK_FOLLOW and AT_EMPTY_PATH, before the
 * paths. sys_linkat and sys_link: the old path in the chunk buffer,
 * the new in the path buffer; sys_symlinkat and sys_symlink: the
 * target in the chunk buffer, the new name in the path buffer. */
uint64_t vfs_path2_in(uint64_t p);
/* sys_rename_flags checks the low 32 bits before both copies.
 * sys_renameat2 takes the same buffers as linkat. */
uint64_t sys_rename_flags(uint64_t flags);
uint64_t sys_renameat2(uint64_t olddirfd, uint64_t newdirfd, uint64_t flags);
uint64_t sys_linkat_flags(uint64_t flags);
uint64_t sys_linkat(uint64_t olddirfd, uint64_t newdirfd, uint64_t flags);
uint64_t sys_link(void);
uint64_t sys_symlinkat(uint64_t newdirfd);
uint64_t sys_symlink(void);


/* The socket calls (files/sockcall.c, trusted, over files/sock.h's
 * family operations; socketpair's first half is files/unix_glue.c's).
 * sys_socketpair: a pair made and two descriptors reserved, the two
 * numbers kept in the scratch area as sys_pipe2 keeps them, so the
 * dispatcher's copy is followed by sys_pipe2_commit or
 * sys_pipe2_abort; an error, and nothing made. sys_send_begin,
 * sys_recv_begin, sys_sendmsg_begin and sys_recvmsg_begin: 0 with the
 * call's state begun, or an error with none (the msghdr is read from
 * the scratch area); after a 0 the matching _end runs on every path
 * and answers the call's result. sock_ctl_len and sock_ctl_ptr: the
 * control range the msghdr named, as numbers; the dispatcher checks
 * the range. sock_ctl_in and sock_ctl_out: k <= SYS_WRITE_MAX bytes
 * at p, which the dispatcher checked inside that range, through
 * vfs_copy_in_chunk and vfs_copy_out_chunk and the thread's chunk
 * buffer; the count not copied. sock_iov and sock_iovlen: the vector
 * the msghdr named, checked by the dispatcher as writev's.
 * sys_recvmsg_ctl: the control bytes to copy out, at most what the
 * msghdr gave room for; the msghdr's answer in the scratch area.
 * sys_getsockopt: the value in the scratch area; sys_getsockopt_len
 * its length, at most SOCK_OPT_MAX; sys_getsockopt_put that length
 * into the scratch area's first four bytes. None dereferences a user
 * pointer but through those copies. */
uint64_t sys_socketpair(uint64_t domain, uint64_t type, uint64_t protocol);
uint64_t sys_shutdown(uint32_t fd, uint64_t how);
uint64_t sys_send_begin(uint32_t fd, uint64_t flags, uint64_t addr, uint64_t alen);
uint64_t sys_send_end(uint32_t fd, uint64_t n, uint64_t ret);
uint64_t sys_recv_begin(uint32_t fd, uint64_t flags);
uint64_t sys_recv_end(uint64_t ret);
uint64_t sys_sendmsg_begin(uint32_t fd, uint64_t flags);
uint64_t sys_sendmsg_ctl(uint32_t fd);
uint64_t sys_sendmsg_end(uint32_t fd, uint64_t ret);
uint64_t sys_recvmsg_begin(uint32_t fd, uint64_t flags);
uint64_t sys_recvmsg_ctl(uint32_t fd);
uint64_t sys_recvmsg_end(uint64_t ret);
uint64_t sock_iov(void);
uint64_t sock_iovlen(void);
uint64_t sock_ctl_ptr(void);
uint64_t sock_ctl_len(void);
uint64_t sock_ctl_in(uint64_t p, uint64_t k);
uint64_t sock_ctl_out(uint64_t p, uint64_t k);
uint64_t sys_getsockopt(uint32_t fd, uint64_t level, uint64_t opt);
uint64_t sys_getsockopt_len(void);
void sys_getsockopt_put(void);
uint64_t sys_setsockopt(uint32_t fd, uint64_t level, uint64_t opt, uint64_t has_val);
/* Names (n2c; files/sockcall.c). sock_fd_check: 0, or EBADF or
 * ENOTSOCK, before an address is copied. sock_name_len: the bytes of
 * an address to copy in, at most SOCK_NAME_MAX, or EINVAL; the
 * dispatcher checks the bound and the range and copies them into the
 * scratch area, then sys_bind or sys_send_name takes them from there.
 * sys_getname: the socket's name (peer 0) or its peer's (peer 1)
 * kept in the call's state. sock_name_out, after the program's
 * length was copied into the scratch area: EINVAL for a negative
 * one, else 0 with the name cut to it laid in the scratch area,
 * sock_name_n bytes (at most SOCK_NAME_MAX), and sock_name_put the
 * whole length as the int to copy back. sock_msg_namelen and
 * sock_msg_name: a sendmsg's msg_name as the msghdr gave it, its
 * bytes at most SOCK_NAME_MAX (sys_sendmsg_begin refused a negative
 * length), and where it is;
 * sock_msg_nameout: a recvmsg's source cut to the msghdr's room, in
 * the scratch area, the bytes to copy (at most SOCK_NAME_MAX).
 * sock_devname_len: the bytes of SO_BINDTODEVICE's name to copy in,
 * at most IFNAMSIZ - 1, or EINVAL; sys_setsockopt_buf: setsockopt
 * with that many bytes in the scratch area. */
uint64_t sock_fd_check(uint32_t fd);
uint64_t sock_name_len(uint64_t len);
uint64_t sys_bind(uint32_t fd, uint64_t n);
uint64_t sys_getname(uint32_t fd, uint64_t peer);
uint64_t sock_name_out(void);
uint64_t sock_name_n(void);
void sock_name_put(void);
void sys_send_name(uint64_t n);
uint64_t sock_msg_namelen(void);
uint64_t sock_msg_name(void);
uint64_t sock_msg_nameout(void);
uint64_t sock_devname_len(uint64_t len);
uint64_t sys_setsockopt_buf(uint32_t fd, uint64_t level, uint64_t opt, uint64_t n);
/* files/sockcall.c and files/sock_glue.c: listeners (PLAN.md, n2f.2).
 * sys_listen. sys_accept: accept's and accept4's first half, as
 * sys_pipe2's: a descriptor reserved, a waiting connection taken (it
 * may sleep for one), its file and its peer's address kept in the
 * call's state; 0, or the error with nothing kept. Then, the address
 * copied out if the program asked (sock_name_out and the sites after
 * it, as getpeername's), sys_accept_commit, the file into its
 * descriptor, which it answers; or, on a fault, sys_accept_abort, the
 * descriptor given back and the file put. sys_connect_name: connect
 * with an address of n bytes (0..SOCK_NAME_MAX) in the scratch area,
 * for every length but SOCKADDR_IN_LEN, which is sys_connect's. */
uint64_t sys_listen(uint32_t fd, uint64_t backlog);
uint64_t sys_accept(uint32_t fd, uint64_t flags);
uint64_t sys_accept_commit(void);
void sys_accept_abort(void);
uint64_t sys_connect_name(uint32_t fd, uint64_t n);
/* files/calls.c: the attribute calls (PLAN.md, w2c), each through
 * the node's filesystem's setattr. The path ones read the path in the
 * path buffer; sys_utimensat reads its two timespecs from the
 * scratch area where has_times, and a path where has_path. */
uint64_t sys_fchmodat(uint64_t dirfd, uint64_t mode);
uint64_t sys_fchmod(uint32_t fd, uint64_t mode);
uint64_t sys_fchownat(uint64_t dirfd, uint64_t uid, uint64_t gid, uint64_t flags);
uint64_t sys_fchown(uint32_t fd, uint64_t uid, uint64_t gid);
uint64_t sys_utimensat(uint64_t dirfd, bool has_path, bool has_times, uint64_t flags);
uint64_t sys_truncate(uint64_t len);
uint64_t sys_ftruncate(uint32_t fd, uint64_t len);
uint64_t sys_fsync(uint32_t fd, bool datasync);
uint64_t sys_fadvise64(uint32_t fd, uint64_t offset, uint64_t len, uint32_t advice);
uint64_t sys_sync_file_range(uint32_t fd, uint64_t offset, uint64_t len, uint32_t flags);

/* Pin both descriptions across offset copyin, I/O and copyout.
 * Always call range_end, even if range_begin failed. */
uint64_t range_begin(uint32_t in, uint32_t out, uint64_t *src, uint64_t *dst);
void range_end(uint64_t src, uint64_t dst);
void range_offset(uint64_t start, uint64_t done);
uint64_t sys_copy_file_range(uint64_t src, bool has_in, uint64_t x, uint64_t dst,
                             bool has_out, uint64_t y, uint64_t len, uint32_t flags);

/* Check extension bytes, then decode the prefix in scratch. */
uint64_t clone3_tail(uint64_t n);
uint64_t clone3_args(uint64_t n, uint64_t *flags, uint64_t *stack, uint64_t *ptid,
                     uint64_t *ctid, uint64_t *tls);
uint64_t sys_umask(uint64_t mask);
/* files/calls.c: pread64 and pwrite64, the range [p, p + n) checked
 * whole as read's and write's, at off, the position untouched. */
uint64_t sys_pread64(uint32_t fd, uint64_t p, uint64_t n, uint64_t off);
uint64_t sys_pwrite64(uint32_t fd, uint64_t p, uint64_t n, uint64_t off);
/* Descriptors alone. */
uint64_t sys_close(uint32_t fd);
uint64_t sys_lseek(uint32_t fd, uint64_t off, uint64_t whence);
uint64_t sys_fstat(uint32_t fd);
uint64_t sys_dup(uint32_t fd);
uint64_t sys_dup2(uint32_t oldfd, uint32_t newfd);
uint64_t sys_dup3(uint32_t oldfd, uint32_t newfd, uint64_t flags);
uint64_t sys_fcntl(uint32_t fd, uint64_t cmd, uint64_t arg);
/* getcwd: the path into the scratch area, its length with the NUL
 * in *len (at most n, which is at most SCRATCH_LEN): 0 or an error. */
uint64_t sys_getcwd(uint64_t n, uint64_t *len);
/* pipe2: two descriptors reserved, their numbers into the scratch
 * area, eight bytes; then, after the dispatcher's copy of those out,
 * exactly one of sys_pipe2_commit (the copy moved every byte: the two
 * files are installed) and sys_pipe2_abort (it faulted: the
 * descriptors are given back and the files put; ERR(EFAULT)). Emitted,
 * files/pipe2call.c. */
uint64_t sys_pipe2(uint64_t flags);
void sys_pipe2_commit(void);
uint64_t sys_pipe2_abort(void);
/* poll: nfds pollfds of eight bytes at user address p, inside the
 * user half (the dispatcher checked it), read a pollfd at a time and
 * their revents written back by the emitted scan, files/pollscan.c;
 * the count ready, or an error. */
uint64_t sys_poll(uint64_t p, uint64_t nfds, uint64_t timeout);
/* ppoll: poll with its timeout as two words the dispatcher read
 * (seconds, nanoseconds; has_time false waits for ever) and its
 * signal set as one (has_mask false leaves the mask alone).
 * select and pselect6: sys_select_len is the bytes of a descriptor
 * set of n bits, n cut to the table's size as fd_size reads it
 * (FD_SMALL or FD_MAX; whole words of eight bytes, at most
 * SEL_SET_BYTES = 128, the bound dispatch.lean's copies are proved
 * against), the cut kept for the sys_select that follows it;
 * sys_select_set(k) keeps set k (0 read,
 * 1 write, 2 exception) from the scratch area, sys_select_get(k)
 * puts set k's answer there; sys_select scans and waits, its timeout
 * a timeval's two words, or a timespec's when pselect is set; the
 * count ready, or an error. sys_time_left puts the time left of the
 * last of these calls in the scratch area, TIMESPEC_LEN bytes in the
 * call's own form. None is given a user address. */
uint64_t sys_ppoll(uint64_t p, uint64_t nfds, bool has_time, uint64_t sec, uint64_t nsec, bool has_mask, uint64_t mask);
uint64_t sys_select_len(uint64_t n);
void sys_select_set(uint64_t k);
void sys_select_get(uint64_t k);
uint64_t sys_select(uint64_t n, bool has_r, bool has_w, bool has_e, bool has_time, uint64_t sec, uint64_t frac,
                    bool pselect, bool has_mask, uint64_t mask);
void sys_time_left(void);

/* getrandom's source, one chunk: n random bytes to [p, p + n), the
 * same precondition. */
uint64_t copy_out_random(uint64_t p, uint64_t n);

/* execve: reset the thread's exec buffer; copy the path (at most
 * EXEC_STR_MAX bytes to its NUL; precondition p + EXEC_STR_MAX <=
 * USER_TOP); read one pointer of a vector (precondition: the word is
 * inside the user half; writev reads its iovecs with it too); copy
 * argument or environment string i (at most EXEC_ARG_STR_MAX bytes;
 * precondition w + EXEC_ARG_STR_MAX <= USER_TOP). copy_in_word and the
 * string copies report a fault as nonzero; a string longer than
 * EXEC_ARG_STR_MAX returns E2BIG. */
void exec_begin(void);
void exec_end(void);
uint64_t exec_path(uint64_t p);
uint64_t copy_in_word(uint64_t q, uint64_t *w);
uint64_t exec_arg(uint64_t i, uint64_t w);
uint64_t exec_env(uint64_t i, uint64_t w);
/* Build the image named by the buffer's path with its argc arguments
 * and envc environment strings, replace the calling thread's space
 * and rewrite its frame to enter it; 0, or an error, with nothing
 * changed. exec_image_kernel is the kernel's own exec of init: the
 * buffer filled with the name alone, then the same. */
uint64_t sys_exec_image(uint64_t argc, uint64_t envc);
struct trap_frame;
uint64_t exec_image_kernel(const char *name, struct trap_frame *f);

/* wait4: wait for a child (pid, or -1 for any; WNOHANG in options),
 * returning its pid with its status in *st, 0 (WNOHANG, none ready)
 * or an error. The status is copied out by copy_out_word
 * (precondition: p != 0 and p + 4 <= USER_TOP, four bytes written).
 * With rusage not 0 the scratch area holds the child's struct rusage
 * (RUSAGE_LEN bytes) when a pid is returned, for copy_out_scratch;
 * the pointer itself is the dispatcher's. getrusage: who's struct
 * rusage into the scratch area, 0, or EINVAL for a who it does not
 * know. */
uint64_t sys_wait4(uint64_t pid, uint32_t options, uint64_t rusage, uint64_t *st);
uint64_t sys_getrusage(uint64_t who);
uint64_t copy_out_word(uint64_t p, uint64_t st);
/* clone's CLONE_PARENT_SETTID write of the child's id to p after the
 * call (precondition as copy_out_word's), if the call asked for it. */
uint64_t clone_settid(uint64_t p, uint64_t tid);

/* The structure copies (proc/sys.c): n bytes from [p, p + n) into
 * the thread's scratch area, or from it to [q, q + n). Precondition:
 * n <= SCRATCH_LEN and the range inside the user half. The primitive
 * between the two reads the structure the copy-in left and leaves
 * the one the copy-out takes. */
uint64_t copy_in_scratch(uint64_t p, uint64_t n);
uint64_t copy_out_scratch(uint64_t q, uint64_t n);

/* The primitives over scratch (proc/sys.c and proc/proc.c): has_in and
 * has_out say which pointers the caller gave. */
uint64_t sys_rt_sigaction(uint32_t sig, bool has_act, bool has_oact, uint64_t setsize);
uint64_t sys_rt_sigprocmask(uint32_t how, bool has_set, bool has_oset, uint64_t setsize);
uint64_t sys_prlimit64(int32_t pid, uint32_t resource, bool has_new, bool has_old);
uint64_t sys_clock_gettime(uint32_t clk);
/* Realtime seconds (also returned), timeval and UTC timezone fill
 * the first 8, 16 and 8 bytes of scratch respectively. */
uint64_t sys_time(void);
uint64_t sys_timeval(void);
uint64_t sys_timezone(void);
uint64_t sys_getitimer(uint64_t which);
uint64_t sys_setitimer(uint64_t which, uint64_t given);
uint64_t sys_nanosleep(void);
uint64_t sys_uname(void);
uint64_t sys_arch_prctl_get_fs(void);

/* prctl_name_in reads at most 15 checked bytes into scratch,
 * returning one on fault. Both name calls use 16 padded bytes. */
uint64_t prctl_name_in(uint64_t p);
uint64_t sys_set_name(void);
uint64_t sys_get_name(void);
uint64_t sys_set_no_new_privs(void);
uint64_t sys_get_no_new_privs(void);
uint64_t sys_set_dumpable(uint64_t value);
uint64_t sys_get_dumpable(void);

/* files/procfs.c fills SYSINFO_LEN bytes of scratch. */
uint64_t sys_sysinfo(void);

/* Signals (proc/signal.c). sigaltstack over the scratch area. For
 * rt_sigreturn: the user address of the frame's ucontext (the stack
 * pointer at the call), which the dispatcher checks before
 * copy_in_scratch reads SIGFRAME_UC_LEN bytes there; the address of
 * the floating-point image that ucontext names (0 for none), which
 * the dispatcher checks before copy_in_fpu reads FPSTATE_LEN bytes
 * into the thread's save area (arch/x86_64/hal/fpu_image.c; precondition
 * w + FPSTATE_LEN <= USER_TOP; also returns non-zero, leaving the area
 * untouched, if MXCSR has any bit set outside MXCSR_MASK); the rewrite
 * of the thread's frame from the scratch area, returning the restored
 * rax; and the failure: the group gets SIGSEGV. */
uint64_t sys_sigaltstack(bool has_new, bool has_old);
/* pause, and rt_sigsuspend with its set in the scratch area: both
 * return ERESTARTNOHAND, so the call restarts unless a handler ran. */
uint64_t sys_pause(void);
uint64_t sys_rt_sigsuspend(uint64_t setsize);
uint64_t sys_sigreturn_sp(void);
uint64_t sys_sigreturn_fpstate(void);
uint64_t copy_in_fpu(uint64_t w);
uint64_t sys_rt_sigreturn(void);
uint64_t sys_sigreturn_fail(void);

/* The pointerless primitives (proc/sys.c): the heap and the mmap
 * area, the TLS base, the exit-time tid word (its pointer checked by
 * the dispatcher: NULL, or four bytes inside the user half), the
 * robust list (kept, never read), the ids, a yield, the no-ops. */
uint64_t sys_arch_prctl(uint64_t code, uint64_t addr);
/* Process groups and sessions (proc/proc.c). */
uint64_t sys_setpgid(int32_t pid, int32_t group);
uint64_t sys_getpgid(int32_t pid);
uint64_t sys_setsid(void);
uint64_t sys_getsid(int32_t pid);
uint64_t sys_set_tid_address(uint64_t p);
uint64_t sys_set_robust_list(uint64_t head, uint64_t len);
uint64_t sys_brk(uint64_t addr);
uint64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, uint32_t fd, uint64_t off);
uint64_t sys_munmap(uint64_t addr, uint64_t len);
uint64_t sys_mprotect(uint64_t addr, uint64_t len, uint64_t prot);
uint64_t sys_mremap(uint64_t old_addr, uint64_t old_size, uint64_t new_size, uint64_t flags, uint64_t new_addr);
uint64_t sys_tkill(int32_t tid, uint32_t sig);
/* sched_getaffinity: the mask in the scratch area; the bytes to copy
 * out (at most CPUMASK_LEN) or an error. */
uint64_t sys_sched_getaffinity(uint64_t pid, uint64_t len);

/* eventfd2 (files/eventfd_alloc.c, trusted): a new eventfd's
 * descriptor, or an error; no user memory. */
uint64_t sys_eventfd2(uint64_t initval, uint64_t flags);

/* epoll (files/epoll_alloc.c and files/calls.c, trusted, over the
 * emitted files/epoll.c). sys_epoll_ctl: the event in the scratch
 * area when has_event. sys_epoll_pwait: c is maxevents cut to
 * EPOLL_WATCH_MAX and [p, p + EPOLL_EVENT_LEN * c) the checked range
 * when buf_ok; the scan copies each event out by copy_out_scratch. */
uint64_t sys_epoll_create1(uint64_t flags);
uint64_t sys_epoll_ctl(uint32_t epfd, uint64_t op, uint32_t fd, bool has_event);
/* socket(2) and connect(2) (files/sock_glue.c; PLAN.md, n2b).
 * sys_connect: the address in the scratch area when `has`,
 * SOCKADDR_IN_LEN bytes of it, [p, p + SOCKADDR_IN_LEN) the checked
 * range; `addrlen` is the primitive's to check. */
uint64_t sys_socket(uint64_t domain, uint64_t type, uint64_t protocol);
uint64_t sys_connect(uint32_t fd, bool has, uint64_t addrlen);
uint64_t sys_epoll_pwait(uint32_t epfd, uint64_t p, uint64_t maxevents, uint64_t c, uint64_t timeout_ms,
                         bool has_mask, uint64_t mask, bool buf_ok);
uint64_t sys_tgkill(int32_t tgid, int32_t tid, uint32_t sig);
uint64_t sys_clock_nanosleep(uint32_t clock, uint64_t flags);
/* On bad_word, w holds only the alignment and must never be used
 * as an address. Otherwise it is the checked word. timeout says
 * the scratch area holds a timespec. */
uint64_t sys_futex(uint64_t w, uint64_t op, uint64_t val, bool timeout, uint64_t a3, uint64_t uaddr2,
                   uint64_t val3, bool bad_word);
uint64_t sys_madvise(uint64_t addr, uint64_t len, uint64_t advice, bool sync);
/* ioctl: the request's structure size for the dispatcher's copies
 * (0: none), then the call over the scratch area. */
uint64_t sys_ioctl_len(uint32_t req);
uint64_t sys_ioctl(uint32_t fd, uint32_t req, uint64_t arg);
uint64_t sys_sched_yield(void);
uint64_t sys_getuid(void);
uint64_t sys_geteuid(void);
uint64_t sys_getegid(void);
uint64_t sys_setids(uint64_t nr, uint32_t a, uint32_t b, uint32_t d);
uint64_t sys_res_snapshot(uint64_t nr);
uint64_t sys_resid(unsigned i);
uint64_t sys_groups_prepare(uint64_t nr, uint32_t size);
uint64_t sys_groups_finish(uint64_t nr, uint64_t n);
uint64_t sys_getgid(void);
uint64_t sys_getppid(void);

/* An unknown number: noted on the console once per number, so a
 * program that needs a call the kernel lacks says which (proc/sys.c);
 * no effect on the state the dispatcher models. */
void sys_enosys(uint64_t nr);

/* The process primitives (proc/proc.c). exit and exit_group do not
 * return. */
void sys_exit(uint64_t status) __attribute__((noreturn));
void sys_exit_group(uint64_t status) __attribute__((noreturn));
uint64_t sys_getpid(void);
uint64_t sys_gettid(void);
uint64_t sys_clone(uint64_t flags, uint64_t stack, uint64_t ptid, uint64_t ctid, uint64_t tls);
uint64_t sys_fork(void);
uint64_t sys_vfork(void);
uint64_t sys_kill(uint64_t pid, uint32_t sig);
