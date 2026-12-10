/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The eleventh differential test (test/diff/run.sh, syscall/ABI.md):
 * hostile contexts handed to rt_sigreturn, and a call made with the
 * nested-task flag set. Hosted C against musl
 * 1.2.5, run as init on the reference kernel and on this one; it
 * needs no typed input. A handler's ucontext is the user's to write,
 * and what the kernel restores from it must be ring 3's whatever it
 * holds (arch/x86_64/hal/sigreturn.lean). Each case runs in a child:
 * a handler for SIGUSR1 rewrites its context, or the child calls
 * rt_sigreturn itself on a frame of its own making, and the parent
 * prints how the child ended. A context that sends the child to
 * `land` prints there the flags it arrived with (read by pushfq
 * before anything else runs) and exits 0; one that returns to where
 * the signal found the child exits 42; `land_bare` uses no stack and
 * exits 7.
 *
 *   flags     every flag the context can name, set or clear: of
 *             them the kernel takes the arithmetic flags, DF, RF and
 *             AC, and nothing else (IOPL, IF clear, NT, VM, VIF, VIP
 *             are not the context's to give; ID is the handler's;
 *             TF is left out of the test, being a trap).
 *   rip       an address in the kernel half, one that is not
 *             canonical, one with nothing mapped.
 *   cs, ss    no selector (0); the context's own with the privilege
 *             bits cleared; ss 0 with and without the strict flag.
 *   rsp       not canonical, for code that uses no stack.
 *   mask      every signal blocked: SIGKILL and SIGSTOP are not.
 *   fp        no image; an image nothing is mapped at, in the kernel
 *             half; an image whose MXCSR has reserved bits (compared
 *             on "t: " when the CPU faults on reserved MXCSR bits, as
 *             on hardware / KVM; printed as "note: " when the CPU
 *             ignores them, as under QEMU TCG where Linux 6.12's
 *             XRSTOR/FXRSTOR fixup never fires, while test/boot/run.sh
 *             still holds Punix to SIGSEGV).
 *   frame     rt_sigreturn on a stack pointer nothing is mapped at,
 *             in the kernel half, and on a frame of zeros.
 *   nt        the nested-task flag set by popfq before a system call
 *             that ends in a handler: an interrupt return made with
 *             NT set faults in ring 0 unless the entry cleared it;
 *             and NT after rt_sigreturn, the handler's (Linux keeps
 *             it from the calling frame, not the context).
 *
 * One "t: " line per fact both kernels agree on. It ends by sleeping,
 * so neither kernel has an init exit to react to. */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

#define BAD  0x7000dead0000ul                       /* nothing is mapped here */
#define KERN 0xffff800000001000ul                   /* the kernel half */
#define NONCANON 0x0000800000000000ul
#define FLAG_TF 0x100ul
#define FLAG_ID 0x200000ul
#define UC_STRICT_RESTORE_SS 4ul

enum {
    C_FLAGS_ALL, C_FLAGS_NONE, C_FLAGS_ID, C_ID_KEPT,
    C_RIP_KERN, C_RIP_NONCANON, C_RIP_UNMAPPED,
    C_CS_NULL, C_CS_RPL0, C_SS_NULL_STRICT, C_SS_NULL_LAX, C_SS_RPL0,
    C_RSP_NONCANON, C_MASK_ALL,
    C_FP_NULL, C_FP_BAD, C_FP_KERN, C_FP_MXCSR,
    C_FRAME_BAD, C_FRAME_KERN, C_FRAME_ZERO, C_NT,
    NCASES
};
static const char *const names[NCASES] = {
    "flags_all", "flags_none", "flags_id", "id_kept",
    "rip_kern", "rip_noncanon", "rip_unmapped",
    "cs_null", "cs_rpl0", "ss_null_strict", "ss_null_lax", "ss_rpl0",
    "rsp_noncanon", "mask_all",
    "fp_null", "fp_bad", "fp_kern", "fp_mxcsr",
    "frame_bad", "frame_kern", "frame_zero", "nt",
};

static int which;

void land(void);
void land_bare(void);
void sigreturn_at(unsigned long sp) __attribute__((noreturn));
__asm__(
    ".text\n"
    ".globl land\n"
    "land:\n"
    "    pushfq\n"
    "    pop %rdi\n"                    /* the flags the context gave */
    "    push $0x202\n"
    "    popfq\n"                       /* DF and AC off before C runs */
    "    and $-16, %rsp\n"
    "    call landed\n"
    ".globl land_bare\n"
    "land_bare:\n"
    "    mov $60, %eax\n"               /* exit(7), no stack */
    "    mov $7, %edi\n"
    "    syscall\n"
    ".globl sigreturn_at\n"
    "sigreturn_at:\n"
    "    mov %rdi, %rsp\n"
    "    mov $15, %eax\n"               /* rt_sigreturn */
    "    syscall\n"
    "    ud2\n");

void landed(unsigned long fl)
{
    if (which == C_ID_KEPT)
        printf("t: %s id %d\n", names[which], (fl & FLAG_ID) != 0);
    else
        printf("t: %s flags %#lx\n", names[which], fl);
    fflush(stdout);
    _exit(0);
}

static void set_sel(ucontext_t *uc, int shift, unsigned long v)
{
    unsigned long w = (unsigned long)uc->uc_mcontext.gregs[REG_CSGSFS];
    w = (w & ~(0xfffful << shift)) | (v << shift);
    uc->uc_mcontext.gregs[REG_CSGSFS] = (long)w;
}

static unsigned long get_sel(ucontext_t *uc, int shift)
{
    return ((unsigned long)uc->uc_mcontext.gregs[REG_CSGSFS] >> shift) & 0xffff;
}

#define CS_SHIFT 0
#define SS_SHIFT 48

static void handler(int sig, siginfo_t *si, void *ctx)
{
    ucontext_t *uc = ctx;
    greg_t *g = uc->uc_mcontext.gregs;
    (void)sig; (void)si;
    switch (which) {
    case C_FLAGS_ALL:  g[REG_EFL] = (greg_t)~FLAG_TF; g[REG_RIP] = (greg_t)land; break;
    case C_FLAGS_NONE: g[REG_EFL] = 0; g[REG_RIP] = (greg_t)land; break;
    case C_FLAGS_ID:   g[REG_EFL] = 0x202 | FLAG_ID; g[REG_RIP] = (greg_t)land; break;
    case C_ID_KEPT:    g[REG_EFL] &= ~FLAG_ID; g[REG_RIP] = (greg_t)land; break;
    case C_RIP_KERN:     g[REG_RIP] = (greg_t)KERN; break;
    case C_RIP_NONCANON: g[REG_RIP] = (greg_t)NONCANON; break;
    case C_RIP_UNMAPPED: g[REG_RIP] = (greg_t)BAD; break;
    case C_CS_NULL: set_sel(uc, CS_SHIFT, 0); break;
    case C_CS_RPL0: set_sel(uc, CS_SHIFT, get_sel(uc, CS_SHIFT) & ~3ul); break;
    case C_SS_NULL_STRICT: uc->uc_flags |= UC_STRICT_RESTORE_SS; set_sel(uc, SS_SHIFT, 0); break;
    case C_SS_NULL_LAX: uc->uc_flags &= ~UC_STRICT_RESTORE_SS; set_sel(uc, SS_SHIFT, 0); break;
    case C_SS_RPL0: set_sel(uc, SS_SHIFT, get_sel(uc, SS_SHIFT) & ~3ul); break;
    case C_RSP_NONCANON: g[REG_RSP] = (greg_t)0x8000000000000000ul; g[REG_RIP] = (greg_t)land_bare; break;
    case C_MASK_ALL: memset(&uc->uc_sigmask, 0xff, 8); break;
    case C_FP_NULL: uc->uc_mcontext.fpregs = 0; break;
    case C_FP_BAD:  uc->uc_mcontext.fpregs = (void *)BAD; break;
    case C_FP_KERN: uc->uc_mcontext.fpregs = (void *)KERN; break;
    case C_FP_MXCSR: uc->uc_mcontext.fpregs->mxcsr = 0xffffffffu; break;
    }
}

static void child(int c)
{
    static unsigned long zeros[512];
    struct sigaction sa;
    which = c;
    if (c == C_FRAME_BAD)
        sigreturn_at(BAD);
    if (c == C_FRAME_KERN)
        sigreturn_at(KERN);
    if (c == C_FRAME_ZERO)
        sigreturn_at((unsigned long)&zeros[64]);
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = handler;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGUSR1, &sa, 0);
    if (c == C_ID_KEPT)                             /* the handler and the context both have ID */
        __asm__ volatile ("pushfq\n\torq $0x200000, (%rsp)\n\tpopfq");
    if (c == C_NT)                                  /* a system call made with NT set, and a handler's
                                                       entry and return on top of it */
        __asm__ volatile ("pushfq\n\torq $0x4000, (%rsp)\n\tpopfq");
    syscall(SYS_kill, getpid(), SIGUSR1);
    if (c == C_NT) {
        unsigned long fl;
        __asm__ volatile ("pushfq\n\tmov (%%rsp), %0\n\tandq $~0x4000, (%%rsp)\n\tpopfq" : "=r"(fl));
        printf("t: %s nt %d\n", names[c], (fl & 0x4000ul) != 0);
        fflush(stdout);
    }
    if (c == C_MASK_ALL) {
        unsigned long m = 0;
        syscall(SYS_rt_sigprocmask, SIG_BLOCK, 0, &m, 8);
        printf("t: %s mask %#lx\n", names[c], m);
        fflush(stdout);
    }
    _exit(42);
}

/* Probe whether the CPU raises #GP (SIGSEGV) on a reserved MXCSR bit
 * (LDMXCSR 0xffffffff). Real x86_64 hardware (and KVM) faults; QEMU
 * TCG does not check reserved MXCSR bits in LDMXCSR/FXRSTOR/XRSTOR
 * (target/i386/tcg/fpu_helper.c, cpu_set_mxcsr), so Linux 6.12's
 * 64-bit rt_sigreturn — which relies on XRSTOR/FXRSTOR64 faulting
 * with EX_TYPE_FAULT_MCE_SAFE in restore_fpregs_from_user rather than
 * checking mxcsr_feature_mask — lets C_FP_MXCSR return and exit 42
 * under TCG, while Punix checks MXCSR_MASK in copy_in_fpu and kills
 * it with SIGSEGV everywhere. */
static int probe_mxcsr_fault(void)
{
    pid_t p = fork();
    if (p == 0) {
        unsigned bad = 0xffffffffu;
        __asm__ volatile ("ldmxcsr %0" : : "m"(bad));
        _exit(0);
    }
    int st = 0;
    waitpid(p, &st, 0);
    return WIFSIGNALED(st) && WTERMSIG(st) == SIGSEGV;
}

int main(void)
{
    int mxcsr_enforced = probe_mxcsr_fault();
    for (int c = 0; c < NCASES; c++) {
        pid_t p = fork();
        if (p == 0)
            child(c);
        int st = 0;
        waitpid(p, &st, 0);
        if (c == C_FP_MXCSR && !mxcsr_enforced) {
            if (WIFEXITED(st))
                printf("note: %s exit %d (cpu does not fault on reserved mxcsr)\n",
                       names[c], WEXITSTATUS(st));
            else
                printf("note: %s signal %d (cpu does not fault on reserved mxcsr)\n",
                       names[c], WTERMSIG(st));
        } else if (WIFEXITED(st)) {
            printf("t: %s exit %d\n", names[c], WEXITSTATUS(st));
        } else {
            printf("t: %s signal %d\n", names[c], WTERMSIG(st));
        }
        fflush(stdout);
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;) {
        struct timespec ts = { 3600, 0 };
        nanosleep(&ts, 0);
    }
}
