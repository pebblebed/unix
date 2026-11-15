Tests.

Two kinds. Boot tests run the kernel under QEMU and check output.
Differential tests run the same static Linux binary on a real Linux
kernel and on this one, and diff the observable behaviour: exit status,
output, and the syscall trace. The differential suite is the working
definition of "Linux-binary-compatible".

A judge waiting for its feature is a differential program kept out
of test/diff/run.sh's list, with a script of its own that runs it by
that harness: test/link/run.sh (user/t_link.c, symbolic links, over
test/link/mkimage.py's image, the gate's with t_link added; INITRD=
names it to the harness). It fails until the feature lands; then the
program joins the list and its script goes (PLAN.md, f4a).
