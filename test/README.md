Tests.

Two kinds. Boot tests run the kernel under QEMU and check output.
Differential tests run the same static Linux binary on a real Linux
kernel and on this one, and diff the observable behaviour: exit status,
output, and the syscall trace. The differential suite is the working
definition of "Linux-binary-compatible".
