# Copyright 2026 Pebblebed Management Company, LLC.
# QEMU's accelerator, for the scripts that boot this kernel (sourced:
# `. "$(dirname "$0")/<path>/tools/accel.sh"`, before any cd). Sets
# $qemu_accel, the arguments QEMU takes, and says on stderr which it
# is. PUNIX_ACCEL names it: tcg (the default, and the gate's) or kvm
# (the host's own CPU: Linux, with access to /dev/kvm). There is no
# automatic choice and no fallback, so the same command checks the
# same thing on every host and a kvm run cannot be a tcg one unseen.
case ${PUNIX_ACCEL:-tcg} in
tcg) ;;
kvm)
    if [ ! -r /dev/kvm ] || [ ! -w /dev/kvm ]; then
        echo "PUNIX_ACCEL=kvm: no read and write access to /dev/kvm" >&2
        exit 2
    fi ;;
*)
    echo "PUNIX_ACCEL is tcg or kvm, not $PUNIX_ACCEL" >&2
    exit 2 ;;
esac
qemu_accel="-accel ${PUNIX_ACCEL:-tcg}"
echo "qemu accelerator: ${PUNIX_ACCEL:-tcg}" >&2
