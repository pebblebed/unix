# Copyright 2026 Pebblebed Management Company, LLC.
set -exo pipefail
echo "Debian boot $1, bash $BASH_VERSION"
uname -a
cat /etc/debian_version
if [ "$1" = 1 ]; then
    /lib64/ld-linux-x86-64.so.2 --list /bin/echo | grep libc.so.6
    cd /tmp
    printf 'beta\nalpha\n' | sort | cat > /tmp/words
    [[ $(cat /tmp/words) == $'alpha\nbeta' ]]
    rc=0
    (exit 17) | cat || rc=$?
    [[ $rc = 17 ]]
    tar cf /tmp/words.tar -C /tmp words
    mv /tmp/words /tmp/orig
    tar xf /tmp/words.tar -C /tmp
    cmp /tmp/orig /tmp/words
    gzip -c /tmp/words | gzip -dc | cmp /tmp/orig -
    xz -c /tmp/words | xz -dc | cmp /tmp/orig -

    mkdir /tmp/pkg /tmp/pkg/DEBIAN /tmp/pkg/usr /tmp/pkg/usr/share /repo
    echo payload > /tmp/pkg/usr/share/punix-probe
    cat > /tmp/pkg/DEBIAN/control <<'CONTROL'
Package: punix-probe
Version: 1
Architecture: all
Maintainer: Test <test@example.org>
Description: Punix persistence probe
CONTROL
    # glibc passes zero-extended AT_FDCWD for relative opens.
    mkdir /tmp/bin
    cat > /tmp/bin/tar <<'TAR'
#!/bin/sh
# Give GNU tar a real dirfd for relative archive members.
exec /bin/tar -C "$(pwd -P)" "$@"
TAR
    chmod +x /tmp/bin/tar
    saved_path=$PATH
    export PATH=/tmp/bin:$PATH
    dpkg-deb --root-owner-group -Zxz -b /tmp/pkg /repo/probe.deb
    dpkg-deb --root-owner-group -Znone -b /tmp/pkg /tmp/plain.deb
    dpkg-deb -f /tmp/plain.deb Package | grep -x punix-probe
    dpkg -i /repo/probe.deb
    export PATH=$saved_path
    size=$(stat -c %s /repo/probe.deb)
    {
        cat /tmp/pkg/DEBIAN/control
        echo 'Filename: ./probe.deb'
        echo "Size: $size"
        sha256sum /repo/probe.deb | awk '{print "SHA256: " $1}'
        echo
    } > /repo/Packages
    xz -c /repo/Packages > /repo/Packages.xz
    apt-get -q -o Dir::Etc::sourceparts=- -o APT::Sandbox::User=root update
    apt-cache -o Dir::Etc::sourceparts=- policy punix-probe | grep 'file:/repo'
    echo first > /boot-one
fi
dpkg -s punix-probe | grep -x 'Status: install ok installed'
[[ $(cat /usr/share/punix-probe) = payload ]]
[[ $(cat /boot-one) = first ]]
if [ "$1" = 2 ]; then
    echo second > /boot-two
fi
