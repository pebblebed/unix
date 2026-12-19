# Copyright 2026 Pebblebed Management Company, LLC.
set -exo pipefail
echo "Ubuntu boot $1, bash $BASH_VERSION"
uname -a
source /etc/os-release
echo "$PRETTY_NAME"
[[ $ID = ubuntu && $VERSION_ID = 24.04 && $VERSION_CODENAME = noble ]]
[[ $(getconf GNU_LIBC_VERSION) = "glibc 2.39" ]]
head -c 32 /dev/urandom > /tmp/random
[[ $(stat -c %s /tmp/random) = 32 ]]
dpkg -l libc6
dpkg -s libc6
if [ "$1" = 1 ]; then
    /lib64/ld-linux-x86-64.so.2 --list /bin/echo | grep libc.so.6
    cd /tmp
    exec 9<> /dev/ptmx
    [[ -c /dev/pts/0 ]]
    exec 9>&-
    [[ ! -e /dev/pts/0 ]]
    printf 'beta\nalpha\n' | sort | cat > words
    [[ $(cat words) == $'alpha\nbeta' ]]
    rc=0
    (exit 17) | cat || rc=$?
    [[ $rc = 17 ]]
    tar cf words.tar words
    mv words orig
    ln -s orig link
    cmp orig link
    tar xf words.tar
    cmp orig words
    gzip -c words | gzip -dc | cmp orig -

    mkdir pkg pkg/DEBIAN pkg/usr pkg/usr/share /repo
    echo payload > pkg/usr/share/punix-probe
    cat > pkg/DEBIAN/control <<'CONTROL'
Package: punix-probe
Version: 1
Architecture: all
Maintainer: Test <test@example.org>
Description: Punix persistence probe
CONTROL
    dpkg-deb --root-owner-group -Zxz -b pkg /repo/probe.deb
    dpkg-deb --root-owner-group -Znone -b pkg plain.deb
    dpkg-deb -f plain.deb Package | grep -x punix-probe
    dpkg -i /repo/probe.deb
    size=$(stat -c %s /repo/probe.deb)
    {
        cat pkg/DEBIAN/control
        echo 'Filename: ./probe.deb'
        echo "Size: $size"
        sha256sum /repo/probe.deb | awk '{print "SHA256: " $1}'
        echo
    } > /repo/Packages
    echo "deb [trusted=yes] file:/repo ./" > /tmp/local.list
    sources=(-o Dir::Etc::sourceparts=- -o Dir::Etc::sourcelist=/tmp/local.list)
    apt-get -q "${sources[@]}" -o APT::Sandbox::User=root update
    apt-cache "${sources[@]}" policy punix-probe | grep 'file:/repo'
    echo first > /var/tmp/persist-check
fi
dpkg -s punix-probe | grep -x 'Status: install ok installed'
[[ $(cat /usr/share/punix-probe) = payload ]]
echo first | cmp - /var/tmp/persist-check
if [ "$1" = 2 ]; then
    echo second > /var/tmp/persist-check
    echo second | cmp - /var/tmp/persist-check
fi
