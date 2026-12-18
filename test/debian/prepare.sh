#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
tools=$(cd "$(dirname "$0")/../../tools" && pwd)
disk=$(realpath -m "$1")
cd "$DEBIAN_CACHE"

fetch() {
    if [ ! -f "$1" ]; then
        curl -fLSs --retry 3 "$2" -o "$1.part"
        echo "$3  $1.part" | sha256sum -c -
        mv "$1.part" "$1"
    else
        echo "$3  $1" | sha256sum -c -
    fi
}

if [ ! -f "$FUSE2FS_BIN" ]; then
    fetch fuse-3.16.2 \
        https://codeload.github.com/libfuse/libfuse/tar.gz/refs/tags/fuse-3.16.2 \
        1bc306be1a1f4f6c8965fbdd79c9ccca021fdc4b277d501483a711cbd7dbcd6c
    fetch e2fsprogs-1.47.3.tar.xz \
        https://mirrors.edge.kernel.org/pub/linux/kernel/people/tytso/e2fsprogs/v1.47.3/e2fsprogs-1.47.3.tar.xz \
        857e6ef800feaa2bb4578fbc810214be5d3c88b072ea53c5384733a965737329
    M=${MUSL_PREFIX:-$HOME/src/musl-src/prefix}
    [ -f "$M/lib/libc.a" ] || "$tools/musl-build.sh" "$PWD/musl" "$M"
    B=$(mktemp -d "$PWD/build.XXXXXX")
    trap 'rm -rf "$B"' EXIT
    (
        tar xf fuse-3.16.2 -C "$B"
        tar xf e2fsprogs-1.47.3.tar.xz -C "$B"
        cd "$B"
        mkdir kh
        ln -s /usr/include/linux /usr/include/asm-generic /usr/include/x86_64-linux-gnu/asm kh/
        cat > cc <<'CC'
#!/bin/sh
exec clang --target=x86_64-linux-musl --sysroot="$M" -isystem "$B/kh" \
    -static -fuse-ld=lld -Wno-unused-command-line-argument \
    -L"$B/local/lib" -L"$M/lib" "$@"
CC
        chmod +x cc
        export B M CC="$B/cc" PKG_CONFIG_LIBDIR="$B/local/lib/pkgconfig"
        meson setup f libfuse-fuse-3.16.2 --prefix="$B/local" \
            --libdir=lib -Ddefault_library=static -Dutils=false \
            -Dexamples=false -Dtests=false -Duseroot=false \
            -Ddisable-libc-symbol-version=true -Dinitscriptdir= \
            -Dudevrulesdir="$B/local/rules"
        ninja -C f install
        cd e2fsprogs-1.47.3
        sed -i 's/stderr = fp;/dup2(fileno(fp), 2);/;s/stdout = fp;/dup2(fileno(fp), 1);/' misc/fuse2fs.c
        ./configure --disable-nls --disable-elf-shlibs --disable-uuidd \
            --enable-fuse2fs --disable-fsck --disable-e2initrd-helper
        make -j4 libs
        make -C misc fuse2fs
        mv misc/fuse2fs "$FUSE2FS_BIN"
    )
fi

if [ ! -e "$disk" ] && [ ! -d "$DEBIAN_ROOTFS" ]; then
    fetch rootfs.tar.gz \
        https://raw.githubusercontent.com/debuerreotype/docker-debian-artifacts/865e49bb5782df1fa4b4c4d8d474e3583b67bfda/bookworm/slim/oci/blobs/rootfs.tar.gz \
        b1dd3d113aab1041fd80cc61d9db7ffbc058f756bf46fc149a0d9aa8b85935f4
    fetch xz-utils_5.4.1-1+deb12u1_amd64.deb \
        https://deb.debian.org/debian/pool/main/x/xz-utils/xz-utils_5.4.1-1+deb12u1_amd64.deb \
        cc6dc501e0c06be3f89e9a7f8dfd7a97f92aadfd9daa60fad19b90d6a5558b80
    tree=$(mktemp -d "$PWD/root.XXXXXX")
    tar --no-same-owner -xpf rootfs.tar.gz -C "$tree"
    dpkg-deb -x xz-utils_5.4.1-1+deb12u1_amd64.deb "$tree"
    chmod 755 "$tree"
    echo 'deb [trusted=yes] file:/repo ./' > "$tree/etc/apt/sources.list"
    mv "$tree" "$DEBIAN_ROOTFS"
fi
