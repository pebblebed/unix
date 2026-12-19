# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
cd "$UBUNTU_CACHE"
base=https://cdimage.ubuntu.com/ubuntu-base/releases/24.04/release
file=ubuntu-base-24.04.5-base-amd64.tar.gz
# Pinned from the release SHA256SUMS.
hash=e77b6f10c2590cef872b33ee9f635a0e3fd1f57fb074c0e52b5c7f56147a0c86
if [ ! -f rootfs.tar.gz ]; then
    curl -fsSL --retry 3 "$base/$file" -o rootfs.part
    echo "$hash  rootfs.part" | sha256sum -c -
    mv rootfs.part rootfs.tar.gz
fi
echo "$hash  rootfs.tar.gz" | sha256sum -c -
if [ ! -d "$UBUNTU_ROOTFS" ]; then
    tree=$(mktemp -d "$PWD/root.XXXXXX")
    trap 'rm -rf "$tree"' EXIT
    tar --no-same-owner -xpf rootfs.tar.gz -C "$tree"
    chmod 755 "$tree"
    mv "$tree" "$UBUNTU_ROOTFS"
fi
