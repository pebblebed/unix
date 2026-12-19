# Ubuntu Base 24.04.5 LTS on persistent ext4

PEB-1273 tested amd64 Noble Numbat on Punix 00c1a056. The Ubuntu
programs run unmodified. Alpine ash remains PID 1. This exercises
a base filesystem, not systemd or a complete distribution boot.

## Running the tests

Use the Linux host tools, Alpine 3.21 initramfs and optional netd
prerequisites in [Debian bring-up](debian-bringup.md). Set
`ALPINE_ROOTFS` to the initramfs path if needed. From the repo root
with a built kernel, run any of the following under TCG.

    test/ubuntu/run.sh build/kernel.bin
    PUNIX_POISON=1 test/ubuntu/run.sh build/kernel.bin
    test/ubuntu/run.sh build/kernel.bin --shell
    test/ubuntu/run.sh build/kernel.bin --shell --net
    test/ubuntu/run.sh build/kernel.bin --net

The first run needs Internet access. The launcher shares Debian's
static musl fuse2fs cache under build/debian/cache. Override it
with DEBIAN_CACHE or set FUSE2FS_BIN to a static executable.
UBUNTU_CACHE defaults to build/ubuntu/cache. The archive digest
in prepare.sh comes from the official Ubuntu Base 24.04 release
SHA256SUMS. A warm offline run needs no network. Rootless tar and
mke2fs -d populate the image. debugfs restores archive ownership.
A custom UBUNTU_ROOTFS tree keeps its host ownership instead.

UBUNTU_MEM and UBUNTU_DISK_SIZE each default to 1G. Smoke always
starts fresh. Shell and probe runs accept a persistent UBUNTU_DISK
path and modify it in place. Use one VM per disk. Network mode
writes /etc/resolv.conf and optionally appends the contents of
UBUNTU_HOSTS to /etc/hosts. Type exit to shut down cleanly.
Ctrl-A x can lose writes. Logs stay in build/ubuntu/tcg.* along
with the scratch disk on failure.

Ash mounts /dev/vda with fuse2fs, pivots to Ubuntu, mounts proc
and devpts and runs bash. On return it unmounts both, pivots back,
unmounts ext4 and waits for fuse2fs. The host waits for UBUNTU OK
and successful PID 1 exit. The journal warning on each boot means
fuse2fs does not use the journal. These are clean shutdown tests.

## Offline results

QEMU 10.2.1 used two TCG CPUs and 1 GiB RAM. Punix reported
1019 MB usable offline and 993 MB with netd. The sparse 1 GiB
image used 35260 of 262144 four-KiB blocks after each smoke boot.
Ubuntu shipped bash 5.2.21-2ubuntu4, libc6 2.39-0ubuntu8.8,
dpkg 1.22.6ubuntu6.6, apt 2.8.3 and gpgv 2.4.4-2ubuntu17.6.

Both boots checked Noble, glibc, urandom and dpkg's libc6 records.
Boot one also checked loader resolution, PTY creation and removal,
pipelines, rename, symlinks, tar and gzip. It built a deb, installed
it via dpkg and indexed a trusted local file repository as root.
APT ignored absent release files, compressed indexes and translations
before reading plain Packages. apt-cache found the local origin.
This uses the local APT test option in place of a direct mmap test.

Boot two checked installed status and payload, compared the marker
byte for byte and changed first to second. debugfs checked the
marker after each boot and the final payload. Both ordinary and
poison runs passed all five e2fsck -fn passes after each shutdown.
The Debian regression also passed both boots.
Host wall times were 7.87 and 4.00 s (poison 11.43 and 4.58 s).
Both shell modes accepted commands, exited and passed e2fsck.
Bash reported an inappropriate terminal process group ioctl and
disabled job control on the serial console.

## Live APT

The automated --net probe reports each command's status and guest
elapsed seconds. It continues after failures. UBUNTU OK indicates
clean shutdown even when a package command failed. The default
sources use HTTP, with archive signatures required. DHCP gave netd
10.0.2.15 and DNS 10.0.2.3. The guest resolver used 127.0.0.1.

* Stock update took 4 s and exited 100. APT failed to read groups,
  set group 65534, switch to gid 65534 and uid 42 or restore root
  and the group list. The HTTP method reported an invalid 400 URI
  failure for setgroups and died with code 112.
* With APT::Sandbox::User=root, update returned 0 in 11 s despite
  temporary DNS failures for archive.ubuntu.com and
  security.ubuntu.com. All four InRelease downloads failed (noble,
  updates, backports and security). APT warned it ignored missing
  indexes or used old ones. No usable package lists resulted.
* The root install of jq and python3 with --no-install-recommends
  exited 100 in 2 s. Neither package could be located. Both command
  probes returned 127. The guest finished in 18.95 s and left
  35183 blocks used. Host e2fsck passed.

### Separating DNS from archive access

To supply fresh addresses from a Linux host, run

    for h in archive.ubuntu.com security.ubuntu.com; do
        getent ahostsv4 "$h" | awk -v h="$h" 'NR==1 {print $1,h}'
    done > build/mirror-hosts
    UBUNTU_HOSTS=build/mirror-hosts \
        test/ubuntu/run.sh build/kernel.bin --net

UBUNTU_APT_CONFIG optionally names an apt.conf file to include in
the bootstrap and use via APT_CONFIG in the automated probe.

For the diagnostic run I used a custom copy of the extracted tree,
added host lookups to /etc/hosts, disabled APT retries and set a
12 s HTTP timeout. This tree retained host ownership. I skipped
the credential test and ran the root commands. getent returned
the pinned IPv4 address. Standalone gpgv verified a host-fetched
Noble InRelease against Ubuntu's archive keyring in under a second
(2018 signing key). The guest fetched all four InRelease files and
started downloading signed archive indexes over HTTP.

Root update succeeded in 212 s including 36.4 MB fetched in 121 s.
The install downloaded 7684 kB in 16 s and projected 29.1 MB of
additional space. It exited 100 after 168 s. The guest finished in
385.14 host seconds with 125853 blocks used and a clean e2fsck.

The next blocker is script interpreter selection. Shell diagnostics
show Perl and Python source being parsed as shell commands.

* dpkg-preconfigure could not find use, BEGIN or qq{ and hit an
  unexpected parenthesis on line 11. Ubuntu's 70debconf hook has
  an explicit || true so installation continued.
* python3.12-minimal 3.12.3-1ubuntu0.19 configured. During setup of
  python3-minimal 3.12.3-0ubuntu2.1, py3compile reported import
  and from missing on lines 25 through 32 and a syntax error on
  line 33. The post-install script returned 2 and dpkg returned 1.
  Check exec handling of shebangs before retrying a full install.
* Despite incomplete configuration, python3 imported ssl,
  urllib.request, pty and os and printed PY OK in 2 s. APT selected
  python3 3.12.3-0ubuntu2.1 and jq 1.7.1-3ubuntu0.24.04.3.
  jq was still missing (127). I skipped GCC because the package
  transaction failed.

## Missing calls and remaining work

The table covers the x86-64 ENOSYS messages in the serial logs.
Both smoke variants gave the same set. Boot two omitted openat2.

    nr   name         observation
    40   sendfile     hosts copy in network shell succeeded
    115  getgroups    stock APT failed reading groups
    116  setgroups    fatal to stock HTTP method
    117  setresuid    APT seteuid failed
    119  setresgid    APT setegid failed
    122  setfsuid     dpkg -l and interactive bash continued
    123  setfsgid     dpkg -l and interactive bash continued
    289  signalfd4    dpkg -l continued
    334  rseq         glibc startup continued throughout
    437  openat2      dpkg-deb still built the package

PR #89 (PEB-1270) implements 115, 116, 117 and 119 on its branch.
This survey did not test that branch or establish sandbox success
after the change. Its ABI list does not cover 122 or 123. DNS
still needs investigation independent of the credential failures.
PEB-1272 tracks sync and syncfs. Neither appeared in these logs.
No seccomp ENOSYS appeared. HTTPS was not exercised in the guest.
Programs beyond the probes may have additional requirements.
