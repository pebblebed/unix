# Ubuntu Base 24.04.5 LTS on persistent ext4

We retested amd64 Noble Numbat on Punix bbbe3694. The Ubuntu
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
Host wall times for boots one and two were 7.25 and 2.09 s
(9.86 and 6.12 s with poison). Including image preparation and
checks, the runs took 10.212 and 16.881 s respectively. These
runs overlapped the live test. Ash reported no tty and disabled
job control.

## Live APT

The automated --net probe reports each command's status and guest
elapsed seconds. It continues after failures. UBUNTU OK indicates
clean shutdown even when a package command failed. The default
sources use HTTP, with archive signatures required. DHCP gave netd
10.0.2.15 and DNS 10.0.2.3. The guest resolver used 127.0.0.1.

On bbbe3694 we used a fresh persistent disk without UBUNTU_HOSTS
or UBUNTU_APT_CONFIG. All three getent calls returned 0 in 0 guest
seconds each. The hosts queries returned IPv6 addresses for both
mirrors and ahosts returned IPv4 addresses for archive.ubuntu.com.
This confirms the PEB-1275 DNS fix with glibc 2.39 and netd.

Stock update exited 100 in 3 guest seconds. Each of getgroups
65536, setgroups 65534, setegid 65534, seteuid 42, seteuid 0,
setegid 0 and setgroups 0 failed with Function not implemented
(errno 38). APT reported the following and http exited 112.

    E: Method gave invalid 400 URI Failure message: Failed to
    setgroups - setgroups (38: Function not implemented)
    E: Method http has died unexpectedly!
    E: Sub-process http returned an error code (112)

With APT::Sandbox::User=root both runs fetched and authenticated
InRelease and downloaded indexes for noble, noble-updates,
noble-backports and noble-security over HTTP. Both updates exited
0. The first took 183 guest seconds (36.4 MB in 114 s), the second
207 s (36.4 MB in 126 s).

The first install downloaded 7684 kB in 25 s. After python3-minimal
configured, tzdata tried Dialog (no dialog program), Readline
(no Term/ReadLine.pm), then Teletype. It waited at Geographic area
on the unattended console until the 600 s timeout. The launcher
took 603.064 host seconds and skipped e2fsck. We discarded that
disk for testing and started fresh with DEBIAN_FRONTEND set to
noninteractive for the install in probe.sh.

Both runs reached the Perl hook in dpkg-preconfigure. Its first
line here is #!/usr/bin/perl. It warned that apt-utils was absent
and deferred preconfiguration as intended. The hook uses || true,
so APT does not expose its exit status.

The noninteractive root install with --no-install-recommends
exited 0 in 199 guest seconds (7684 kB in 20 s, 17 new packages,
29.1 MB projected, 29 packages left unupgraded). The post-install
script for python3-minimal calls py3compile (#! /usr/bin/python3).
It completed without script errors. Together with the Perl hook
this confirms the PEB-1274 interpreter fix.

* dpkg-query reported install ok installed for jq, python3-minimal
  and python3 (0 s). jq --version printed jq-1.7, jq -n '1+2'
  printed 3 and piping {"a":1} to jq .a printed 1 (0 s each).
  Python imported ssl, urllib.request, pty and os and printed
  PY OK (1 s). All probes exited 0.
* The launcher took 413.978 host seconds including 413.21 s in
  the VM monitor. The disk used 128028 of 262144 blocks.
* Rebooting the same UBUNTU_DISK with --shell and no network
  reproduced the installed states, jq version, JSON result and
  Python imports in 2 guest seconds. Bash reported an inappropriate
  terminal process group ioctl and disabled job control. Wall time
  was 3.803 s including 3.66 s in the monitor. Usage rose to
  128029 blocks. Host e2fsck -fn passed all five checks after
  each clean shutdown.

### Earlier diagnostics on 00c1a056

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

The next blocker was script interpreter selection. Diagnostics
showed Perl and Python source being parsed as shell commands.

* dpkg-preconfigure could not find use, BEGIN or qq{ and hit an
  unexpected parenthesis on line 11. Ubuntu's 70debconf hook has
  an explicit || true so installation continued.
* python3.12-minimal 3.12.3-1ubuntu0.19 configured. During setup of
  python3-minimal 3.12.3-0ubuntu2.1, py3compile reported import
  and from missing on lines 25 through 32 and a syntax error on
  line 33. The post-install script returned 2 and dpkg returned 1.
* Despite incomplete configuration, python3 imported ssl,
  urllib.request, pty and os and printed PY OK in 2 s. APT selected
  python3 3.12.3-0ubuntu2.1 and jq 1.7.1-3ubuntu0.24.04.3.
  jq was still missing (127). I skipped GCC because the package
  transaction failed.

## Missing calls and remaining work

On bbbe3694 both live boots logged x86-64 ENOSYS for 334, 115,
116, 119, 117 and 436 in order. The completed install also logged
196. The offline shell reboot logged 334, 122 and 123. Smoke
logged 334, 122, 123, 289 and 437 on the first boot.
Both smoke variants gave the same set. Boot two omitted openat2.

    nr   name         observation
    40   sendfile     earlier network shell copied hosts
    115  getgroups    stock APT failed reading groups
    116  setgroups    fatal to stock HTTP method
    117  setresuid    APT seteuid failed
    119  setresgid    APT setegid failed
    122  setfsuid     dpkg -l and interactive bash continued
    123  setfsgid     dpkg -l and interactive bash continued
    196  flistxattr   readline-common setup continued
    289  signalfd4    dpkg -l continued
    334  rseq         glibc startup continued throughout
    436  close_range  seen during python3-minimal setup
    437  openat2      dpkg-deb still built the package

PR #89 (PEB-1270) implements 115, 116, 117 and 119 on its branch.
This survey did not test that branch or establish sandbox success
after the change. Its ABI list does not cover 122 or 123.
PEB-1272 tracks sync and syncfs. Neither appeared in these logs.
No seccomp ENOSYS appeared. HTTPS was not exercised in the guest.
Programs beyond the probes may have additional requirements.
