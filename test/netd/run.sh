#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The netd judge (PLAN.md, n1k; doc/netd.md). Not in the gate: the
# gate has no Go toolchain, and nothing in test/boot or test/diff
# names this. It builds netd (user/go/netd/build.sh) and Nebula as
# shipped (cmd/nebula and cmd/nebula-cert at v1.12.0, from the Go
# module proxy), makes a throwaway certificate authority and two node
# certificates with nebula-cert into the build directory (never kept,
# made again every run), starts the host's node (a TUN device, the
# lighthouse, UDP on the host's loopback), boots the kernel with
# netd as init in an image of its own, and checks (n1k's eight, then
# n1m's four):
#   the guest's clock (certificates are checked against it);
#   the outer stack: an ICMP echo to the gateway answered;
#   the handshake completes (both ends log it);
#   the host pings the guest's overlay address;
#   the host fetches the guest's line over overlay TCP;
#   the guest fetches the host's line over overlay TCP;
#   a hundred echoes host to guest over the overlay, none lost;
#   the lighthouse has the guest's outer address, which netd's
#   outer stack gave Nebula in place of netlink;
#   the DHCP client's tests (go test: renewing, rebinding, the
#   lease's end, a NAK, against a server of the test's own);
#   the lease: netd has no address configured and gets 10.0.2.15/24
#   with the router 10.0.2.2 and the DNS server 10.0.2.3 from QEMU's
#   DHCP server;
#   the lighthouse given by name in static_host_map (lighthouse.
#   netd.test), resolved through the outer stack by dns.py, a
#   responder on the host's loopback the guest reaches as
#   10.0.2.2:DNS_PORT (-dns in netd.conf; QEMU's own DNS serves no
#   name, it forwards to the host's resolver);
#   a renewal: netd keeps QEMU's lease of a day as one of 20 s
#   (-dhcp-lease), so it renews with 10.0.2.2 at 10 s, unicast;
# and n2b's, the kernel's sockets served by netd (doc/netsock.md):
#   netd's unit tests (go test: netsock.go against a fake device,
#   route.go's rule);
#   busybox wget -q -O - of the host's page by address (http.server
#   on the host's 127.0.0.1:8080, the guest's 10.0.2.2:8080), and
#   busybox nc of a line from the host's 127.0.0.1:7002, each run by
#   ninit (the guest's init, which starts netd), output and exit
#   status compared with the page and the line, and with the
#   reference kernel's run (its own stack, on a second NIC) when
#   build/netd-probes.linux holds one (run.sh -linux writes it);
#   this kernel only: nc of the host's overlay line (192.168.100.1:
#   7001), a socket that route.go sends to Nebula's inside;
# and n2c's, names: the image's /etc/resolv.conf names 127.0.0.1,
# where netd answers on this kernel (its forwarder to netd.conf's dns
# server, dns.py) and ninit on the reference kernel (the same
# forwarding, on its own stack): user/t_resolv (musl's getaddrinfo of
# www.netd.test, a connect and an HTTP GET of the host's page),
# busybox nslookup of the name (its own resolver: connect, send and
# recv on a datagram socket), and busybox wget of the page by name,
# each compared with the reference kernel's run as wget's and nc's.
# NETD_STATIC=1 gives netd the address instead (-addr, -gw): the
# lease's and the renewal's checks become the static address's.
# The guest reaches the host through QEMU's user network: netd sends
# to 10.0.2.2:HOST_PORT, which QEMU's slirp delivers to the host's
# 127.0.0.1:HOST_PORT, where the host's node listens; its answers go
# back through slirp's UDP mapping. Nothing listens in the guest for
# the outside world: the host reaches it only over the tunnel.
# Needs root (TUN, a raw socket for ping) and /dev/net/tun.
# Usage:
#   test/netd/run.sh build/kernel.bin          this kernel
#   test/netd/run.sh -linux [VMLINUZ]          the reference kernel,
#       with an AF_PACKET socket on its virtio-net eth0 standing in
#       for /dev/net0 (test/netd/ninit loads the driver's modules),
#       and the probes on a second NIC of the reference kernel's own
# NETD_KEEP=dir keeps the logs there; HOST_LOG_LEVEL=debug, the host's.
set -eu
. "$(dirname "$0")/../../tools/accel.sh"
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
ref=0
if [ "${1:-}" = "-linux" ]; then
    ref=1
    kernel=${2:-${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}}
else
    kernel=${1:?usage: run.sh KERNEL | run.sh -linux [VMLINUZ]}
fi
kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
HOST_PORT=${HOST_PORT:-4242}
DNS_PORT=${DNS_PORT:-10053}
static=${NETD_STATIC:-0}
lh_name=lighthouse.netd.test
www_name=www.netd.test          # the host's page by name (n2c), dns.py's
host_ip=192.168.100.1
guest_ip=192.168.100.2
guest_port=7000                 # netd serves its line here
host_line_port=7001             # serve.py serves the host's line here
guest_line="hello from the guest"
host_line="hello from the host"
under_line_port=7002            # serve.py's underlay line, on the host's loopback
under_line="hello from the underlay"
http_port=8080                  # http.server's page, on the host's loopback
page="a page from the host, through netd"
b=$root/build/netd-judge
rm -rf "$b"
mkdir -p "$b/bin" "$b/etc"
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0

# The programs.
"$root/user/go/netd/build.sh" "$b/bin/netd"
(cd "$b" && GOBIN="$b/bin" go install \
    github.com/slackhq/nebula/cmd/nebula@v1.12.0 \
    github.com/slackhq/nebula/cmd/nebula-cert@v1.12.0)

(cd "$here/ninit" && go build -trimpath -o "$b/bin/ninit" .)
"$here/bbnet.sh" "$root/build/bbnet/busybox"
make -s -C "$root/user" bin/t_resolv.elf

# The DHCP client's tests and netsock.go's (dhcp_test.go,
# netsock_test.go, route_test.go), on the host: they need the
# patched Nebula build.sh just made, as the build does.
if (cd "$root/user/go/netd" && go test -count=1 .) > "$b/gotest.log" 2>&1; then gotest=0; else gotest=1; fi

# The certificates: a CA of two hours, nodes of one.
cert=$b/bin/nebula-cert
"$cert" ca -name "netd judge" -duration 2h -out-crt "$b/etc/ca.crt" -out-key "$b/etc/ca.key"
"$cert" sign -name host -networks "$host_ip/24" -duration 1h -ca-crt "$b/etc/ca.crt" \
    -ca-key "$b/etc/ca.key" -out-crt "$b/etc/host.crt" -out-key "$b/etc/host.key"
"$cert" sign -name guest -networks "$guest_ip/24" -duration 1h -ca-crt "$b/etc/ca.crt" \
    -ca-key "$b/etc/ca.key" -out-crt "$b/etc/guest.crt" -out-key "$b/etc/guest.key"

firewall='firewall:
  outbound: [{port: any, proto: any, host: any}]
  inbound: [{port: any, proto: any, host: any}]'
cat > "$b/etc/host.yml" <<EOF
pki: {ca: $b/etc/ca.crt, cert: $b/etc/host.crt, key: $b/etc/host.key}
lighthouse: {am_lighthouse: true}
listen: {host: 127.0.0.1, port: $HOST_PORT}
tun: {dev: nebjudge0, mtu: 1280}
punchy: {punch: true}
logging: {level: ${HOST_LOG_LEVEL:-info}}
$firewall
EOF
cat > "$b/etc/nebula.yml" <<EOF
pki: {ca: /etc/netd/ca.crt, cert: /etc/netd/guest.crt, key: /etc/netd/guest.key}
static_host_map: {"$host_ip": ["$lh_name:$HOST_PORT"]}
lighthouse: {hosts: ["$host_ip"], interval: 10}
listen: {host: 0.0.0.0, port: 4242}
punchy: {punch: true}
handshakes: {try_interval: 500ms}
logging: {level: info}
$firewall
EOF
cat > "$b/etc/netd.conf" <<EOF
# netd's configuration (doc/netd.md): flag names, one a line. No
# address: DHCP gives it.
dns 10.0.2.2:$DNS_PORT
dhcp-lease 20s
nebula /etc/netd/nebula.yml
serve $guest_port
line $guest_line
fetch $host_ip:$host_line_port
EOF
[ "$static" = 1 ] && printf 'addr 10.0.2.15/24\ngw 10.0.2.2\n' >> "$b/etc/netd.conf"

# The probes ninit runs once netd serves sockets: NAME APPLET ARG...
{
    echo "wget wget -q -O - http://10.0.2.2:$http_port/index.txt"
    echo "nc nc 10.0.2.2 $under_line_port"
    [ $ref = 1 ] || echo "nc-overlay nc $host_ip $host_line_port"
    echo "resolv /bin/t_resolv $www_name $http_port /index.txt"
    echo "nslookup nslookup $www_name"
    echo "wget-name wget -q -O - http://$www_name:$http_port/index.txt"
} > "$b/etc/probes"
echo "the netd judge" > "$b/etc/motd"
mkdir -p "$b/www"
echo "$page" > "$b/www/index.txt"

# The image: ninit as init, which starts netd; netd's files under
# /etc/netd. Not the gate's.
init=/bin/ninit
{
    echo "dir  bin 755"
    echo "file bin/ninit 755 $b/bin/ninit"
    echo "file bin/netd 755 $b/bin/netd"
    echo "file bin/busybox 755 $root/build/bbnet/busybox"
    echo "file bin/t_resolv 755 $root/user/bin/t_resolv.elf"
    echo "dir  dev 755"
    echo "chr  dev/console 600 5 1"
    echo "chr  dev/null 666 1 3"
    echo "chr  dev/net0 600 10 0"
    echo "chr  dev/netsock 600 10 230"
    echo "dir  etc 755"
    echo "dir  proc 555"
    # This kernel mounts its tmpfs on /tmp at boot and stops without it
    # (PLAN.md, w2b).
    echo "dir  tmp 1777"
    # This kernel's boot selftest reads /etc/motd and panics without it
    # (PLAN.md, n2a's finding outside its grain).
    echo "file etc/motd 644 $b/etc/motd"
    echo "text etc/resolv.conf 644 nameserver 127.0.0.1"
    echo "dir  etc/netd 755"
    for f in netd.conf nebula.yml ca.crt guest.crt guest.key probes; do
        echo "file etc/netd/$f 600 $b/etc/$f"
    done
    if [ $ref = 1 ]; then
        # The reference kernel: its virtio-net driver is modules (Alpine's
        # linux-virt), loaded by ninit, which then runs netd on one NIC.
        mods=$(python3 -I "$here/refmods.py" "$b/mods" "$kernel")
        echo "dir  lib 755"
        for m in $mods; do echo "file lib/$(basename "$m") 644 $m"; done
    fi
} > "$b/manifest"
python3 -I "$root/tools/mkinitrd.py" "$b/manifest" "$b/netd.cpio"

# The host's node and line.
pids=
cleanup() {
    for p in $pids; do kill "$p" 2>/dev/null || true; done
    if [ -n "${NETD_KEEP:-}" ]; then mkdir -p "$NETD_KEEP" && cp "$b"/*.log "$NETD_KEEP"/; fi
}
trap cleanup EXIT INT TERM
"$b/bin/nebula" -config "$b/etc/host.yml" > "$b/host.log" 2>&1 &
pids="$pids $!"
python3 -I "$here/serve.py" "$host_ip" "$host_line_port" "$host_line" > "$b/serve.log" 2>&1 &
pids="$pids $!"
python3 -I "$here/dns.py" "$DNS_PORT" "$lh_name" 10.0.2.2 "$www_name" 10.0.2.2 > "$b/dns.log" 2>&1 &
pids="$pids $!"
python3 -I "$here/serve.py" 127.0.0.1 "$under_line_port" "$under_line" > "$b/serve-under.log" 2>&1 &
pids="$pids $!"
python3 -I -m http.server -b 127.0.0.1 -d "$b/www" "$http_port" > "$b/http.log" 2>&1 &
pids="$pids $!"
# The certificates' notBefore is their making, to the second; the
# guest reads a clock of whole seconds. Let a second pass.
sleep 2

# The guest.
if [ $ref = 1 ]; then
    append="console=ttyS0 rdinit=$init panic=-1 loglevel=1"
else
    append="init=$init"
fi
serial=$b/guest.log
# The reference kernel's own NIC, for its probes (ninit knows it by
# its MAC): a second user network, with the same host behind 10.0.2.2.
own_nic=
[ $ref = 1 ] && own_nic="-netdev user,id=n1,ipv6=off -device virtio-net-pci,addr=5,netdev=n1,mac=52:54:00:12:34:99"
# shellcheck disable=SC2086
qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m 512M \
    -netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0 $own_nic \
    -kernel "$kernel" -initrd "$b/netd.cpio" -append "$append" \
    -serial "file:$serial" -monitor none -display none -no-reboot > "$b/qemu.log" 2>&1 &
pids="$pids $!"

fails=0
ok() { printf "netd: %s: ok\n" "$1"; }
fail() { printf "netd: %s: FAIL%s\n" "$1" "${2:+ ($2)}"; fails=$((fails + 1)); }
# wait_for FILE PATTERN SECONDS
wait_for() {
    n=0
    while [ $n -lt $(($3 * 5)) ]; do
        grep -q "$2" "$1" 2>/dev/null && return 0
        sleep 0.2
        n=$((n + 1))
    done
    return 1
}

if wait_for "$serial" "^netd: time " 60; then
    g=$(sed -n 's/^netd: time \(.*\)$/\1/p' "$serial" | head -n 1)
    gs=$(date -u -d "$g" +%s 2>/dev/null || echo 0)
    skew=$(( $(date -u +%s) - gs ))
    if [ $skew -ge -5 ] && [ $skew -le 60 ]; then ok "guest clock $g"; else fail "guest clock $g" "host $(date -u +%FT%TZ)"; fi
else
    fail "netd starts" "$(tail -n 3 "$serial" 2>/dev/null | tr '\n' ' ')"
fi
if [ "$static" = 1 ]; then
    if wait_for "$serial" "^netd: outer stack: 10.0.2.15/24 via 10.0.2.2" 20; then
        ok "the static address 10.0.2.15/24 via 10.0.2.2"
    else
        fail "the static address" "$(grep '^netd: outer' "$serial" | tr '\n' ' ')"
    fi
elif wait_for "$serial" "^netd: dhcp: lease 10.0.2.15/24 from 10.0.2.2, router 10.0.2.2, dns \[10.0.2.3\]" 60 &&
    ! grep -q "^netd: addr\|^addr" "$b/etc/netd.conf"; then
    ok "the lease, no address configured: $(sed -n 's/^netd: dhcp: lease //p' "$serial" | head -n 1)"
else
    fail "the lease" "$(grep '^netd: dhcp' "$serial" | tail -n 3 | tr '\n' ' ')"
fi
if wait_for "$serial" "^netd: ping 10.0.2.2: reply" 20; then ok "the gateway answers ping"; else fail "the gateway answers ping"; fi
if wait_for "$serial" "^netd: dns: resolved $lh_name (static host $host_ip): \[10.0.2.2\]" 30 &&
    wait_for "$b/dns.log" "^query $lh_name 1 -> 10.0.2.2" 5; then
    ok "the lighthouse by name: $lh_name is 10.0.2.2, through the outer stack"
else
    fail "the lighthouse by name" "$(grep '^netd: dns' "$serial" | tr '\n' ' ') $(tail -n 2 "$b/dns.log" | tr '\n' ' ')"
fi
if wait_for "$serial" "Handshake message received.*certName=host" 60 &&
    wait_for "$b/host.log" "Handshake message received.*certName=guest" 10; then
    ok "handshake"
else
    fail "handshake" "$(grep -m 1 -i 'error' "$serial" "$b/host.log" | head -c 300)"
fi
if python3 -I "$here/ping.py" "$guest_ip" 5 > "$b/ping1.log" 2>&1; then
    ok "the host pings $guest_ip"
else
    fail "the host pings $guest_ip" "$(cat "$b/ping1.log")"
fi
got=$(python3 -I "$here/fetch.py" "$guest_ip" "$guest_port" 2>&1 || true)
if [ "$got" = "$guest_line" ]; then ok "the host fetched \"$got\""; else fail "the host fetches the guest's line" "$got"; fi
if wait_for "$serial" "^netd: fetched \"$host_line\" from $host_ip:$host_line_port" 60; then
    ok "the guest fetched \"$host_line\""
else
    fail "the guest fetches the host's line" "$(grep '^netd: fetch' "$serial" | head -n 1)"
fi
if python3 -I "$here/ping.py" "$guest_ip" 100 > "$b/ping100.log" 2>&1; then
    ok "100 round trips, none lost: $(cat "$b/ping100.log")"
else
    fail "100 round trips" "$(cat "$b/ping100.log")"
fi
# A measure, not a check: a hundred echoes of 1200 bytes, each a
# frame of about 1300 bytes each way on the outer stack (with
# Nebula's header and the tunnel's IP around it), timed.
python3 -I "$here/ping.py" "$guest_ip" 100 1200 > "$b/ping1200.log" 2>&1 || true
echo "netd: measure: 100 echoes of 1200 bytes: $(cat "$b/ping1200.log")"
# The guest's own addresses reach the lighthouse from the outer stack
# (the patch's udp.LocalAddrsLister), not from netlink: the guest
# reports 10.0.2.15 with its port, an address the host never saw on
# the wire (slirp shows it 127.0.0.1).
n=0
while [ $n -lt 30 ]; do
    "$b/bin/nebula" ctl list-lighthouse-addrmap > "$b/addrmap.log" 2>&1 || true
    grep -q '"reported":\["10.0.2.15:4242"\]' "$b/addrmap.log" && break
    sleep 1
    n=$((n + 1))
done
if grep -q '"reported":\["10.0.2.15:4242"\]' "$b/addrmap.log"; then
    ok "the lighthouse has the guest's own address 10.0.2.15:4242, and no other"
else
    fail "the lighthouse has the guest's own address" "$(tr '\n' ' ' < "$b/addrmap.log" | head -c 300)"
fi
if [ $gotest = 0 ]; then
    ok "the DHCP client's and netsock's tests: $(tail -n 1 "$b/gotest.log")"
else
    fail "the DHCP client's and netsock's tests" "$(tail -n 5 "$b/gotest.log" | tr '\n' ' ')"
fi
# n2b: the probes, through netd on this kernel, through its own stack
# on the reference kernel. probe NAME prints what ninit printed of it.
# (The reference kernel's console ends its lines with CR LF.)
probe() { tr -d '\r' < "$serial" | grep "^ninit: $1 \(out|\|err|\|exit \|killed \)" || true; }
if wait_for "$serial" "^ninit: probes done" 240; then
    grep "^ninit: \(sockets\|socket:\|no sockets\)" "$serial" | head -n 3 | sed 's/^/netd: /'
    for name in wget nc nc-overlay wget-name; do
        grep -q "^$name " "$b/etc/probes" || continue
        case $name in
        wget|wget-name) want="ninit: $name out| \"$page\\n\"" ;;
        nc) want="ninit: nc out| \"$under_line\\n\"" ;;
        nc-overlay) want="ninit: nc-overlay out| \"$host_line\\n\"" ;;
        esac
        got=$(probe $name)
        if [ "$got" = "$(printf '%s\nninit: %s exit 0' "$want" "$name")" ]; then
            ok "probe $name: $(printf "%s\n" "$got" | head -n 1 | sed 's/^ninit: [^|]*| //'), exit 0"
        else
            fail "probe $name" "$(printf "%s\n" "$got" | tr '\n' ' ' | head -c 300)"
        fi
    done
    # n2c: the names. t_resolv's answer and its page's bytes, and
    # nslookup's address for the name, each with exit 0.
    got=$(probe resolv)
    if printf '%s\n' "$got" | grep -q "^ninit: resolv out| \"t: answer family 2 10.0.2.2\\\\n\"" &&
        printf '%s\n' "$got" | grep -q "^ninit: resolv out| \"t: read [0-9]* bytes, last 0\\\\n\"" &&
        printf '%s\n' "$got" | grep -q "^ninit: resolv exit 0"; then
        ok "probe resolv: $www_name is 10.0.2.2 by getaddrinfo, the page read"
    else
        fail "probe resolv" "$(printf "%s\n" "$got" | tr '\n' ' ' | head -c 300)"
    fi
    got=$(probe nslookup)
    if printf '%s\n' "$got" | grep -q "^ninit: nslookup out| \"Address: 10.0.2.2\\\\n\"" &&
        printf '%s\n' "$got" | grep -q "^ninit: nslookup exit 0"; then
        ok "probe nslookup: $www_name is 10.0.2.2"
    else
        fail "probe nslookup" "$(printf "%s\n" "$got" | tr '\n' ' ' | head -c 300)"
    fi
    { probe wget; probe nc; probe resolv; probe nslookup; probe wget-name; } > "$b/probes.out"
    keep=$root/build/netd-probes.linux
    if [ $ref = 1 ]; then
        cp "$b/probes.out" "$keep"
        echo "netd: the reference kernel's probes kept in build/netd-probes.linux"
    elif [ -f "$keep" ]; then
        if cmp -s "$keep" "$b/probes.out"; then
            ok "wget, nc, t_resolv, nslookup and wget by name as on the reference kernel (build/netd-probes.linux)"
        else
            fail "the probes as on the reference kernel" "$(diff "$keep" "$b/probes.out" | tr '\n' ' ' | head -c 300)"
        fi
    else
        echo "netd: no reference run kept (run.sh -linux writes build/netd-probes.linux)"
    fi
else
    fail "the probes" "$(grep '^ninit' "$serial" | tail -n 3 | tr '\n' ' ')"
fi
if [ "$static" = 1 ]; then
    if grep -q "^netd: dhcp" "$serial"; then fail "no DHCP with a static address"; else ok "no DHCP with a static address"; fi
elif wait_for "$serial" "^netd: dhcp: renewed 10.0.2.15/24 from 10.0.2.2" 30 &&
    grep -q "^netd: dhcp: renewing 10.0.2.15 with 10.0.2.2" "$serial" &&
    ! grep -q "^netd: dhcp: rebinding\|expired\|NAK" "$serial"; then
    ok "a renewal: $(grep -c '^netd: dhcp: renewed' "$serial") by $(date -u +%T), unicast to 10.0.2.2, the address kept"
else
    fail "a renewal" "$(grep '^netd: dhcp' "$serial" | tail -n 3 | tr '\n' ' ')"
fi
if [ $fails = 0 ]; then echo "netd: PASS"; else echo "netd: FAIL ($fails)"; exit 1; fi
