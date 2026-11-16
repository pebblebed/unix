# Copyright 2026 Pebblebed Management Company, LLC.
# ICMP echo for the netd judge (test/netd/run.sh), which has no ping
# binary to lean on: COUNT echoes to ADDR, one at a time, each waited
# for up to a second. Prints "sent S, received R in T s" (T the whole
# run's wall time, the judge's measure of the path's latency) and
# exits 0 when every echo came back. Needs a raw socket (root). Usage:
#   python3 -I ping.py ADDR COUNT [SIZE]
# SIZE is the echo's payload in bytes (default 18).
import os, select, socket, struct, sys, time


def csum(b):
    if len(b) % 2:
        b += b"\0"
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    s = (s >> 16) + (s & 0xFFFF)
    s += s >> 16
    return ~s & 0xFFFF


def main():
    addr, count = sys.argv[1], int(sys.argv[2])
    size = int(sys.argv[3]) if len(sys.argv) > 3 else 18
    sock = socket.socket(socket.AF_INET, socket.SOCK_RAW, socket.IPPROTO_ICMP)
    ident = os.getpid() & 0xFFFF
    got = 0
    start = time.time()
    for seq in range(1, count + 1):
        body = b"netd-judge" + struct.pack("!d", time.time())
        body += b"x" * (size - len(body))
        hdr = struct.pack("!BBHHH", 8, 0, 0, ident, seq)
        pkt = struct.pack("!BBHHH", 8, 0, csum(hdr + body), ident, seq) + body
        sock.sendto(pkt, (addr, 0))
        end = time.time() + 1.0
        while True:
            left = end - time.time()
            if left <= 0 or not select.select([sock], [], [], left)[0]:
                break
            data, src = sock.recvfrom(2048)
            ihl = (data[0] & 0xF) * 4
            t, _, _, i, s = struct.unpack("!BBHHH", data[ihl:ihl + 8])
            if src[0] == addr and t == 0 and i == ident and s == seq:
                got += 1
                break
    print("sent %d, received %d in %.3f s" % (count, got, time.time() - start))
    sys.exit(0 if got == count else 1)


if __name__ == "__main__":
    main()
