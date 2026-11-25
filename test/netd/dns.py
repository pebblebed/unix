# Copyright 2026 Pebblebed Management Company, LLC.
# A DNS responder for the netd judge (test/netd/run.sh), so that the
# judge needs nothing of the outside world: QEMU's DNS at 10.0.2.3
# serves no name of its own, it forwards every query to the host's
# resolver. This answers A queries for each NAME with its ADDR (IN,
# TTL 30), NXDOMAIN for any other name, NOERROR with no answer for
# other types of a NAME; UDP on 127.0.0.1:PORT, which the guest
# reaches as 10.0.2.2:PORT through slirp. Each query is printed, one a
# line: "query NAME TYPE -> ANSWER". Usage:
#   python3 -I dns.py PORT NAME ADDR [NAME ADDR ...]
import socket, struct, sys


def qname(b, i):
    labels = []
    while b[i]:
        n = b[i]
        labels.append(b[i + 1:i + 1 + n].decode("ascii", "replace"))
        i += 1 + n
    return ".".join(labels), i + 1


def main():
    port = int(sys.argv[1])
    names = {sys.argv[i].lower().rstrip("."): sys.argv[i + 1] for i in range(2, len(sys.argv) - 1, 2)}
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind(("127.0.0.1", port))
    print("listening on 127.0.0.1:%d, %s" % (port, names), flush=True)
    while True:
        q, peer = s.recvfrom(1500)
        if len(q) < 12:
            continue
        qid, flags, qd = struct.unpack("!HHH", q[:6])
        if flags & 0x8000 or qd != 1:
            continue
        try:
            n, end = qname(q, 12)
            qtype, qclass = struct.unpack("!HH", q[end:end + 4])
        except (IndexError, struct.error):
            continue
        question = q[12:end + 4]
        rd = flags & 0x0100
        if n.lower() not in names:
            rcode, answers, what = 3, b"", "NXDOMAIN"
        elif qtype == 1 and qclass == 1:
            addr = names[n.lower()]
            rcode, what = 0, addr
            answers = b"\xc0\x0c" + struct.pack("!HHIH", 1, 1, 30, 4) + socket.inet_aton(addr)
        else:
            rcode, answers, what = 0, b"", "no data"
        an = 1 if answers else 0
        hdr = struct.pack("!HHHHHH", qid, 0x8400 | rd | 0x0080 | rcode, 1, an, 0, 0)
        s.sendto(hdr + question + answers, peer)
        print("query %s %d -> %s" % (n, qtype, what), flush=True)


main()
