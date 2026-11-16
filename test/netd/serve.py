# Copyright 2026 Pebblebed Management Company, LLC.
# The host's line for the netd judge (test/netd/run.sh): a TCP
# listener on ADDR:PORT that writes LINE and a newline to each
# connection and closes it. ADDR is the host's overlay address, so
# the listener waits until the address exists (the TUN is up).
# Usage: python3 -I serve.py ADDR PORT LINE
import socket, sys, time


def main():
    addr, port, line = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    s = socket.socket()
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    for _ in range(300):
        try:
            s.bind((addr, port))
            break
        except OSError:
            time.sleep(0.1)
    else:
        sys.exit("serve.py: cannot bind %s:%d" % (addr, port))
    s.listen(4)
    while True:
        c, peer = s.accept()
        c.sendall(line.encode() + b"\n")
        c.close()
        print("served a line to %s:%d" % peer, flush=True)


if __name__ == "__main__":
    main()
