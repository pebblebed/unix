# Copyright 2026 Pebblebed Management Company, LLC.
# Reads one line from ADDR:PORT over TCP and prints it, for the netd
# judge (test/netd/run.sh): the guest's line over the overlay.
# Usage: python3 -I fetch.py ADDR PORT
import socket, sys


def main():
    s = socket.create_connection((sys.argv[1], int(sys.argv[2])), timeout=10)
    print(s.makefile().readline().rstrip("\n"))


if __name__ == "__main__":
    main()
