// Copyright 2026 Pebblebed Management Company, LLC.

// httpget: the socket survey's Go client (PLAN.md, n2a;
// doc/sock-survey.md). net/http's GET of the URL given: Go's own
// resolver (/etc/hosts, /etc/resolv.conf, no cgo), a non-blocking
// socket under the runtime's epoll; prints the status and the body's
// length.
package main

import (
	"fmt"
	"io"
	"net/http"
	"os"
)

func main() {
	resp, err := http.Get(os.Args[1])
	if err != nil {
		fmt.Println("httpget:", err)
		os.Exit(1)
	}
	n, err := io.Copy(io.Discard, resp.Body)
	resp.Body.Close()
	fmt.Println("httpget:", resp.Status, n, "bytes", err)
}
