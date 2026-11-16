// Copyright 2026 Pebblebed Management Company, LLC.

// httpserve: the socket survey's Go server (PLAN.md, n2a;
// doc/sock-survey.md). net/http's server on the address given; it
// answers one request with a line and then shuts down (the
// connection closed, the listener closed) and exits.
package main

import (
	"context"
	"fmt"
	"net/http"
	"os"
)

func main() {
	done := make(chan struct{})
	srv := &http.Server{Addr: os.Args[1]}
	srv.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		fmt.Fprintln(w, "hello from httpserve")
		select {
		case <-done:
		default:
			close(done)
		}
	})
	go func() {
		<-done
		srv.Shutdown(context.Background())
	}()
	fmt.Println("httpserve: listening on", os.Args[1])
	err := srv.ListenAndServe()
	fmt.Println("httpserve:", err)
}
