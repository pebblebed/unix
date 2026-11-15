// Copyright 2026 Pebblebed Management Company, LLC.

// Probe (b) of PLAN.md's n1a (doc/net-survey.md): a timer, a
// goroutine blocked on a pipe read, another on a channel, crypto/rand
// and time.Now, so the runtime's poller, its timers, its futexes and
// getrandom are all reached.
package main

import (
	"crypto/rand"
	"fmt"
	"os"
	"time"
)

func main() {
	start := time.Now()
	r, w, err := os.Pipe()
	if err != nil {
		fmt.Println("t: pipe:", err)
		os.Exit(1)
	}
	fromPipe := make(chan string)
	go func() {
		buf := make([]byte, 16)
		n, err := r.Read(buf) // parks in the netpoller
		if err != nil {
			fromPipe <- "error " + err.Error()
			return
		}
		fromPipe <- string(buf[:n])
	}()
	ch := make(chan int)
	done := make(chan bool)
	go func() {
		v := <-ch // parks on the channel
		fmt.Println("t: channel gave", v)
		done <- true
	}()

	timer := time.NewTimer(50 * time.Millisecond)
	<-timer.C
	fmt.Println("t: timer fired")
	w.Write([]byte("ping"))
	fmt.Println("t: pipe gave", <-fromPipe)
	ch <- 7
	<-done

	key := make([]byte, 32)
	if _, err := rand.Read(key); err != nil {
		fmt.Println("t: crypto/rand:", err)
		os.Exit(1)
	}
	fmt.Println("t: crypto/rand gave 32 bytes")
	fmt.Println("t: elapsed at least 50ms:", time.Since(start) >= 50*time.Millisecond)
	fmt.Println("t: year after 2000:", time.Now().Year() > 2000)
}
