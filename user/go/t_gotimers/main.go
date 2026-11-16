// Copyright 2026 Pebblebed Management Company, LLC.

// t_gotimers: the Go runtime's scheduler, poller, timers and
// collector in the differential tests (test/diff, PLAN.md's n1f).
// Built static with cgo off by user/Makefile and run as init on both
// kernels. Every "t: " line is a count, a checksum or a truth value
// that the program fixes by construction: no duration, address,
// byte of randomness or scheduling order is printed, and an order is
// printed only where the program forces it (a timer of an hour
// against one of ten milliseconds).
package main

import (
	"crypto/rand"
	"fmt"
	"os"
	"os/signal"
	"runtime"
	"runtime/debug"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

// fanOutIn: a producer, eight workers and a collector over channels.
func fanOutIn() {
	jobs := make(chan int)
	results := make(chan uint64)
	var wg sync.WaitGroup
	for w := 0; w < 8; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for x := range jobs {
				results <- uint64(x) * uint64(x) % 1000003
			}
		}()
	}
	go func() {
		for x := 1; x <= 10000; x++ {
			jobs <- x
		}
		close(jobs)
	}()
	go func() {
		wg.Wait()
		close(results)
	}()
	var n int
	var sum uint64
	for r := range results {
		n++
		sum += r
	}
	fmt.Println("t: fan-in results", n, "checksum", sum)
}

func timers() {
	start := time.Now()
	time.Sleep(20 * time.Millisecond)
	fmt.Println("t: sleep of 20ms at least 20ms:", time.Since(start) >= 20*time.Millisecond)

	long := time.NewTimer(time.Hour)
	short := time.NewTimer(10 * time.Millisecond)
	<-short.C
	fmt.Println("t: short timer fired, long one stopped while pending:", long.Stop())
	fmt.Println("t: stopping the fired timer again:", short.Stop())
	short.Reset(5 * time.Millisecond)
	<-short.C
	fmt.Println("t: reset timer fired")

	tk := time.NewTicker(2 * time.Millisecond)
	ticks := 0
	for ticks < 5 {
		<-tk.C
		ticks++
	}
	tk.Stop()
	quiet := time.NewTimer(20 * time.Millisecond)
	late := 0
	for waiting := true; waiting; {
		select {
		case <-tk.C: // none after Stop (Go 1.23's timer channels)
			late++
		case <-quiet.C:
			waiting = false
		}
	}
	fmt.Println("t: ticker ticked", ticks, "then", late, "after its stop")

	done := make(chan int)
	time.AfterFunc(5*time.Millisecond, func() { done <- 42 })
	fmt.Println("t: AfterFunc gave", <-done)
}

func pipeAndChannel() {
	r, w, err := os.Pipe()
	if err != nil {
		fmt.Println("t: pipe:", err)
		return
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
	gave := make(chan int)
	go func() {
		gave <- <-ch + 1 // parks on the channel
	}()
	// Parked by now or not, the lines below are the same.
	time.Sleep(10 * time.Millisecond)
	w.Write([]byte("ping"))
	fmt.Println("t: pipe reader woke with", <-fromPipe)
	ch <- 6
	fmt.Println("t: channel reader woke with", <-gave)
	r.Close()
	w.Close()
}

func contention() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	counter := 0
	perG := make([]int, 16)
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 20000; i++ {
				mu.Lock()
				counter++
				perG[g]++
				mu.Unlock()
				if i%1000 == 0 {
					runtime.Gosched()
				}
			}
		}(g)
	}
	wg.Wait()
	all := true
	for _, c := range perG {
		all = all && c == 20000
	}
	fmt.Println("t: mutex counter", counter, "every goroutine's share whole:", all)
}

func randomness() {
	a := make([]byte, 32)
	b := make([]byte, 32)
	na, erra := rand.Read(a)
	nb, errb := rand.Read(b)
	differ := string(a) != string(b)
	fmt.Println("t: crypto/rand read", na, nb, "errors", erra == nil && errb == nil, "draws differ:", differ)
	fmt.Println("t: year at least 2026:", time.Now().Year() >= 2026)
}

// collect: the heap grows past 24 MB, is dropped, collected and
// returned to the kernel (debug.FreeOSMemory scavenges: madvise), and
// memory allocated again over the returned pages reads zero, which
// the runtime assumes of them.
var sink [][]byte

func collect() {
	var ms runtime.MemStats
	for i := 0; i < 24; i++ {
		b := make([]byte, 1<<20)
		for j := range b {
			b[j] = byte(j + i)
		}
		sink = append(sink, b)
	}
	runtime.ReadMemStats(&ms)
	grew := ms.HeapAlloc >= 24<<20
	gcBefore := ms.NumGC
	sink = nil
	runtime.GC()
	debug.FreeOSMemory()
	runtime.ReadMemStats(&ms)
	shrank := ms.HeapAlloc < 8<<20
	released := ms.HeapReleased >= 16<<20
	fmt.Println("t: heap grew past 24 MB:", grew, "shrank below 8 MB:", shrank,
		"released 16 MB:", released, "collected:", ms.NumGC > gcBefore)
	zero := true
	for i := 0; i < 24; i++ {
		b := make([]byte, 1<<20)
		for _, v := range b {
			zero = zero && v == 0
		}
		sink = append(sink, b)
	}
	sink = nil
	fmt.Println("t: memory allocated again reads zero:", zero)
}

// preempt: with one P, a goroutine in a loop with no call in it holds
// the P until the runtime preempts it asynchronously (sysmon's
// signal, SIGURG); the main goroutine's sleep then ends and it stops
// the loop. Without the signal the program never prints the line.
func preempt() {
	prev := runtime.GOMAXPROCS(1)
	var stop atomic.Bool
	var spins atomic.Int64
	finished := make(chan bool)
	go func() {
		n := int64(0)
		for !stop.Load() {
			n++
		}
		spins.Store(n)
		finished <- true
	}()
	time.Sleep(50 * time.Millisecond) // the spinner takes the P
	stop.Store(true)
	<-finished
	runtime.GOMAXPROCS(prev)
	fmt.Println("t: spinning goroutine preempted, main ran again:", spins.Load() > 0)
}

func selfSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, syscall.SIGUSR1)
	syscall.Kill(os.Getpid(), syscall.SIGUSR1)
	fmt.Println("t: signal delivered:", <-c)
	signal.Stop(c)
}

func main() {
	fmt.Println("t: gotimers started")
	fanOutIn()
	timers()
	pipeAndChannel()
	contention()
	randomness()
	collect()
	preempt()
	selfSignal()
	fmt.Println("t: gotimers done")
	if os.Getpid() != 1 {
		return
	}
	for {
		time.Sleep(time.Hour)
	}
}
