// Copyright 2026 Pebblebed Management Company, LLC.

// t_gospin: the Go half of PLAN.md's sp1 placement probe
// (doc/sched-survey.md), out of the gate. GOMAXPROCS goroutines spin,
// each on a counter of its own; main notes the counts at 10, 100 and
// 1000 ticks (T = 10 ms) and prints, per window, the CPUs occupied
// against one goroutine spinning alone first (4.00 is all of four),
// as test/sched/t_spread.c does. Then the same with 2 * GOMAXPROCS.
package main

import (
	"fmt"
	"runtime"
	"sync/atomic"
	"time"
)

type slot struct {
	n   atomic.Uint64
	pad [56]byte
}

var marks = []int{10, 100, 1000}

const tick = 10 * time.Millisecond

func run(name string, g int, stop *atomic.Bool, slots []slot) {
	for i := 0; i < g; i++ {
		go func(s *slot) {
			for !stop.Load() {
				for k := 0; k < 1<<14; k++ {
					s.n.Add(1)
				}
			}
		}(&slots[i])
	}
}

func phase(name string, g int, solo float64) {
	fmt.Printf("t: phase %s%d\n", name, g)
	slots := make([]slot, g)
	var stop atomic.Bool
	t0 := time.Now()
	run(name, g, &stop, slots)
	prev := make([]uint64, g)
	last := t0
	for _, m := range marks {
		time.Sleep(time.Until(t0.Add(time.Duration(m) * tick)))
		now := time.Now()
		w := float64(now.Sub(last).Microseconds()) / 1000 // ms, as slept: a sleep may overshoot its mark
		last = now
		fmt.Printf("w: go%s %d %d %.0f\n", name, g, m, w)
		sum, lo, hi, idle := 0.0, 1e18, 0.0, 0
		for i := range slots {
			c := slots[i].n.Load()
			d := float64(c - prev[i])
			prev[i] = c
			sum += d
			share := d / (solo * w)
			if share < lo {
				lo = share
			}
			if share > hi {
				hi = share
			}
			if d == 0 {
				idle++
			}
			fmt.Printf("d: go%s %d %d %d %d\n", name, g, m, i, uint64(d))
		}
		fmt.Printf("r: go%s %d %d occ %.2f min %.2f max %.2f idle %d\n", name, g, m, sum/(solo*w), lo, hi, idle)
	}
	stop.Store(true)
	time.Sleep(5 * tick)
}

func main() {
	fmt.Println("t: ready")
	p := runtime.GOMAXPROCS(0)
	fmt.Printf("r: go numcpu %d gomaxprocs %d\n", runtime.NumCPU(), p)
	fmt.Println("t: phase gosolo")
	slots := make([]slot, 1)
	var stop atomic.Bool
	run("solo", 1, &stop, slots)
	time.Sleep(10 * tick)
	a := slots[0].n.Load()
	time.Sleep(100 * tick)
	b := slots[0].n.Load()
	stop.Store(true)
	solo := float64(b-a) / 1000.0
	fmt.Printf("r: go solo rate %.1f per ms\n", solo)
	time.Sleep(5 * tick)
	phase("spin", p, solo)
	phase("spin", 2*p, solo)
	fmt.Println("t: phase done")
	fmt.Println("t: done")
	select {}
}
