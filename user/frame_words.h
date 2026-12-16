/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The frame count's words (/dev/null's MEM_GETFRAMES, files/mem.h)
 * for a test that compares two samples of them.
 *
 * The words are the whole kernel's, and the kernel's own threads
 * move them. The boot exercise's spawner makes threads every round
 * (arch/x86_64/boot/start.c, kthread_spawner). A round that begins
 * before the last round's threads are reaped can find the thread
 * cache empty, and then a unit is born (threads/thread_alloc_unit.c,
 * thread_unit_new): it takes a struct thread and a turnstile from
 * the slab, an exec frame, an fpu frame and a kernel stack, and
 * keeps them for good. So between two samples the slab's frames, the
 * exec frames and the kernel stacks can rise, and the free frames
 * fall, by no doing of the test's.
 *
 * Word 8 (the fpu frames) is one per unit and never falls: two
 * samples whose word 8 is equal had no unit born between them. A
 * test that compares such a word across a stretch of its own work
 * takes the stretch again while units_born says a unit was, at most
 * FRAME_TRIES times, and fails if no stretch was free of one.
 *
 * A stretch that itself forks or makes threads must wait out the
 * reaper (REAP_TICKS, 200 ms) before a retry. Exited threads return
 * to the thread cache only when the reaper runs, so back-to-back
 * retries that finish within one reap period can find the cache
 * empty and birth a new unit on every attempt.
 *
 * Two more things move a word and are no leak (measured on
 * 2026-12-15 over 6,000 rounds of t_chroot's 64 FIFO opens: the free
 * frames never ended lower, and no owner but these moved):
 *
 * The slab holds the same objects in a frame more or a frame fewer
 * from one moment to the next: it gives a frame back when the
 * frame's last object goes and another frame of the class has room.
 * A test that looks for a leaked frame compares frames_loose, the
 * free frames, the slab's and the kernel tests' as one sum, and not
 * the free word (user/t_storm.c).
 *
 * The count is read with no lock (files/memdev.c): the free word
 * first, then the owners by a walk of the frame table. A frame that
 * changes hands during the walk (the boot exercise's busy threads
 * take a test frame and give it back each round) is counted twice
 * or not at all. frame_words_quiet reads until two readings in a
 * row agree. */
#ifndef USER_FRAME_WORDS_H
#define USER_FRAME_WORDS_H
#include <string.h>
#include <sys/ioctl.h>

#define FRAME_WORDS 19
#define FRAME_TRIES 8

static inline int frame_words(int fd, unsigned long w[FRAME_WORDS])
{
    return ioctl(fd, 0x89f8, w);
}

static inline int units_born(const unsigned long *before, const unsigned long *after)
{
    return before[8] != after[8];
}

/* A reading that the next reading agreed with, word for word of the
 * free count and the owners; -1 where there is no count (the
 * reference kernel). After 100 readings with no two alike the last
 * is answered as it is, for the test's comparison to judge. */
static inline int frame_words_quiet(int fd, unsigned long w[FRAME_WORDS])
{
    unsigned long v[FRAME_WORDS];
    if (frame_words(fd, w))
        return -1;
    for (int i = 0; i < 100; i++) {
        if (frame_words(fd, v))
            return -1;
        if (!memcmp(v, w, 16 * sizeof *w))
            break;
        memcpy(w, v, sizeof v);
    }
    return 0;
}

static inline long frames_loose(const unsigned long *w)
{
    return (long)(w[0] + w[2] + w[3]);
}
#endif
