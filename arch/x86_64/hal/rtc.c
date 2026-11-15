/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: the CMOS real-time clock's read (an MC146818 at I/O ports
 * 0x70 and 0x71; arch/x86_64/INVARIANTS.md, hal/rtc.c). The registers
 * are read when no update is in progress, and read again until two
 * readings agree, so the six fields are of one second; the bytes and
 * status register B go to epoch_seconds (time/epoch.c, emitted from
 * time/epoch.lean), which decodes BCD and 12-hour forms. Once, at
 * boot, on the boot CPU: nothing else touches the ports. */
#include <stdint.h>
#include "arch/x86_64/hal/rtc.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "time/epoch.h"
#include "devices/console/console.h"

#define CMOS_INDEX  0x70
#define CMOS_DATA   0x71

#define RTC_SEC     0x00
#define RTC_MIN     0x02
#define RTC_HOUR    0x04
#define RTC_MDAY    0x07
#define RTC_MON     0x08
#define RTC_YEAR    0x09
#define RTC_REG_A   0x0A
#define RTC_REG_B   0x0B
#define RTC_UIP     0x80                    /* register A: an update is in progress */

/* A register by index. Bit 7 of the index is the NMI mask and stays
 * clear, as the firmware left it. */
static uint8_t cmos_read(uint8_t reg)
{
    outb(CMOS_INDEX, reg);
    return inb(CMOS_DATA);
}

struct rtc_fields {
    uint8_t sec, min, hour, mday, mon, year;
};

/* The six fields, once no update is in progress: UIP is set at most
 * RTC_UIP_MAX before and during each second's update, and the fields
 * are stable while it is clear. */
static struct rtc_fields rtc_snap(void)
{
    while (cmos_read(RTC_REG_A) & RTC_UIP)
        pause();
    struct rtc_fields f;
    f.sec  = cmos_read(RTC_SEC);
    f.min  = cmos_read(RTC_MIN);
    f.hour = cmos_read(RTC_HOUR);
    f.mday = cmos_read(RTC_MDAY);
    f.mon  = cmos_read(RTC_MON);
    f.year = cmos_read(RTC_YEAR);
    return f;
}

static int rtc_same(struct rtc_fields a, struct rtc_fields b)
{
    return a.sec == b.sec && a.min == b.min && a.hour == b.hour && a.mday == b.mday &&
           a.mon == b.mon && a.year == b.year;
}

uint64_t rtc_read_epoch(void)
{
    /* An update between the UIP test and the last read changes a
     * field; a second reading that agrees with the first is of one
     * second. The clock updates once a second, so a few rounds. */
    struct rtc_fields a, b = rtc_snap();
    do {
        a = b;
        b = rtc_snap();
    } while (!rtc_same(a, b));
    uint8_t regb = cmos_read(RTC_REG_B);
    printk("rtc: register B %x (%s, %s)\n", regb, (regb & 4) ? "binary" : "BCD",
           (regb & 2) ? "24-hour" : "12-hour");
    return epoch_seconds(a.sec, a.min, a.hour, a.mday, a.mon, a.year, regb);
}
