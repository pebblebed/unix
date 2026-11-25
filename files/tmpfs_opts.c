/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_opts.lean by `lake build tmpfs_opts_gen`.
 * Do not edit. The Lean files hold the reading of mount(2)'s data
 * string for the filesystem type "tmpfs", byte by byte, as the
 * reference kernel reads it; the proofs (files/tmpfs_opts_run.lean:
 * no byte is read past the length given, and the run ends within a
 * bound linear in it); and the printer that produced this text.
 */
#include <stdint.h>
#include "files/tmpfs_opts.h"

uint64_t tmpfs_opts_parse(const char *s, uint64_t len, uint64_t src0, struct tmpfs_opts *o);

uint64_t tmpfs_opts_parse(const char *s, uint64_t len, uint64_t src0, struct tmpfs_opts *o)
{
    uint64_t err;
    uint64_t bk;
    uint64_t bv;
    uint64_t ino;
    uint64_t ino_set;
    uint64_t mode;
    uint64_t mode_set;
    uint64_t uid;
    uint64_t uid_set;
    uint64_t gid;
    uint64_t gid_set;
    uint64_t sbro;
    uint64_t sbsync;
    uint64_t sbmand;
    uint64_t nsrc;
    uint64_t b;
    uint64_t d;
    uint64_t go;
    uint64_t ok;
    uint64_t sh;
    uint64_t cm;
    uint64_t e;
    uint64_t g;
    uint64_t st;
    uint64_t klen;
    uint64_t m0;
    uint64_t m1;
    uint64_t m2;
    uint64_t m3;
    uint64_t m4;
    uint64_t m5;
    uint64_t m6;
    uint64_t m7;
    uint64_t m8;
    uint64_t m9;
    uint64_t m10;
    uint64_t m11;
    uint64_t m12;
    uint64_t m13;
    uint64_t m14;
    uint64_t m15;
    uint64_t m16;
    uint64_t m17;
    uint64_t m18;
    uint64_t m19;
    uint64_t h0;
    uint64_t h1;
    uint64_t h2;
    uint64_t h3;
    uint64_t kid;
    uint64_t vph;
    uint64_t base;
    uint64_t val;
    uint64_t nd;
    uint64_t vbad;
    uint64_t vlen;
    uint64_t mph;
    uint64_t mb;
    uint64_t mval;
    uint64_t mpct;
    uint64_t mbad;
    uint64_t i;
    err = 0;
    bk = 0;
    bv = 0;
    ino = 0;
    ino_set = 0;
    mode = 0;
    mode_set = 0;
    uid = 0;
    uid_set = 0;
    gid = 0;
    gid_set = 0;
    sbro = 0;
    sbsync = 0;
    sbmand = 0;
    nsrc = src0;
    b = 0;
    d = 0;
    go = 0;
    ok = 0;
    sh = 0;
    cm = 0;
    e = 0;
    g = 0;
    st = 0;
    klen = 0;
    m0 = 1;
    m1 = 1;
    m2 = 1;
    m3 = 1;
    m4 = 1;
    m5 = 1;
    m6 = 1;
    m7 = 1;
    m8 = 1;
    m9 = 1;
    m10 = 1;
    m11 = 1;
    m12 = 1;
    m13 = 1;
    m14 = 1;
    m15 = 1;
    m16 = 1;
    m17 = 1;
    m18 = 1;
    m19 = 1;
    h0 = 1;
    h1 = 1;
    h2 = 1;
    h3 = 1;
    kid = 99;
    vph = 0;
    base = 0;
    val = 0;
    nd = 0;
    vbad = 0;
    vlen = 0;
    mph = 0;
    mb = 10;
    mval = 0;
    mpct = 0;
    mbad = 0;
    i = 0;
    while (i < len + 1 && err == 0) {
        if (i < len) {
            b = *(const uint8_t *)(s + i);
        } else {
            b = TMPFS_END;
        }
        e = 0;
        g = 0;
        if (cm == 1) {
            if (47 < b && b < 58) {
                g = 1;
            } else {
                e = 1;
            }
        }
        if (b == TMPFS_END) {
            e = 1;
        }
        cm = 0;
        if (g == 1) {
            if (st == 0) {
                m0 = 0;
                m1 = 0;
                m2 = 0;
                m3 = 0;
                m4 = 0;
                m5 = 0;
                m6 = 0;
                m7 = 0;
                m8 = 0;
                m9 = 0;
                m10 = 0;
                m11 = 0;
                m12 = 0;
                m13 = 0;
                m14 = 0;
                m15 = 0;
                m16 = 0;
                m17 = 0;
                m18 = 0;
                m19 = 0;
                klen = klen + 1;
            } else {
                h0 = 0;
                h1 = 0;
                h2 = 0;
                h3 = 0;
                vbad = 1;
                mbad = 1;
                vlen = vlen + 1;
            }
        }
        if (e == 1) {
            if (klen == 0 && st == 0) {
            } else {
                if (st == 0) {
                    if (m0 == 1 && klen == 4) {
                        kid = 0;
                    } else {
                        if (m1 == 1 && klen == 9) {
                            kid = 1;
                        } else {
                            if (m2 == 1 && klen == 9) {
                                kid = 2;
                            } else {
                                if (m3 == 1 && klen == 4) {
                                    kid = 3;
                                } else {
                                    if (m4 == 1 && klen == 3) {
                                        kid = 4;
                                    } else {
                                        if (m5 == 1 && klen == 3) {
                                            kid = 5;
                                        } else {
                                            if (m6 == 1 && klen == 4) {
                                                kid = 6;
                                            } else {
                                                if (m7 == 1 && klen == 7) {
                                                    kid = 7;
                                                } else {
                                                    if (m8 == 1 && klen == 7) {
                                                        kid = 8;
                                                    } else {
                                                        if (m9 == 1 && klen == 6) {
                                                            kid = 9;
                                                        } else {
                                                            if (m10 == 1 && klen == 6) {
                                                                kid = 10;
                                                            } else {
                                                                if (m11 == 1 && klen == 7) {
                                                                    kid = 11;
                                                                } else {
                                                                    if (m12 == 1 && klen == 8) {
                                                                        kid = 12;
                                                                    } else {
                                                                        if (m13 == 1 && klen == 4) {
                                                                            kid = 13;
                                                                        } else {
                                                                            if (m14 == 1 && klen == 2) {
                                                                                kid = 14;
                                                                            } else {
                                                                                if (m15 == 1 && klen == 4) {
                                                                                    kid = 15;
                                                                                } else {
                                                                                    if (m16 == 1 && klen == 5) {
                                                                                        kid = 16;
                                                                                    } else {
                                                                                        if (m17 == 1 && klen == 10) {
                                                                                            kid = 17;
                                                                                        } else {
                                                                                            if (m18 == 1 && klen == 6) {
                                                                                                kid = 18;
                                                                                            } else {
                                                                                                if (m19 == 1 && klen == 2) {
                                                                                                    kid = 19;
                                                                                                } else {
                                                                                                    kid = 99;
                                                                                                }
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                ok = 0;
                if (vph == 2 || vph == 5) {
                    ok = 1;
                }
                if (vph == 3 && 0 < nd) {
                    ok = 1;
                }
                if (vbad == 0) {
                } else {
                    ok = 0;
                }
                if (kid == 0) {
                    if (st == 1 && 0 < vlen && mbad == 0 && mph != 2 && (mpct == 0 || mval < TMPFS_PCT_MAX + 1)) {
                        if (mpct == 0) {
                            bk = 1;
                        } else {
                            bk = 2;
                        }
                        bv = mval;
                    } else {
                        err = 1;
                    }
                } else {
                    if (kid == 1) {
                        if (st == 1 && 0 < vlen && mbad == 0 && mph != 2 && mpct == 0) {
                            bk = 3;
                            bv = mval;
                        } else {
                            err = 1;
                        }
                    } else {
                        if (kid == 2) {
                            if (st == 1 && 0 < vlen && mbad == 0 && mph != 2 && mpct == 0) {
                                ino = mval;
                                ino_set = 1;
                            } else {
                                err = 1;
                            }
                        } else {
                            if (kid == 3) {
                                if (st == 1 && ok == 1) {
                                    mode = (val) % (4096);
                                    mode_set = 1;
                                } else {
                                    err = 1;
                                }
                            } else {
                                if (kid == 4) {
                                    if (st == 1 && ok == 1 && val != UINT32_MAX) {
                                        uid = val;
                                        uid_set = 1;
                                    } else {
                                        err = 1;
                                    }
                                } else {
                                    if (kid == 5) {
                                        if (st == 1 && ok == 1 && val != UINT32_MAX) {
                                            gid = val;
                                            gid_set = 1;
                                        } else {
                                            err = 1;
                                        }
                                    } else {
                                        if (kid == 6) {
                                            if (st == 1 && ((h0 == 1 && vlen == 5) || (h1 == 1 && vlen == 6) || (h2 == 1 && vlen == 11) || (h3 == 1 && vlen == 6))) {
                                            } else {
                                                err = 1;
                                            }
                                        } else {
                                            if (kid == 7) {
                                                if (st == 0) {
                                                } else {
                                                    err = 1;
                                                }
                                            } else {
                                                if (kid == 8) {
                                                    if (st == 0) {
                                                    } else {
                                                        err = 1;
                                                    }
                                                } else {
                                                    if (kid == 9) {
                                                        if (st == 0) {
                                                        } else {
                                                            err = 1;
                                                        }
                                                    } else {
                                                        if (kid == 10) {
                                                            if (st == 1 && 0 < vlen && nsrc == 0) {
                                                                nsrc = 1;
                                                            } else {
                                                                err = 1;
                                                            }
                                                        } else {
                                                            if (kid == 11) {
                                                            } else {
                                                                if (kid == 12) {
                                                                } else {
                                                                    if (kid == 13) {
                                                                        sbmand = 1;
                                                                    } else {
                                                                        if (kid == 14) {
                                                                            sbro = 1;
                                                                        } else {
                                                                            if (kid == 15) {
                                                                                sbsync = 1;
                                                                            } else {
                                                                                if (kid == 16) {
                                                                                    sbsync = 2;
                                                                                } else {
                                                                                    if (kid == 17) {
                                                                                    } else {
                                                                                        if (kid == 18) {
                                                                                            sbmand = 2;
                                                                                        } else {
                                                                                            if (kid == 19) {
                                                                                                sbro = 2;
                                                                                            } else {
                                                                                                err = 1;
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            st = 0;
            klen = 0;
            m0 = 1;
            m1 = 1;
            m2 = 1;
            m3 = 1;
            m4 = 1;
            m5 = 1;
            m6 = 1;
            m7 = 1;
            m8 = 1;
            m9 = 1;
            m10 = 1;
            m11 = 1;
            m12 = 1;
            m13 = 1;
            m14 = 1;
            m15 = 1;
            m16 = 1;
            m17 = 1;
            m18 = 1;
            m19 = 1;
            h0 = 1;
            h1 = 1;
            h2 = 1;
            h3 = 1;
            kid = 99;
            vph = 0;
            base = 0;
            val = 0;
            nd = 0;
            vbad = 0;
            vlen = 0;
            mph = 0;
            mb = 10;
            mval = 0;
            mpct = 0;
            mbad = 0;
        }
        if (b == TMPFS_END) {
        } else {
            if (b == ',') {
                cm = 1;
            } else {
                if (st == 0) {
                    if (b == '=') {
                        if (m0 == 1 && klen == 4) {
                            kid = 0;
                        } else {
                            if (m1 == 1 && klen == 9) {
                                kid = 1;
                            } else {
                                if (m2 == 1 && klen == 9) {
                                    kid = 2;
                                } else {
                                    if (m3 == 1 && klen == 4) {
                                        kid = 3;
                                    } else {
                                        if (m4 == 1 && klen == 3) {
                                            kid = 4;
                                        } else {
                                            if (m5 == 1 && klen == 3) {
                                                kid = 5;
                                            } else {
                                                if (m6 == 1 && klen == 4) {
                                                    kid = 6;
                                                } else {
                                                    if (m7 == 1 && klen == 7) {
                                                        kid = 7;
                                                    } else {
                                                        if (m8 == 1 && klen == 7) {
                                                            kid = 8;
                                                        } else {
                                                            if (m9 == 1 && klen == 6) {
                                                                kid = 9;
                                                            } else {
                                                                if (m10 == 1 && klen == 6) {
                                                                    kid = 10;
                                                                } else {
                                                                    if (m11 == 1 && klen == 7) {
                                                                        kid = 11;
                                                                    } else {
                                                                        if (m12 == 1 && klen == 8) {
                                                                            kid = 12;
                                                                        } else {
                                                                            if (m13 == 1 && klen == 4) {
                                                                                kid = 13;
                                                                            } else {
                                                                                if (m14 == 1 && klen == 2) {
                                                                                    kid = 14;
                                                                                } else {
                                                                                    if (m15 == 1 && klen == 4) {
                                                                                        kid = 15;
                                                                                    } else {
                                                                                        if (m16 == 1 && klen == 5) {
                                                                                            kid = 16;
                                                                                        } else {
                                                                                            if (m17 == 1 && klen == 10) {
                                                                                                kid = 17;
                                                                                            } else {
                                                                                                if (m18 == 1 && klen == 6) {
                                                                                                    kid = 18;
                                                                                                } else {
                                                                                                    if (m19 == 1 && klen == 2) {
                                                                                                        kid = 19;
                                                                                                    } else {
                                                                                                        kid = 99;
                                                                                                    }
                                                                                                }
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        st = 1;
                    } else {
                        if (klen * 256 + b == 115 || klen * 256 + b == 361 || klen * 256 + b == 634 || klen * 256 + b == 869) {
                        } else {
                            m0 = 0;
                        }
                        if (klen * 256 + b == 110 || klen * 256 + b == 370 || klen * 256 + b == 607 || klen * 256 + b == 866 || klen * 256 + b == 1132 || klen * 256 + b == 1391 || klen * 256 + b == 1635 || klen * 256 + b == 1899 || klen * 256 + b == 2163) {
                        } else {
                            m1 = 0;
                        }
                        if (klen * 256 + b == 110 || klen * 256 + b == 370 || klen * 256 + b == 607 || klen * 256 + b == 873 || klen * 256 + b == 1134 || klen * 256 + b == 1391 || klen * 256 + b == 1636 || klen * 256 + b == 1893 || klen * 256 + b == 2163) {
                        } else {
                            m2 = 0;
                        }
                        if (klen * 256 + b == 109 || klen * 256 + b == 367 || klen * 256 + b == 612 || klen * 256 + b == 869) {
                        } else {
                            m3 = 0;
                        }
                        if (klen * 256 + b == 117 || klen * 256 + b == 361 || klen * 256 + b == 612) {
                        } else {
                            m4 = 0;
                        }
                        if (klen * 256 + b == 103 || klen * 256 + b == 361 || klen * 256 + b == 612) {
                        } else {
                            m5 = 0;
                        }
                        if (klen * 256 + b == 104 || klen * 256 + b == 373 || klen * 256 + b == 615 || klen * 256 + b == 869) {
                        } else {
                            m6 = 0;
                        }
                        if (klen * 256 + b == 105 || klen * 256 + b == 366 || klen * 256 + b == 623 || klen * 256 + b == 868 || klen * 256 + b == 1125 || klen * 256 + b == 1331 || klen * 256 + b == 1586) {
                        } else {
                            m7 = 0;
                        }
                        if (klen * 256 + b == 105 || klen * 256 + b == 366 || klen * 256 + b == 623 || klen * 256 + b == 868 || klen * 256 + b == 1125 || klen * 256 + b == 1334 || klen * 256 + b == 1588) {
                        } else {
                            m8 = 0;
                        }
                        if (klen * 256 + b == 110 || klen * 256 + b == 367 || klen * 256 + b == 627 || klen * 256 + b == 887 || klen * 256 + b == 1121 || klen * 256 + b == 1392) {
                        } else {
                            m9 = 0;
                        }
                        if (klen * 256 + b == 115 || klen * 256 + b == 367 || klen * 256 + b == 629 || klen * 256 + b == 882 || klen * 256 + b == 1123 || klen * 256 + b == 1381) {
                        } else {
                            m10 = 0;
                        }
                        if (klen * 256 + b == 100 || klen * 256 + b == 361 || klen * 256 + b == 626 || klen * 256 + b == 883 || klen * 256 + b == 1145 || klen * 256 + b == 1390 || klen * 256 + b == 1635) {
                        } else {
                            m11 = 0;
                        }
                        if (klen * 256 + b == 108 || klen * 256 + b == 353 || klen * 256 + b == 634 || klen * 256 + b == 889 || klen * 256 + b == 1140 || klen * 256 + b == 1385 || klen * 256 + b == 1645 || klen * 256 + b == 1893) {
                        } else {
                            m12 = 0;
                        }
                        if (klen * 256 + b == 109 || klen * 256 + b == 353 || klen * 256 + b == 622 || klen * 256 + b == 868) {
                        } else {
                            m13 = 0;
                        }
                        if (klen * 256 + b == 114 || klen * 256 + b == 367) {
                        } else {
                            m14 = 0;
                        }
                        if (klen * 256 + b == 115 || klen * 256 + b == 377 || klen * 256 + b == 622 || klen * 256 + b == 867) {
                        } else {
                            m15 = 0;
                        }
                        if (klen * 256 + b == 97 || klen * 256 + b == 371 || klen * 256 + b == 633 || klen * 256 + b == 878 || klen * 256 + b == 1123) {
                        } else {
                            m16 = 0;
                        }
                        if (klen * 256 + b == 110 || klen * 256 + b == 367 || klen * 256 + b == 620 || klen * 256 + b == 865 || klen * 256 + b == 1146 || klen * 256 + b == 1401 || klen * 256 + b == 1652 || klen * 256 + b == 1897 || klen * 256 + b == 2157 || klen * 256 + b == 2405) {
                        } else {
                            m17 = 0;
                        }
                        if (klen * 256 + b == 110 || klen * 256 + b == 367 || klen * 256 + b == 621 || klen * 256 + b == 865 || klen * 256 + b == 1134 || klen * 256 + b == 1380) {
                        } else {
                            m18 = 0;
                        }
                        if (klen * 256 + b == 114 || klen * 256 + b == 375) {
                        } else {
                            m19 = 0;
                        }
                        klen = klen + 1;
                    }
                } else {
                    d = 99;
                    if (47 < b && b < 58) {
                        d = b - 48;
                    }
                    if (96 < b && b < 103) {
                        d = b - 87;
                    }
                    if (64 < b && b < 71) {
                        d = b - 55;
                    }
                    if (vlen * 256 + b == 110 || vlen * 256 + b == 357 || vlen * 256 + b == 630 || vlen * 256 + b == 869 || vlen * 256 + b == 1138) {
                    } else {
                        h0 = 0;
                    }
                    if (vlen * 256 + b == 97 || vlen * 256 + b == 364 || vlen * 256 + b == 631 || vlen * 256 + b == 865 || vlen * 256 + b == 1145 || vlen * 256 + b == 1395) {
                    } else {
                        h1 = 0;
                    }
                    if (vlen * 256 + b == 119 || vlen * 256 + b == 361 || vlen * 256 + b == 628 || vlen * 256 + b == 872 || vlen * 256 + b == 1129 || vlen * 256 + b == 1390 || vlen * 256 + b == 1631 || vlen * 256 + b == 1907 || vlen * 256 + b == 2153 || vlen * 256 + b == 2426 || vlen * 256 + b == 2661) {
                    } else {
                        h2 = 0;
                    }
                    if (vlen * 256 + b == 97 || vlen * 256 + b == 356 || vlen * 256 + b == 630 || vlen * 256 + b == 873 || vlen * 256 + b == 1139 || vlen * 256 + b == 1381) {
                    } else {
                        h3 = 0;
                    }
                    if (vbad == 0) {
                        go = 1;
                        if (vph == 0) {
                            vph = 1;
                            if (b == '+') {
                                go = 0;
                            }
                        }
                        if (go == 1 && vph == 1) {
                            if (kid == 3) {
                                base = 8;
                                vph = 3;
                            } else {
                                if (b == '0') {
                                    vph = 2;
                                    nd = 1;
                                    go = 0;
                                } else {
                                    base = 10;
                                    vph = 3;
                                }
                            }
                        } else {
                            if (go == 1 && vph == 2) {
                                if (b == 'x' || b == 'X') {
                                    vph = 4;
                                    go = 0;
                                } else {
                                    base = 8;
                                    vph = 3;
                                }
                            } else {
                                if (go == 1 && vph == 4) {
                                    if (d < 16) {
                                        base = 16;
                                        nd = 0;
                                        vph = 3;
                                    } else {
                                        vbad = 1;
                                        go = 0;
                                    }
                                } else {
                                    if (go == 1 && vph == 5) {
                                        vbad = 1;
                                        go = 0;
                                    }
                                }
                            }
                        }
                        if (go == 1 && vph == 3) {
                            if (d < base) {
                                val = val * base + d;
                                nd = nd + 1;
                                if (UINT32_MAX < val) {
                                    vbad = 1;
                                }
                            } else {
                                if (b == '\n' && 0 < nd) {
                                    vph = 5;
                                } else {
                                    vbad = 1;
                                }
                            }
                        }
                    }
                    if (mbad == 0) {
                        if (mph == 0) {
                            if (b == '0') {
                                mph = 1;
                                mb = 8;
                            } else {
                                if (d < 10) {
                                    mb = 10;
                                    mval = d;
                                    mph = 3;
                                } else {
                                    sh = 0;
                                    if (b == 'K') {
                                        sh = 1;
                                    }
                                    if (b == 'M') {
                                        sh = 2;
                                    }
                                    if (b == 'G') {
                                        sh = 3;
                                    }
                                    if (b == 'T') {
                                        sh = 4;
                                    }
                                    if (b == 'P') {
                                        sh = 5;
                                    }
                                    if (b == 'E') {
                                        sh = 6;
                                    }
                                    if (b == 'k') {
                                        sh = 1;
                                    }
                                    if (b == 'm') {
                                        sh = 2;
                                    }
                                    if (b == 'g') {
                                        sh = 3;
                                    }
                                    if (b == 't') {
                                        sh = 4;
                                    }
                                    if (b == 'p') {
                                        sh = 5;
                                    }
                                    if (b == 'e') {
                                        sh = 6;
                                    }
                                    if (0 < sh) {
                                        if (0 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        if (1 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        if (2 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        if (3 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        if (4 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        if (5 < sh && mbad == 0) {
                                            mval = mval * 1024;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        }
                                        mph = 4;
                                    } else {
                                        if (b == '%') {
                                            mpct = 1;
                                            mph = 5;
                                        } else {
                                            mbad = 1;
                                        }
                                    }
                                }
                            }
                        } else {
                            if (mph == 1) {
                                if (b == 'x' || b == 'X') {
                                    mph = 2;
                                } else {
                                    if (d < 8) {
                                        mval = d;
                                        mph = 3;
                                    } else {
                                        sh = 0;
                                        if (b == 'K') {
                                            sh = 1;
                                        }
                                        if (b == 'M') {
                                            sh = 2;
                                        }
                                        if (b == 'G') {
                                            sh = 3;
                                        }
                                        if (b == 'T') {
                                            sh = 4;
                                        }
                                        if (b == 'P') {
                                            sh = 5;
                                        }
                                        if (b == 'E') {
                                            sh = 6;
                                        }
                                        if (b == 'k') {
                                            sh = 1;
                                        }
                                        if (b == 'm') {
                                            sh = 2;
                                        }
                                        if (b == 'g') {
                                            sh = 3;
                                        }
                                        if (b == 't') {
                                            sh = 4;
                                        }
                                        if (b == 'p') {
                                            sh = 5;
                                        }
                                        if (b == 'e') {
                                            sh = 6;
                                        }
                                        if (0 < sh) {
                                            if (0 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            if (1 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            if (2 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            if (3 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            if (4 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            if (5 < sh && mbad == 0) {
                                                mval = mval * 1024;
                                                if (TMPFS_OPT_MAX < mval) {
                                                    mbad = 1;
                                                }
                                            }
                                            mph = 4;
                                        } else {
                                            if (b == '%') {
                                                mpct = 1;
                                                mph = 5;
                                            } else {
                                                mbad = 1;
                                            }
                                        }
                                    }
                                }
                            } else {
                                if (mph == 2) {
                                    if (d < 16) {
                                        mb = 16;
                                        mval = d;
                                        mph = 3;
                                    } else {
                                        mbad = 1;
                                    }
                                } else {
                                    if (mph == 3) {
                                        if (d < mb) {
                                            mval = mval * mb + d;
                                            if (TMPFS_OPT_MAX < mval) {
                                                mbad = 1;
                                            }
                                        } else {
                                            sh = 0;
                                            if (b == 'K') {
                                                sh = 1;
                                            }
                                            if (b == 'M') {
                                                sh = 2;
                                            }
                                            if (b == 'G') {
                                                sh = 3;
                                            }
                                            if (b == 'T') {
                                                sh = 4;
                                            }
                                            if (b == 'P') {
                                                sh = 5;
                                            }
                                            if (b == 'E') {
                                                sh = 6;
                                            }
                                            if (b == 'k') {
                                                sh = 1;
                                            }
                                            if (b == 'm') {
                                                sh = 2;
                                            }
                                            if (b == 'g') {
                                                sh = 3;
                                            }
                                            if (b == 't') {
                                                sh = 4;
                                            }
                                            if (b == 'p') {
                                                sh = 5;
                                            }
                                            if (b == 'e') {
                                                sh = 6;
                                            }
                                            if (0 < sh) {
                                                if (0 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                if (1 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                if (2 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                if (3 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                if (4 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                if (5 < sh && mbad == 0) {
                                                    mval = mval * 1024;
                                                    if (TMPFS_OPT_MAX < mval) {
                                                        mbad = 1;
                                                    }
                                                }
                                                mph = 4;
                                            } else {
                                                if (b == '%') {
                                                    mpct = 1;
                                                    mph = 5;
                                                } else {
                                                    mbad = 1;
                                                }
                                            }
                                        }
                                    } else {
                                        if (mph == 4) {
                                            if (b == '%') {
                                                mpct = 1;
                                                mph = 5;
                                            } else {
                                                mbad = 1;
                                            }
                                        } else {
                                            mbad = 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    vlen = vlen + 1;
                }
            }
        }
        i = i + 1;
    }
    o->bk = bk;
    o->bv = bv;
    o->ino = ino;
    o->ino_set = ino_set;
    o->mode = mode;
    o->mode_set = mode_set;
    o->uid = uid;
    o->uid_set = uid_set;
    o->gid = gid;
    o->gid_set = gid_set;
    o->nsrc = nsrc;
    o->sbro = sbro;
    o->sbsync = sbsync;
    o->sbmand = sbmand;
    return err;
}
