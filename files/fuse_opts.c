/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse_opts.lean by `lake build fuse_opts_gen`.
 * Do not edit. The Lean files hold the reading of mount(2)'s data
 * string for the filesystem type "fuse", byte by byte, as the
 * reference kernel reads it; the proofs (files/fuse_opts_run.lean:
 * no byte is read past the length given, and the run ends within a
 * bound linear in it); and the printer that produced this text.
 */
#include <stdint.h>
#include "files/fuse_opts.h"

uint64_t fuse_opts_parse(const char *s, uint64_t len, uint64_t src0, uint64_t sub0, struct fuse_opts *o);

uint64_t fuse_opts_parse(const char *s, uint64_t len, uint64_t src0, uint64_t sub0, struct fuse_opts *o)
{
    uint64_t err;
    uint64_t fd;
    uint64_t fd_set;
    uint64_t rmode;
    uint64_t rmode_set;
    uint64_t uid;
    uint64_t uid_set;
    uint64_t gid;
    uint64_t gid_set;
    uint64_t mread;
    uint64_t dperm;
    uint64_t aother;
    uint64_t nsub;
    uint64_t nsrc;
    uint64_t b;
    uint64_t d;
    uint64_t go;
    uint64_t ok;
    uint64_t ft;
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
    uint64_t kid;
    uint64_t vph;
    uint64_t base;
    uint64_t val;
    uint64_t nd;
    uint64_t vbad;
    uint64_t vlen;
    uint64_t i;
    err = 0;
    fd = 0;
    fd_set = 0;
    rmode = 0;
    rmode_set = 0;
    uid = 0;
    uid_set = 0;
    gid = 0;
    gid_set = 0;
    mread = 0;
    dperm = 0;
    aother = 0;
    nsub = sub0;
    nsrc = src0;
    b = 0;
    d = 0;
    go = 0;
    ok = 0;
    ft = 0;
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
    kid = 99;
    vph = 0;
    base = 0;
    val = 0;
    nd = 0;
    vbad = 0;
    vlen = 0;
    i = 0;
    while (i < len + 1 && err == 0) {
        if (i < len) {
            b = *(const uint8_t *)(s + i);
        } else {
            b = ',';
        }
        if (b == ',') {
            if (klen == 0) {
            } else {
                if (st == 0) {
                    if (m0 == 1 && klen == 2) {
                        kid = 0;
                    } else {
                        if (m1 == 1 && klen == 8) {
                            kid = 1;
                        } else {
                            if (m2 == 1 && klen == 7) {
                                kid = 2;
                            } else {
                                if (m3 == 1 && klen == 8) {
                                    kid = 3;
                                } else {
                                    if (m4 == 1 && klen == 8) {
                                        kid = 4;
                                    } else {
                                        if (m5 == 1 && klen == 7) {
                                            kid = 5;
                                        } else {
                                            if (m6 == 1 && klen == 19) {
                                                kid = 6;
                                            } else {
                                                if (m7 == 1 && klen == 11) {
                                                    kid = 7;
                                                } else {
                                                    if (m8 == 1 && klen == 7) {
                                                        kid = 8;
                                                    } else {
                                                        if (m9 == 1 && klen == 6) {
                                                            kid = 9;
                                                        } else {
                                                            if (m10 == 1 && klen == 7) {
                                                                kid = 10;
                                                            } else {
                                                                if (m11 == 1 && klen == 8) {
                                                                    kid = 11;
                                                                } else {
                                                                    if (m12 == 1 && klen == 4) {
                                                                        kid = 12;
                                                                    } else {
                                                                        if (m13 == 1 && klen == 2) {
                                                                            kid = 13;
                                                                        } else {
                                                                            if (m14 == 1 && klen == 4) {
                                                                                kid = 14;
                                                                            } else {
                                                                                if (m15 == 1 && klen == 5) {
                                                                                    kid = 15;
                                                                                } else {
                                                                                    if (m16 == 1 && klen == 10) {
                                                                                        kid = 16;
                                                                                    } else {
                                                                                        if (m17 == 1 && klen == 6) {
                                                                                            kid = 17;
                                                                                        } else {
                                                                                            if (m18 == 1 && klen == 2) {
                                                                                                kid = 18;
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
                    if (st == 1 && ok == 1) {
                        fd = val;
                        fd_set = 1;
                    } else {
                        err = 1;
                    }
                } else {
                    if (kid == 1) {
                        if (st == 1 && ok == 1) {
                            ft = (val) % (65536) - (val) % (4096);
                            if (ft == 49152 || ft == 32768 || ft == 16384 || ft == 40960 || ft == 8192 || ft == 24576 || ft == 4096) {
                                rmode = val;
                                rmode_set = 1;
                            } else {
                                err = 1;
                            }
                        } else {
                            err = 1;
                        }
                    } else {
                        if (kid == 2) {
                            if (st == 1 && ok == 1 && val != UINT32_MAX) {
                                uid = val;
                                uid_set = 1;
                            } else {
                                err = 1;
                            }
                        } else {
                            if (kid == 3) {
                                if (st == 1 && ok == 1 && val != UINT32_MAX) {
                                    gid = val;
                                    gid_set = 1;
                                } else {
                                    err = 1;
                                }
                            } else {
                                if (kid == 4) {
                                    if (st == 1 && ok == 1) {
                                        mread = val;
                                    } else {
                                        err = 1;
                                    }
                                } else {
                                    if (kid == 5) {
                                        err = 1;
                                    } else {
                                        if (kid == 6) {
                                            if (st == 0) {
                                                dperm = 1;
                                            } else {
                                                err = 1;
                                            }
                                        } else {
                                            if (kid == 7) {
                                                if (st == 0) {
                                                    aother = 1;
                                                } else {
                                                    err = 1;
                                                }
                                            } else {
                                                if (kid == 8) {
                                                    if (st == 1 && 0 < vlen && nsub == 0) {
                                                        nsub = 1;
                                                    } else {
                                                        err = 1;
                                                    }
                                                } else {
                                                    if (kid == 9) {
                                                        if (st == 1 && 0 < vlen && nsrc == 0) {
                                                            nsrc = 1;
                                                        } else {
                                                            err = 1;
                                                        }
                                                    } else {
                                                        if (kid == 10) {
                                                        } else {
                                                            if (kid == 11) {
                                                            } else {
                                                                if (kid == 12) {
                                                                } else {
                                                                    if (kid == 13) {
                                                                    } else {
                                                                        if (kid == 14) {
                                                                        } else {
                                                                            if (kid == 15) {
                                                                            } else {
                                                                                if (kid == 16) {
                                                                                } else {
                                                                                    if (kid == 17) {
                                                                                    } else {
                                                                                        if (kid == 18) {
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
            kid = 99;
            vph = 0;
            base = 0;
            val = 0;
            nd = 0;
            vbad = 0;
            vlen = 0;
        } else {
            if (st == 0) {
                if (b == '=') {
                    if (m0 == 1 && klen == 2) {
                        kid = 0;
                    } else {
                        if (m1 == 1 && klen == 8) {
                            kid = 1;
                        } else {
                            if (m2 == 1 && klen == 7) {
                                kid = 2;
                            } else {
                                if (m3 == 1 && klen == 8) {
                                    kid = 3;
                                } else {
                                    if (m4 == 1 && klen == 8) {
                                        kid = 4;
                                    } else {
                                        if (m5 == 1 && klen == 7) {
                                            kid = 5;
                                        } else {
                                            if (m6 == 1 && klen == 19) {
                                                kid = 6;
                                            } else {
                                                if (m7 == 1 && klen == 11) {
                                                    kid = 7;
                                                } else {
                                                    if (m8 == 1 && klen == 7) {
                                                        kid = 8;
                                                    } else {
                                                        if (m9 == 1 && klen == 6) {
                                                            kid = 9;
                                                        } else {
                                                            if (m10 == 1 && klen == 7) {
                                                                kid = 10;
                                                            } else {
                                                                if (m11 == 1 && klen == 8) {
                                                                    kid = 11;
                                                                } else {
                                                                    if (m12 == 1 && klen == 4) {
                                                                        kid = 12;
                                                                    } else {
                                                                        if (m13 == 1 && klen == 2) {
                                                                            kid = 13;
                                                                        } else {
                                                                            if (m14 == 1 && klen == 4) {
                                                                                kid = 14;
                                                                            } else {
                                                                                if (m15 == 1 && klen == 5) {
                                                                                    kid = 15;
                                                                                } else {
                                                                                    if (m16 == 1 && klen == 10) {
                                                                                        kid = 16;
                                                                                    } else {
                                                                                        if (m17 == 1 && klen == 6) {
                                                                                            kid = 17;
                                                                                        } else {
                                                                                            if (m18 == 1 && klen == 2) {
                                                                                                kid = 18;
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
                    st = 1;
                } else {
                    if (klen * 256 + b == 102 || klen * 256 + b == 356) {
                    } else {
                        m0 = 0;
                    }
                    if (klen * 256 + b == 114 || klen * 256 + b == 367 || klen * 256 + b == 623 || klen * 256 + b == 884 || klen * 256 + b == 1133 || klen * 256 + b == 1391 || klen * 256 + b == 1636 || klen * 256 + b == 1893) {
                    } else {
                        m1 = 0;
                    }
                    if (klen * 256 + b == 117 || klen * 256 + b == 371 || klen * 256 + b == 613 || klen * 256 + b == 882 || klen * 256 + b == 1119 || klen * 256 + b == 1385 || klen * 256 + b == 1636) {
                    } else {
                        m2 = 0;
                    }
                    if (klen * 256 + b == 103 || klen * 256 + b == 370 || klen * 256 + b == 623 || klen * 256 + b == 885 || klen * 256 + b == 1136 || klen * 256 + b == 1375 || klen * 256 + b == 1641 || klen * 256 + b == 1892) {
                    } else {
                        m3 = 0;
                    }
                    if (klen * 256 + b == 109 || klen * 256 + b == 353 || klen * 256 + b == 632 || klen * 256 + b == 863 || klen * 256 + b == 1138 || klen * 256 + b == 1381 || klen * 256 + b == 1633 || klen * 256 + b == 1892) {
                    } else {
                        m4 = 0;
                    }
                    if (klen * 256 + b == 98 || klen * 256 + b == 364 || klen * 256 + b == 619 || klen * 256 + b == 883 || klen * 256 + b == 1129 || klen * 256 + b == 1402 || klen * 256 + b == 1637) {
                    } else {
                        m5 = 0;
                    }
                    if (klen * 256 + b == 100 || klen * 256 + b == 357 || klen * 256 + b == 614 || klen * 256 + b == 865 || klen * 256 + b == 1141 || klen * 256 + b == 1388 || klen * 256 + b == 1652 || klen * 256 + b == 1887 || klen * 256 + b == 2160 || klen * 256 + b == 2405 || klen * 256 + b == 2674 || klen * 256 + b == 2925 || klen * 256 + b == 3177 || klen * 256 + b == 3443 || klen * 256 + b == 3699 || klen * 256 + b == 3945 || klen * 256 + b == 4207 || klen * 256 + b == 4462 || klen * 256 + b == 4723) {
                    } else {
                        m6 = 0;
                    }
                    if (klen * 256 + b == 97 || klen * 256 + b == 364 || klen * 256 + b == 620 || klen * 256 + b == 879 || klen * 256 + b == 1143 || klen * 256 + b == 1375 || klen * 256 + b == 1647 || klen * 256 + b == 1908 || klen * 256 + b == 2152 || klen * 256 + b == 2405 || klen * 256 + b == 2674) {
                    } else {
                        m7 = 0;
                    }
                    if (klen * 256 + b == 115 || klen * 256 + b == 373 || klen * 256 + b == 610 || klen * 256 + b == 884 || klen * 256 + b == 1145 || klen * 256 + b == 1392 || klen * 256 + b == 1637) {
                    } else {
                        m8 = 0;
                    }
                    if (klen * 256 + b == 115 || klen * 256 + b == 367 || klen * 256 + b == 629 || klen * 256 + b == 882 || klen * 256 + b == 1123 || klen * 256 + b == 1381) {
                    } else {
                        m9 = 0;
                    }
                    if (klen * 256 + b == 100 || klen * 256 + b == 361 || klen * 256 + b == 626 || klen * 256 + b == 883 || klen * 256 + b == 1145 || klen * 256 + b == 1390 || klen * 256 + b == 1635) {
                    } else {
                        m10 = 0;
                    }
                    if (klen * 256 + b == 108 || klen * 256 + b == 353 || klen * 256 + b == 634 || klen * 256 + b == 889 || klen * 256 + b == 1140 || klen * 256 + b == 1385 || klen * 256 + b == 1645 || klen * 256 + b == 1893) {
                    } else {
                        m11 = 0;
                    }
                    if (klen * 256 + b == 109 || klen * 256 + b == 353 || klen * 256 + b == 622 || klen * 256 + b == 868) {
                    } else {
                        m12 = 0;
                    }
                    if (klen * 256 + b == 114 || klen * 256 + b == 367) {
                    } else {
                        m13 = 0;
                    }
                    if (klen * 256 + b == 115 || klen * 256 + b == 377 || klen * 256 + b == 622 || klen * 256 + b == 867) {
                    } else {
                        m14 = 0;
                    }
                    if (klen * 256 + b == 97 || klen * 256 + b == 371 || klen * 256 + b == 633 || klen * 256 + b == 878 || klen * 256 + b == 1123) {
                    } else {
                        m15 = 0;
                    }
                    if (klen * 256 + b == 110 || klen * 256 + b == 367 || klen * 256 + b == 620 || klen * 256 + b == 865 || klen * 256 + b == 1146 || klen * 256 + b == 1401 || klen * 256 + b == 1652 || klen * 256 + b == 1897 || klen * 256 + b == 2157 || klen * 256 + b == 2405) {
                    } else {
                        m16 = 0;
                    }
                    if (klen * 256 + b == 110 || klen * 256 + b == 367 || klen * 256 + b == 621 || klen * 256 + b == 865 || klen * 256 + b == 1134 || klen * 256 + b == 1380) {
                    } else {
                        m17 = 0;
                    }
                    if (klen * 256 + b == 114 || klen * 256 + b == 375) {
                    } else {
                        m18 = 0;
                    }
                    klen = klen + 1;
                }
            } else {
                vlen = vlen + 1;
                if (vbad == 0) {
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
                    go = 1;
                    if (vph == 0) {
                        vph = 1;
                        if (b == '+') {
                            go = 0;
                        }
                    }
                    if (go == 1 && vph == 1) {
                        if (kid == 1) {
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
            }
        }
        i = i + 1;
    }
    o->fd = fd;
    o->fd_set = fd_set;
    o->rmode = rmode;
    o->rmode_set = rmode_set;
    o->uid = uid;
    o->uid_set = uid_set;
    o->gid = gid;
    o->gid_set = gid_set;
    o->mread = mread;
    o->dperm = dperm;
    o->aother = aother;
    o->nsub = nsub;
    o->nsrc = nsrc;
    return err;
}
