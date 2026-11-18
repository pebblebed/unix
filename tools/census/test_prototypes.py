# Copyright 2026 Pebblebed Management Company, LLC.
"""Regression for the C declarations used by the instruction census."""

from pathlib import Path
import runpy
import tempfile
import unittest


class PrototypeTest(unittest.TestCase):
    def test_declarations_supply_the_names(self):
        census = runpy.run_path(str(Path(__file__).resolve().parents[1] / "census.py"))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "calls.c").write_text("""
void emit(void) {
    record_put(tot + i, k);
    __atomic_fetch_sub(&s->refs, 1, order);
    fn(f);
}
void record_put(unsigned offset, unsigned count) {}
static int fallback(int local) { return local; }
""")
            (root / "prims.h").write_text("""
/* void comment(int bogus); */
#define MACRO(x) x
static void (*handler)(int arg);
int conflicting(int one);
int unnamed(const struct item *);
int unnamed_array(size_t [4]);
int unnamed_callback(void (*)(int (*nested)(int)));
int old_style();
void record_put(unsigned off, unsigned k);
void declared(void (*cb)(int, int),
              const char *fmt, ...) __attribute__((format(printf, 2, 3)));
""")
            (root / "other.h").write_text("int conflicting(int two);")
            (root / "test").mkdir()
            (root / "test" / "fixture.h").write_text("void only_in_test(int arg);")
            table = census["c_prototypes"](root)
            for name, params in {
                "record_put": ["off", "k"], "fallback": ["local"],
                "declared": ["cb", "fmt", "..."], "__atomic_fetch_sub": None,
                "fn": None, "comment": None, "MACRO": None, "only_in_test": None,
                "void": None, "handler": None, "conflicting": None,
                "unnamed": None, "unnamed_array": None, "unnamed_callback": None,
                "old_style": None,
            }.items():
                with self.subTest(name=name):
                    self.assertEqual(table.get(name), params)


if __name__ == "__main__":
    unittest.main()
