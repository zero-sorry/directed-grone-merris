#!/usr/bin/env python3
"""Assert the exact certificate counts reported in SUPPLEMENT_PART_II.md (Theorems 3 and 4, Section 9).

Usage:
  assert_certificate_counts.py --n {5|6} --engine2-json PATH [--engine1-log PATH]

Checks the JSON receipt written by `c0_engine_newton --json-out` against the expected constants
below. If an Engine I log (stdout of c0_engine_subset_dp) is given, also checks that Engine I reports
the same nonzero/zero/negative counts, coefficient range and per-bidegree (nonzero count, coefficient
sum) table as Engine II. Standard library only; writes no files.
"""

import json
import re
import sys
from math import comb

EXPECTED = {
    5: {
        "isomorphism_classes_by_q": [1, 5, 16, 61, 154, 379],
        "total_isomorphism_classes": 616,
        "total_monomials": comb(45, 6),            # 8,145,060
        "nonzero_monomials": 7_171_140,
        "zero_monomials": 973_920,
        "negative_monomials": 0,
        "min_positive_coeff": 1,
        "max_coeff": 36,
        "grand_sum": 20 ** 6,                      # 64,000,000
        "bidegree_nonzero": [138_280, 728_440, 1_654_660, 2_128_380, 1_654_660, 728_440, 138_280],
    },
    6: {
        "isomorphism_classes_by_q": [1, 5, 17, 76, 288, 1043, 3242, 8951, 21209, 43863],
        "total_isomorphism_classes": 78_695,
        "rep_evaluations": 524_084_825,
        "total_monomials": comb(69, 10),           # 340,032,449,328
        "nonzero_monomials": 332_499_425_805,
        "zero_monomials": 7_533_023_523,
        "negative_monomials": 0,
        "min_positive_coeff": 1,
        "max_coeff": 33_349,
        "grand_sum": 30 ** 10,                     # 590,490,000,000,000
        "bidegree_nonzero": [478_583_850, 4_124_637_660, 16_321_214_250, 39_421_727_520, 64_937_590_080,
                             76_655_134_440, 66_025_183_305, 41_189_403_060, 17_859_238_950, 4_858_966_320,
                             627_746_370],
    },
}


def fail(msg):
    print(f"ASSERTION FAILED: {msg}", file=sys.stderr)
    raise SystemExit(1)


def main(argv):
    args = dict(zip(argv[1::2], argv[2::2]))
    if "--n" not in args or "--engine2-json" not in args:
        print(__doc__, file=sys.stderr)
        return 2
    n = int(args["--n"])
    exp = EXPECTED[n]
    dim = (n - 1) * (n - 2) // 2
    rec = json.load(open(args["--engine2-json"], encoding="utf-8"))
    for key, val in exp.items():
        if key == "bidegree_nonzero":
            got = [row["nonzero"] for row in rec["bidegree_table"]]
        else:
            got = rec[key]
        if got != val:
            fail(f"n={n} Engine II {key}: got {got}, expected {val}")
    # exact bidegree sums C(D, p) * (n(n-3))^p * (2n)^(D-p) and minimum positive coefficient 1
    for row in rec["bidegree_table"]:
        p = row["deg_a"]
        want = comb(dim, p) * (n * (n - 3)) ** p * (2 * n) ** (dim - p)
        if row["sum"] != want or row["min_pos"] != 1:
            fail(f"n={n} bidegree {p}: sum {row['sum']} (expected {want}), min_pos {row['min_pos']}")
    print(f"  Engine II n={n}: {rec['nonzero_monomials']:,} nonzero, {rec['zero_monomials']:,} zero, "
          f"{rec['negative_monomials']} negative, range [{rec['min_positive_coeff']}, {rec['max_coeff']}], "
          f"{rec['total_isomorphism_classes']:,} classes, {dim + 1} bidegree sums exact: as expected")

    if "--engine1-log" in args:
        text = open(args["--engine1-log"], encoding="utf-8").read()
        m = re.search(r"^SUMMARY n=(\d+) nonzero=(\d+) zero=(\d+) negative=(\d+) min=(-?\d+) max=(-?\d+) "
                      r"checksums=(\w+)$", text, re.M)
        if not m:
            fail("Engine I summary line missing")
        e1 = dict(zip(["n", "nonzero", "zero", "negative", "min", "max"], map(int, m.groups()[:6])))
        if m.group(7) != "PASS":
            fail("Engine I checksums did not pass")
        pairs = [("n", n), ("nonzero", rec["nonzero_monomials"]), ("zero", rec["zero_monomials"]),
                 ("negative", 0), ("min", rec["min_positive_coeff"]), ("max", rec["max_coeff"])]
        for key, val in pairs:
            if e1[key] != val:
                fail(f"Engine I {key} = {e1[key]} disagrees with Engine II {val}")
        rows = re.findall(r"bidegree \(\s*(\d+),\s*(\d+)\): nonzero=\s*(\d+) min=(-?\d+) sum=(-?\d+)", text)
        if len(rows) != dim + 1:
            fail(f"Engine I bidegree table has {len(rows)} rows")
        for (p, _, nz, mn, sm), row in zip(rows, rec["bidegree_table"]):
            if (int(p), int(nz), int(mn), int(sm)) != (row["deg_a"], row["nonzero"], row["min_pos"], row["sum"]):
                fail(f"Engine I / Engine II bidegree {p} disagreement")
        print(f"  Engine I n={n}: identical nonzero/zero/negative counts, range and all {dim + 1} "
              f"per-bidegree (count, min, sum) entries as Engine II")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
