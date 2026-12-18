#!/usr/bin/env python3
"""Assert the Engine III counts reported in SUPPLEMENT_PART_II.md (Section 9.3 validation and Section 11.3 n = 7 exploratory scan).

Usage: assert_engine3_counts.py CASE ENGINE3_LOG
  CASE is one of n5_full, n7_k2_q7, n7_k2_q8, n7_k3_q7, sample.
The log is the standard output of c0_engine_modular; its last line is the SUMMARY line.
Python standard library only; reads one file and writes nothing. Exit code 0 on success.
"""

import sys

sys.dont_write_bytecode = True

P1, P2 = 2 ** 62 - 57, 2 ** 62 - 87  # the two Engine III moduli (primality is checked in verify_all_n_and_obstructions.py [B])

EXPECTED = {
    # Theorem 3 certificate reproduced from scratch (all supports, weighted by orbit size)
    "n5_full": {
        "n": "5", "k": "2", "mode": "full", "classes": "616", "labelled": "60459",
        "weighted_monomials_all": "8145060", "weighted_nonzero": "7171140", "weighted_zero_all": "973920",
        "weighted_negative": "0", "rep_negative": "0", "min": "1", "max": "36",
        "weighted_bidegree_sums": "1000000,6000000,15000000,20000000,15000000,6000000,1000000",
    },
    # Section 11.3 n = 7 exploratory scan (per class representative, rank-box monomials with full support)
    "n7_k2_q7": {
        "n": "7", "k": "2", "mode": "sourcefree", "arcs": "7", "classes": "100", "labelled": "279936",
        "rep_monomials_box": "524104000", "rep_nonzero": "445096547", "rep_zero": "79007453",
        "rep_negative": "0", "weighted_negative": "0", "max": "37013760",
    },
    "n7_k2_q8": {
        "n": "7", "k": "2", "mode": "sourcefree", "arcs": "8", "classes": "1270", "labelled": "4898880",
        "rep_monomials_box": "12316175520", "rep_nonzero": "11186524660", "rep_zero": "1129650860",
        "rep_negative": "0", "weighted_negative": "0", "max": "57062880",
    },
    "n7_k3_q7": {
        "n": "7", "k": "3", "mode": "sourcefree", "arcs": "7", "classes": "100", "labelled": "279936",
        "rep_monomials_box": "16125247600", "rep_nonzero": "15278027650", "rep_zero": "847219950",
        "rep_negative": "0", "weighted_negative": "0", "max": "107601177600",
    },
    # random samples: heuristic evidence only; just no negative coefficient
    "sample": {"mode": "random", "rep_negative": "0", "weighted_negative": "0"},
}


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in EXPECTED:
        print(__doc__)
        return 2
    case, path = sys.argv[1], sys.argv[2]
    lines = [ln for ln in open(path, encoding="utf-8") if ln.startswith("SUMMARY ")]
    if len(lines) != 1:
        print(f"FAILED: expected exactly one SUMMARY line in {path}")
        return 1
    fields = dict(tok.split("=", 1) for tok in lines[0].split()[1:])
    bad = [(key, want, fields.get(key)) for key, want in EXPECTED[case].items() if fields.get(key) != want]
    if bad:
        for key, want, got in bad:
            print(f"FAILED: {case}: {key} = {got}, expected {want}")
        return 1
    # exact integer check of the CRT condition (the log2 value is printed for display only)
    limit = (P1 * P2) // 4
    try:
        crt_bound, crt_limit = int(fields["max_crt_bound"]), int(fields["crt_limit"])
    except (KeyError, ValueError):
        print(f"FAILED: {case}: SUMMARY line lacks an exact CRT bound")
        return 1
    if crt_limit != limit or not 0 < crt_bound < limit:
        print(f"FAILED: {case}: CRT bound {crt_bound} is not below floor(p1 p2 / 4) = {limit}")
        return 1
    bound = float(fields.get("max_log2_bound", "nan"))
    keys = ("classes", "weighted_monomials_all", "weighted_nonzero", "weighted_zero_all", "weighted_negative", "min", "max") \
        if case == "n5_full" else ("classes", "rep_monomials_box", "rep_nonzero", "rep_zero", "rep_negative", "max")
    shown = ", ".join(f"{k}={fields[k]}" for k in keys if k in fields)
    print(f"  Engine III {case}: {shown}, CRT bound {crt_bound} (~2^{bound:.1f}) < floor(p1 p2 / 4): matches SUPPLEMENT_PART_II.md")
    return 0


if __name__ == "__main__":
    sys.exit(main())
