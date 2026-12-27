#!/usr/bin/env python3
"""
Verifier B (Adjacency-Codegree General-Graph Verifier) for Erdos #86: ex(Q_n, C_4).
- Requires Python >= 3.10 (for int.bit_count()).
- Completely independent implementation with zero shared code from Verifier A or the C++ solvers.
- Standard library only, zero assert statements (safe under python3 -O).
- Pure integer exact verification:
  1. Verifies manifest contains exactly the dimensions {10, 11, 12, 13} with no duplicates.
  2. Verifies exact file byte size and SHA-256 digest against manifest entries.
  3. Builds explicit adjacency sets for all 2^n vertices and checks (a ^ b).bit_count() == 1.
  4. Verifies general-graph C_4-freeness without assuming hypercube face geometry:
     for every vertex u and every unordered pair of distinct neighbors (v, w) of u,
     checks that adj[v] & adj[w] == {u}.
  5. Runs 14 adversarial negative controls (12 graph-level + 2 manifest/hash-level).
"""

import hashlib
import json
import sys

EXPECTED_DIM_SET = {10, 11, 12, 13}


def check_graph_codegree(dim, text_lines):
    """Return (passed: bool, num_edges: int, detail: str)."""
    if type(dim) is not int or dim < 2 or dim > 20:
        return False, 0, "bad dim"
    order = 1 << dim
    adj = [set() for _ in range(order)]
    edge_total = 0

    for idx, line in enumerate(text_lines, start=1):
        stripped = line.strip()
        if not stripped or stripped[0] == "#":
            continue
        toks = stripped.split()
        if len(toks) != 2:
            return False, 0, f"row {idx}: bad token count"
        try:
            a = int(toks[0])
            b = int(toks[1])
        except ValueError:
            return False, 0, f"row {idx}: parse error"
        if not (0 <= a < order and 0 <= b < order):
            return False, 0, f"row {idx}: out of bounds"
        if a >= b:
            return False, 0, f"row {idx}: requires a < b"
        if (a ^ b).bit_count() != 1:
            return False, 0, f"row {idx}: non-hypercube edge"
        if b in adj[a]:
            return False, 0, f"row {idx}: repeated edge"
        adj[a].add(b)
        adj[b].add(a)
        edge_total += 1

    if edge_total == 0:
        return False, 0, "zero edges"

    deg_sum = 0
    for u in range(order):
        deg_sum += len(adj[u])
    if deg_sum != 2 * edge_total:
        return False, edge_total, "degree sum mismatch"

    paths_checked = 0
    for u in range(order):
        nbrs = list(adj[u])
        d = len(nbrs)
        for i in range(d):
            v = nbrs[i]
            av = adj[v]
            for j in range(i + 1, d):
                w = nbrs[j]
                paths_checked += 1
                common = av.intersection(adj[w])
                if len(common) != 1 or u not in common:
                    return False, edge_total, f"4-cycle detected through {v}-{u}-{w}"

    return True, edge_total, f"OK ({edge_total} edges, {paths_checked} 2-paths checked, 0 C_4)"


def check_manifest_records(records, blob_lookup):
    """Independently check dimension coverage, byte counts, and SHA-256 hashes."""
    if not isinstance(records, list) or len(records) != len(EXPECTED_DIM_SET):
        return False, "manifest must contain exactly 4 witness records"
    dims = set()
    for rec in records:
        d = int(rec["n"])
        if d in dims:
            return False, f"repeated dimension {d}"
        dims.add(d)
    if dims != EXPECTED_DIM_SET:
        return False, f"dimension mismatch: got {sorted(dims)}"
    for rec in records:
        path = rec["path"]
        blob = blob_lookup[path]
        if len(blob) != int(rec["bytes"]):
            return False, f"size mismatch on {path}"
        if hashlib.sha256(blob).hexdigest() != rec["sha256"]:
            return False, f"digest mismatch on {path}"
    return True, "OK"


def run_negative_suite():
    """Run 14 negative controls; all must fail."""
    ok_base, _, _ = check_graph_codegree(3, ["0 1", "0 2", "0 4"])
    if not ok_base:
        return False, "valid star base failed"

    suite = [
        ("nc01_square", 3, ["0 1", "1 3", "2 3", "0 2"]),
        ("nc02_square_upper_face", 3, ["4 5", "5 7", "6 7", "4 6"]),
        ("nc03_dup", 3, ["0 1", "0 1"]),
        ("nc04_diag2", 3, ["0 3"]),
        ("nc05_diag3", 3, ["0 7"]),
        ("nc06_loop", 3, ["2 2"]),
        ("nc07_reversed", 3, ["2 0"]),
        ("nc08_oob_hi", 3, ["0 16"]),
        ("nc09_oob_lo", 3, ["-2 0"]),
        ("nc10_empty", 3, []),
        ("nc11_garbage", 3, ["foo bar"]),
        ("nc12_extra_col", 3, ["0 1 3"]),
    ]
    for label, d, rows in suite:
        passed, _, _ = check_graph_codegree(d, rows)
        if passed:
            return False, f"negative control {label} wrongly passed"

    # Negative control 13: incomplete manifest (missing Q_13)
    ok_inc, _ = check_manifest_records(
        [{"n": 10, "path": "a", "bytes": 4, "sha256": "x"}],
        {"a": b"0 1\n"},
    )
    if ok_inc:
        return False, "negative control nc13_incomplete_manifest wrongly passed"

    # Negative control 14: wrong SHA-256 digest
    blobs = {f"f{d}": b"0 1\n" for d in sorted(EXPECTED_DIM_SET)}
    recs = [{"n": d, "path": f"f{d}", "bytes": 4, "sha256": "deadbeef" * 8} for d in sorted(EXPECTED_DIM_SET)]
    ok_bad_sha, _ = check_manifest_records(recs, blobs)
    if ok_bad_sha:
        return False, "negative control nc14_bad_sha256 wrongly passed"

    return True, f"ALL {len(suite) + 2} negative controls correctly rejected"


def main():
    ok_nc, msg_nc = run_negative_suite()
    print(f"[VERIFIER B] Negative controls: {msg_nc}")
    if not ok_nc:
        sys.exit(1)

    if len(sys.argv) < 2:
        print("Usage: python3 -O verify_b.py <manifest.json>")
        sys.exit(1)

    with open(sys.argv[1], "r", encoding="utf-8") as fh:
        data = json.load(fh)

    records = data.get("witnesses")
    blobs = {}
    if isinstance(records, list):
        for rec in records:
            p = rec["path"]
            with open(p, "rb") as bf:
                blobs[p] = bf.read()

    ok_m, msg_m = check_manifest_records(records, blobs)
    if not ok_m:
        print(f"[VERIFIER B] FAIL manifest/hash check: {msg_m}")
        sys.exit(1)

    overall = True
    for item in records:
        d = int(item["n"])
        p = item["path"]
        exp_e = int(item["edges"])
        blob = blobs[p]
        digest = hashlib.sha256(blob).hexdigest()
        passed, cnt, info = check_graph_codegree(d, blob.decode("utf-8").splitlines())
        if not passed or cnt != exp_e:
            print(f"[VERIFIER B] FAIL Q_{d} ({p}): passed={passed} cnt={cnt} exp={exp_e} info={info}")
            overall = False
        else:
            print(f"[VERIFIER B] PASS Q_{d}: edges={cnt} sha256={digest[:16]}... ({info})")

    if not overall:
        sys.exit(1)
    print("[VERIFIER B] ALL WITNESSES VERIFIED PASS")


if __name__ == "__main__":
    main()
