#!/usr/bin/env python3
"""
Verifier A (Face-Enumeration Verifier) for Erdos #86: ex(Q_n, C_4).
- Standard library only, zero assert statements (safe under python3 -O).
- Pure integer exact verification:
  1. Validates manifest structure (requires exact dimensions {10, 11, 12, 13}, once each).
  2. Enforces exact file byte length and SHA-256 digest against manifest.json.
  3. Parses raw edge list `u v` (ignoring blank lines and `#` comments).
  4. Checks 0 <= u < v < 2^n, Hamming distance 1 (u^v is a power of 2), no duplicates.
  5. Exhaustively enumerates all C(n, 2) * 2^(n-2) 2-faces of Q_n and verifies no face has all 4 edges.
  6. Runs 14 adversarial negative controls (12 graph-level + 2 manifest/hash-level).
"""

import hashlib
import json
import sys

REQUIRED_DIMS = frozenset((10, 11, 12, 13))


def verify_witness_face_enum(n, lines):
    """Return (ok: bool, edge_count: int, reason: str)."""
    if not isinstance(n, int) or n < 2 or n > 20:
        return False, 0, "invalid dimension n"
    num_verts = 1 << n
    edges = set()
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) != 2:
            return False, 0, f"line {lineno}: expected 2 tokens"
        try:
            u = int(parts[0])
            v = int(parts[1])
        except ValueError:
            return False, 0, f"line {lineno}: non-integer token"
        if u < 0 or v < 0 or u >= num_verts or v >= num_verts:
            return False, 0, f"line {lineno}: vertex out of range"
        if u == v:
            return False, 0, f"line {lineno}: self-loop"
        if u > v:
            return False, 0, f"line {lineno}: unordered edge u > v"
        diff = u ^ v
        if diff == 0 or (diff & (diff - 1)) != 0:
            return False, 0, f"line {lineno}: not a Q_n edge (Hamming dist != 1)"
        key = (u, v)
        if key in edges:
            return False, 0, f"line {lineno}: duplicate edge"
        edges.add(key)

    if len(edges) == 0:
        return False, 0, "empty edge set"

    faces_checked = 0
    for i in range(n):
        bi = 1 << i
        for j in range(i + 1, n):
            bj = 1 << j
            mask = bi | bj
            for x in range(num_verts):
                if (x & mask) != 0:
                    continue
                faces_checked += 1
                xi = x | bi
                xj = x | bj
                xij = x | mask
                if ((x, xi) in edges and (x, xj) in edges and
                        (xi, xij) in edges and (xj, xij) in edges):
                    return False, len(edges), f"C_4 found on face ({x},{xi},{xij},{xj})"

    expected_faces = (n * (n - 1) // 2) * (1 << (n - 2))
    if faces_checked != expected_faces:
        return False, len(edges), "face count mismatch"
    return True, len(edges), f"OK ({len(edges)} edges, {faces_checked} faces checked, 0 C_4)"


def validate_manifest_and_hash(manifest_obj, raw_map=None):
    """Validate manifest dimension set and SHA-256/byte integrity."""
    entries = manifest_obj.get("witnesses")
    if not isinstance(entries, list) or len(entries) == 0:
        return False, "manifest witnesses list is empty or missing"
    seen_dims = []
    for entry in entries:
        n = int(entry["n"])
        seen_dims.append(n)
    if len(seen_dims) != len(set(seen_dims)):
        return False, "duplicate dimension in manifest"
    if frozenset(seen_dims) != REQUIRED_DIMS:
        return False, f"manifest dimensions {sorted(seen_dims)} != required {sorted(REQUIRED_DIMS)}"
    if raw_map is not None:
        for entry in entries:
            p = entry["path"]
            raw = raw_map[p]
            if len(raw) != int(entry["bytes"]):
                return False, f"byte length mismatch for {p}"
            sha = hashlib.sha256(raw).hexdigest()
            if sha != entry["sha256"]:
                return False, f"SHA-256 mismatch for {p}"
    return True, "manifest and hashes valid"


def run_negative_controls():
    """Run 14 negative controls; every single one MUST be rejected."""
    base = ["0 1", "1 3", "2 3"]
    ok0, _, _ = verify_witness_face_enum(3, base)
    if not ok0:
        return False, "base control unexpectedly failed"

    graph_cases = [
        ("neg01_c4_cycle", 3, ["0 1", "0 2", "1 3", "2 3"]),
        ("neg02_duplicate_edge", 3, ["0 1", "0 1", "1 3"]),
        ("neg03_hamming_dist_2", 3, ["0 3", "1 3"]),
        ("neg04_hamming_dist_3", 3, ["0 7"]),
        ("neg05_self_loop", 3, ["0 0", "0 1"]),
        ("neg06_vertex_oob_high", 3, ["0 1", "0 8"]),
        ("neg07_vertex_oob_neg", 3, ["-1 0"]),
        ("neg08_unordered_edge", 3, ["1 0", "1 3"]),
        ("neg09_empty_file", 3, ["# comment only", "   "]),
        ("neg10_malformed_3tokens", 3, ["0 1 2"]),
        ("neg11_non_integer", 3, ["0 x"]),
        ("neg12_c4_in_q4", 4, ["0 1", "0 8", "1 9", "8 9", "2 3"]),
    ]
    for name, dim, lines in graph_cases:
        ok, _, _ = verify_witness_face_enum(dim, lines)
        if ok:
            return False, f"negative control {name} was falsely accepted!"

    # Negative control 13: empty manifest
    ok_empty, _ = validate_manifest_and_hash({"witnesses": []})
    if ok_empty:
        return False, "negative control neg13_empty_manifest was falsely accepted!"

    # Negative control 14: SHA-256 mismatch
    fake_raw = {f"w{d}": b"0 1\n" for d in sorted(REQUIRED_DIMS)}
    bad_manifest = {
        "witnesses": [
            {"n": d, "path": f"w{d}", "bytes": 4, "sha256": "0" * 64}
            for d in sorted(REQUIRED_DIMS)
        ]
    }
    ok_hash, _ = validate_manifest_and_hash(bad_manifest, fake_raw)
    if ok_hash:
        return False, "negative control neg14_sha256_mismatch was falsely accepted!"

    return True, f"ALL {len(graph_cases) + 2} negative controls correctly rejected"


def main():
    nc_ok, nc_msg = run_negative_controls()
    print(f"[VERIFIER A] Negative controls: {nc_msg}")
    if not nc_ok:
        sys.exit(1)

    if len(sys.argv) < 2:
        print("Usage: python3 -O verify_a.py <manifest.json>")
        sys.exit(1)

    with open(sys.argv[1], "r", encoding="utf-8") as fh:
        manifest = json.load(fh)

    raw_map = {}
    for entry in manifest.get("witnesses", []):
        p = entry["path"]
        with open(p, "rb") as bf:
            raw_map[p] = bf.read()

    m_ok, m_msg = validate_manifest_and_hash(manifest, raw_map)
    if not m_ok:
        print(f"[VERIFIER A] FAIL manifest/hash check: {m_msg}")
        sys.exit(1)

    all_ok = True
    for entry in manifest["witnesses"]:
        n = int(entry["n"])
        path = entry["path"]
        expected_edges = int(entry["edges"])
        raw_bytes = raw_map[path]
        sha = hashlib.sha256(raw_bytes).hexdigest()
        lines = raw_bytes.decode("utf-8").splitlines()
        ok, cnt, msg = verify_witness_face_enum(n, lines)
        if not ok or cnt != expected_edges:
            print(f"[VERIFIER A] FAIL Q_{n} ({path}): ok={ok} cnt={cnt} expected={expected_edges} msg={msg}")
            all_ok = False
        else:
            print(f"[VERIFIER A] PASS Q_{n}: edges={cnt} sha256={sha[:16]}... ({msg})")

    if not all_ok:
        sys.exit(1)
    print("[VERIFIER A] ALL WITNESSES VERIFIED PASS")


if __name__ == "__main__":
    main()
