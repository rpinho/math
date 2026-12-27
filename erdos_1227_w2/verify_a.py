#!/usr/bin/env python3
"""Standalone verifier for the erdos_1227_w2 witness bundle.

Usage: python3 -O verify_a.py manifest.json

Standard library only, pure integer arithmetic, direct enumeration.
Every check is an explicit branch that raises, so behaviour is identical
with and without -O. Exit code 0 means everything passed, 1 means failure.

Properties checked:
  erdos_160  colouring c of N points with k colours in which every 4-term
             arithmetic progression receives at least 3 distinct colours
  erdos_864  size-element subset of {1..N} in which at most one integer has
             more than one representation A[i] + A[j] with i <= j
  erdos_357  k-element increasing sequence in {1..N} whose k*(k+1)/2
             consecutive-segment sums are pairwise distinct
"""

import hashlib
import json
import re
import sys
from pathlib import Path, PurePosixPath

BUNDLE = "erdos_1227_w2"
PROBLEMS = ("160", "864", "357")

# Manifest parameter names, in the order the verifier functions take them.
PARAMS = {
    "erdos_160": ("k", "N"),
    "erdos_864": ("N", "size"),
    "erdos_357": ("k", "N"),
}

EXPECTED = (
    ("erdos_160", (9, 132)),
    ("erdos_160", (10, 164)),
    ("erdos_160", (11, 204)),
    ("erdos_160", (12, 248)),
    ("erdos_864", (200, 22)),
    ("erdos_864", (300, 25)),
    ("erdos_864", (500, 31)),
    ("erdos_864", (1000, 42)),
    ("erdos_357", (30, 89)),
    ("erdos_357", (32, 100)),
    ("erdos_357", (35, 119)),
    ("erdos_357", (40, 166)),
    ("erdos_357", (45, 224)),
)

MIN_NEGATIVE_CONTROLS = 15

# ASCII digits only. The length cap is far above any legal value here.
TOKEN_RE = re.compile(rb"-?[0-9]{1,18}")
SHA256_RE = re.compile(r"[0-9a-f]{64}")


class Rejected(ValueError):
    """A failed check. The code lets controls confirm the reason."""

    def __init__(self, code, message):
        super().__init__(f"[{code}] {message}")
        self.code = code


def label(problem, params):
    names = PARAMS[problem]
    return f"{problem}(" + ", ".join(
        f"{name}={value}" for name, value in zip(names, params)
    ) + ")"


# ---------------------------------------------------------------------------
# Parsing and integrity
# ---------------------------------------------------------------------------

def parse_integers(data):
    """Parse bytes strictly as whitespace-separated base-10 integers."""
    tokens = data.split()
    if not tokens:
        raise Rejected("empty", "witness contains no integers")
    values = []
    for position, token in enumerate(tokens):
        if TOKEN_RE.fullmatch(token) is None:
            raise Rejected(
                "token",
                f"token {position} is not a base-10 integer: {token[:40]!r}",
            )
        values.append(int(token.decode("ascii"), 10))
    return values


def check_integrity(data, expected_bytes, expected_sha256):
    if len(data) != expected_bytes:
        raise Rejected(
            "bytes", f"byte length {len(data)}, manifest says {expected_bytes}"
        )
    digest = hashlib.sha256(data).hexdigest()
    if digest != expected_sha256:
        raise Rejected(
            "sha256", f"digest {digest}, manifest says {expected_sha256}"
        )


# ---------------------------------------------------------------------------
# Mathematical verification by direct enumeration
# ---------------------------------------------------------------------------

def verify_160(c, k, N):
    if len(c) != N:
        raise Rejected("length", f"expected {N} colours, found {len(c)}")
    for i, colour in enumerate(c):
        if not 0 <= colour < k:
            raise Rejected(
                "range", f"c[{i}] = {colour} is outside 0..{k - 1}"
            )
    checked = 0
    for a in range(N):
        d = 1
        while a + 3 * d < N:
            colours = {c[a], c[a + d], c[a + 2 * d], c[a + 3 * d]}
            if len(colours) < 3:
                raise Rejected(
                    "ap",
                    f"4-AP a={a}, d={d} has only {len(colours)} colour(s)",
                )
            checked += 1
            d += 1
    return f"{checked} 4-APs, each with >= 3 colours"


def check_increasing(A, size, N):
    """Check length, then strict increase, then containment in 1..N."""
    if len(A) != size:
        raise Rejected("length", f"expected {size} elements, found {len(A)}")
    for i in range(1, len(A)):
        if A[i - 1] >= A[i]:
            raise Rejected(
                "order",
                f"not strictly increasing at index {i}: {A[i - 1]}, {A[i]}",
            )
    for i, value in enumerate(A):
        if not 1 <= value <= N:
            raise Rejected("range", f"A[{i}] = {value} is outside 1..{N}")


def verify_864(A, N, size):
    check_increasing(A, size, N)
    counts = {}
    for i in range(size):
        for j in range(i, size):
            total = A[i] + A[j]
            counts[total] = counts.get(total, 0) + 1
    repeated = sorted(s for s, count in counts.items() if count > 1)
    if len(repeated) > 1:
        raise Rejected(
            "sums",
            f"{len(repeated)} distinct repeated sums, first two: "
            f"{repeated[0]}, {repeated[1]}",
        )
    pairs = sum(counts.values())
    if repeated:
        s = repeated[0]
        return f"{pairs} pair sums, one repeated: {s} (x{counts[s]})"
    return f"{pairs} pair sums, none repeated"


def verify_357(A, k, N):
    check_increasing(A, k, N)
    seen = {}
    for u in range(k):
        for v in range(u, k):
            total = sum(A[u:v + 1])
            if total in seen:
                raise Rejected(
                    "sums",
                    f"segments {seen[total]} and {(u, v)} both sum to {total}",
                )
            seen[total] = (u, v)
    required = k * (k + 1) // 2
    if len(seen) != required:
        raise Rejected(
            "sums", f"{len(seen)} distinct sums, expected {required}"
        )
    return f"{required} segment sums, all distinct"


VERIFIERS = {
    "erdos_160": verify_160,
    "erdos_864": verify_864,
    "erdos_357": verify_357,
}


def verify_payload(problem, params, data, expected_bytes, expected_sha256):
    """Full pipeline for one witness: integrity, parsing, mathematics."""
    check_integrity(data, expected_bytes, expected_sha256)
    return VERIFIERS[problem](parse_integers(data), *params)


# ---------------------------------------------------------------------------
# Manifest handling
# ---------------------------------------------------------------------------

def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise Rejected("json", f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def reject_constant(name):
    raise Rejected("json", f"non-finite JSON constant {name}")


def parse_manifest(data):
    try:
        return json.loads(
            data.decode("utf-8"),
            object_pairs_hook=reject_duplicate_keys,
            parse_constant=reject_constant,
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise Rejected("json", f"manifest is not valid JSON: {exc}") from exc


def require_int(entry, key, where):
    value = entry.get(key)
    # type() rather than isinstance(), so JSON true/false is refused.
    if type(value) is not int:
        raise Rejected("schema", f"{where}: {key!r} must be an integer")
    return value


def require_path(entry, where):
    value = entry.get("path")
    if not isinstance(value, str) or not value:
        raise Rejected("schema", f"{where}: 'path' must be a non-empty string")
    pure = PurePosixPath(value)
    if (
        pure.is_absolute()
        or ".." in pure.parts
        or "\\" in value
        or "\0" in value
    ):
        raise Rejected("path", f"{where}: unsafe path {value!r}")
    return str(pure)


def validate_manifest(manifest):
    """Return {(problem, params): (path, bytes, sha256)} for the exact set."""
    if not isinstance(manifest, dict):
        raise Rejected("schema", "manifest must be a JSON object")
    if manifest.get("bundle") != BUNDLE:
        raise Rejected("schema", f"bundle must be {BUNDLE!r}")
    problems = manifest.get("problems")
    if (
        not isinstance(problems, list)
        or not all(isinstance(p, str) for p in problems)
        or sorted(problems) != sorted(PROBLEMS)
    ):
        raise Rejected("schema", f"problems must be exactly {list(PROBLEMS)}")
    witnesses = manifest.get("witnesses")
    if not isinstance(witnesses, list):
        raise Rejected("schema", "witnesses must be a list")

    expected = set(EXPECTED)
    entries = {}
    paths = set()
    for index, entry in enumerate(witnesses):
        where = f"witnesses[{index}]"
        if not isinstance(entry, dict):
            raise Rejected("schema", f"{where} must be a JSON object")
        problem = entry.get("problem")
        if not isinstance(problem, str) or problem not in PARAMS:
            raise Rejected("schema", f"{where}: unknown problem {problem!r}")
        params = tuple(
            require_int(entry, name, where) for name in PARAMS[problem]
        )
        key = (problem, params)
        if key not in expected:
            raise Rejected(
                "unexpected", f"{where}: unexpected {label(problem, params)}"
            )
        if key in entries:
            raise Rejected(
                "duplicate", f"{where}: duplicate {label(problem, params)}"
            )
        path = require_path(entry, where)
        if path in paths:
            raise Rejected("duplicate", f"{where}: path {path!r} is reused")
        size = require_int(entry, "bytes", where)
        if size <= 0:
            raise Rejected("schema", f"{where}: 'bytes' must be positive")
        digest = entry.get("sha256")
        if not isinstance(digest, str) or SHA256_RE.fullmatch(digest) is None:
            raise Rejected(
                "schema", f"{where}: 'sha256' must be 64 lowercase hex digits"
            )
        paths.add(path)
        entries[key] = (path, size, digest)

    missing = [key for key in EXPECTED if key not in entries]
    if missing:
        raise Rejected(
            "missing",
            "missing witnesses: " + ", ".join(label(*key) for key in missing),
        )
    return entries


def read_witness(base, relative):
    target = (base / relative).resolve()
    if not target.is_relative_to(base):
        raise Rejected("path", f"{relative!r} leaves the manifest directory")
    if not target.is_file():
        raise Rejected("path", f"{relative!r} is not a regular file")
    return target.read_bytes()


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------

def sample_manifest():
    """A well-formed in-memory manifest that the manifest controls mutate."""
    witnesses = []
    for index, (problem, params) in enumerate(EXPECTED):
        entry = {
            "problem": problem,
            "path": f"witnesses/sample_{index}.txt",
            "bytes": 1,
            "sha256": "0" * 64,
        }
        entry.update(zip(PARAMS[problem], params))
        witnesses.append(entry)
    return {
        "bundle": BUNDLE,
        "problems": list(PROBLEMS),
        "witnesses": witnesses,
    }


def run_positive_controls():
    """Small valid inputs must pass, so the rejections below mean something."""
    data = b"0 1 2 0\n"
    digest = hashlib.sha256(data).hexdigest()
    controls = (
        ("#160 valid colouring", verify_160, ([0, 1, 2, 3, 0], 4, 5)),
        ("#864 no repeated sum", verify_864, ([1, 2, 5, 10], 10, 4)),
        ("#864 one repeated sum", verify_864, ([1, 2, 3], 3, 3)),
        ("#357 distinct segment sums", verify_357, ([1, 2, 4], 3, 4)),
        ("full pipeline", verify_payload,
         ("erdos_160", (3, 4), data, len(data), digest)),
        ("complete manifest", validate_manifest, (sample_manifest(),)),
    )
    for name, function, args in controls:
        try:
            function(*args)
        except ValueError as exc:
            raise Rejected(
                "control", f"positive control {name!r} was rejected: {exc}"
            ) from exc
    return [name for name, _, _ in controls]


def run_negative_controls():
    """Every bad input must be rejected, and for the intended reason."""
    data = b"0 1 2 0\n"
    digest = hashlib.sha256(data).hexdigest()
    bad_digest = ("1" if digest[0] == "0" else "0") + digest[1:]

    missing = sample_manifest()
    missing["witnesses"].pop()

    duplicated = sample_manifest()
    duplicated["witnesses"].append(
        dict(duplicated["witnesses"][0], path="witnesses/other.txt")
    )

    altered = sample_manifest()
    altered["witnesses"][0]["N"] += 1

    traversal = sample_manifest()
    traversal["witnesses"][0]["path"] = "../outside.txt"

    controls = (
        # Problem 160
        ("#160 monochromatic 4-AP", "ap",
         verify_160, ([0, 0, 0, 0], 3, 4)),
        ("#160 2-coloured 4-AP", "ap",
         verify_160, ([0, 1, 0, 1], 3, 4)),
        ("#160 2-coloured 4-AP only at d=2", "ap",
         verify_160, ([0, 1, 0, 2, 1, 3, 1], 4, 7)),
        ("#160 colour -1", "range",
         verify_160, ([0, 1, 2, -1], 3, 4)),
        ("#160 colour k", "range",
         verify_160, ([0, 1, 2, 3], 3, 4)),
        ("#160 wrong length", "length",
         verify_160, ([0, 1, 2], 3, 4)),
        # Parsing
        ("parse non-integer token", "token",
         parse_integers, (b"0 1 x 2\n",)),
        ("parse float token", "token",
         parse_integers, (b"0 1.0 2\n",)),
        ("parse underscore token", "token",
         parse_integers, (b"0 1_0 2\n",)),
        ("parse empty file", "empty",
         parse_integers, (b"",)),
        ("parse whitespace-only file", "empty",
         parse_integers, (b" \n\t\n",)),
        # Problem 864
        ("#864 two distinct repeated sums", "sums",
         verify_864, ([1, 2, 3, 5], 5, 4)),
        ("#864 duplicate element", "order",
         verify_864, ([1, 2, 2, 5], 5, 4)),
        ("#864 element 0", "range",
         verify_864, ([0, 1, 5], 5, 3)),
        ("#864 element > N", "range",
         verify_864, ([1, 2, 11], 10, 3)),
        ("#864 unsorted sequence", "order",
         verify_864, ([1, 5, 2], 5, 3)),
        ("#864 wrong size", "length",
         verify_864, ([1, 2, 5], 5, 4)),
        # Problem 357
        ("#357 colliding consecutive sums", "sums",
         verify_357, ([1, 2, 3], 3, 3)),
        ("#357 equal adjacent elements", "order",
         verify_357, ([2, 2, 5], 3, 5)),
        ("#357 out of order", "order",
         verify_357, ([1, 4, 2], 3, 5)),
        ("#357 element > N", "range",
         verify_357, ([1, 2, 4], 3, 3)),
        ("#357 element 0", "range",
         verify_357, ([0, 1, 3], 3, 3)),
        ("#357 wrong length", "length",
         verify_357, ([1, 2, 4], 4, 4)),
        # Integrity and manifest
        ("integrity corrupted SHA-256", "sha256",
         verify_payload, ("erdos_160", (3, 4), data, len(data), bad_digest)),
        ("integrity wrong byte count", "bytes",
         verify_payload, ("erdos_160", (3, 4), data, len(data) + 1, digest)),
        ("manifest missing witness", "missing",
         validate_manifest, (missing,)),
        ("manifest duplicate witness", "duplicate",
         validate_manifest, (duplicated,)),
        ("manifest altered parameter", "unexpected",
         validate_manifest, (altered,)),
        ("manifest path traversal", "path",
         validate_manifest, (traversal,)),
        ("manifest duplicate JSON key", "json",
         parse_manifest, (b'{"bundle": "a", "bundle": "b"}',)),
    )
    if len(controls) < MIN_NEGATIVE_CONTROLS:
        raise Rejected("control", "too few negative controls")

    passed = []
    for name, code, function, args in controls:
        try:
            function(*args)
        except Rejected as exc:
            if exc.code != code:
                raise Rejected(
                    "control",
                    f"negative control {name!r} was rejected for the wrong "
                    f"reason: wanted [{code}], got {exc}",
                ) from exc
            passed.append((name, code))
        else:
            raise Rejected(
                "control", f"negative control {name!r} was accepted"
            )
    return passed


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def run(manifest_argument):
    positives = run_positive_controls()
    negatives = run_negative_controls()

    print(f"Positive controls: {len(positives)}/{len(positives)} accepted")
    print(f"Negative controls: {len(negatives)}/{len(negatives)} rejected")
    for name, code in negatives:
        print(f"  ok  {name} [{code}]")

    manifest_path = Path(manifest_argument).resolve()
    entries = validate_manifest(parse_manifest(manifest_path.read_bytes()))
    base = manifest_path.parent

    print(f"Witnesses ({BUNDLE}):")
    verified = 0
    for problem, params in EXPECTED:
        path, size, digest = entries[(problem, params)]
        name = label(problem, params)
        try:
            detail = verify_payload(
                problem, params, read_witness(base, path), size, digest
            )
        except Rejected as exc:
            raise Rejected(exc.code, f"{name} at {path}: {exc}") from exc
        verified += 1
        print(f"  ok  {name:<26} sha256={digest[:12]}  {detail}")

    if verified != len(EXPECTED):
        raise Rejected(
            "missing", f"verified {verified} of {len(EXPECTED)} witnesses"
        )
    print(
        f"PASS: {verified}/{len(EXPECTED)} witnesses verified, "
        f"{len(negatives)}/{len(negatives)} negative controls rejected"
    )


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 1
    try:
        run(argv[1])
    except (ValueError, OSError, RuntimeError) as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
