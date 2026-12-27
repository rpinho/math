#!/usr/bin/env python3
"""verify_b.py - independent verifier for the erdos_1227_w2 witness bundle.

Usage:  python3 -O verify_b.py manifest.json

Standard library only, integer arithmetic only. Every check raises an explicit
Rejection, so behaviour is identical with and without -O.

Methods (none of them enumerates the forbidden configurations directly):
  erdos_160  colour-pair unions: no 4-AP lies inside any union of <= 2 classes
  erdos_864  dense convolution array: at most one sum a+b (a <= b) is repeated
  erdos_357  convex prefix sums: all sorted segment sums are strictly increasing

Exit status: 0 on full pass, 1 on any failure.
"""

import ast
import hashlib
import json
import os
import re
import sys

BUNDLE = "erdos_1227_w2"
PROBLEMS = ["160", "864", "357"]

# Names of the two parameters that identify a witness, per problem.
PARAMS = {
    "erdos_160": ("k", "N"),
    "erdos_864": ("N", "size"),
    "erdos_357": ("k", "N"),
}

EXPECTED = (
    ("erdos_160", 9, 132),
    ("erdos_160", 10, 164),
    ("erdos_160", 11, 204),
    ("erdos_160", 12, 248),
    ("erdos_864", 200, 22),
    ("erdos_864", 300, 25),
    ("erdos_864", 500, 31),
    ("erdos_864", 1000, 42),
    ("erdos_357", 30, 89),
    ("erdos_357", 32, 100),
    ("erdos_357", 35, 119),
    ("erdos_357", 40, 166),
    ("erdos_357", 45, 224),
)

TOKEN_RE = re.compile(rb"^-?[0-9]+$")
SHA_RE = re.compile(r"^[0-9a-f]{64}$")
MAX_TOKEN_LEN = 18
MIN_NEGATIVE_CONTROLS = 15


class Rejection(Exception):
    """A failed check, tagged with a machine-comparable reason code."""

    def __init__(self, code, message):
        super().__init__(code + ": " + message)
        self.code = code


def require(condition, code, message):
    if not condition:
        raise Rejection(code, message)


def is_int(value):
    """True for real integers only (bool is excluded)."""
    return type(value) is int


# ---------------------------------------------------------------------------
# Integrity and parsing
# ---------------------------------------------------------------------------

def check_integrity(raw, want_bytes, want_sha):
    require(is_int(want_bytes) and want_bytes >= 0, "MANIFEST",
            "'bytes' must be a non-negative integer")
    require(isinstance(want_sha, str) and SHA_RE.fullmatch(want_sha) is not None,
            "MANIFEST", "'sha256' must be 64 lowercase hex digits")
    require(len(raw) == want_bytes, "BYTES",
            "byte count %d, manifest says %d" % (len(raw), want_bytes))
    got = hashlib.sha256(raw).hexdigest()
    require(got == want_sha, "SHA256",
            "digest %s, manifest says %s" % (got, want_sha))


def parse_tokens(raw):
    values = []
    for position, token in enumerate(raw.split()):
        require(TOKEN_RE.fullmatch(token) is not None, "TOKEN",
                "token %d is not a plain integer: %r" % (position, token[:40]))
        require(len(token) <= MAX_TOKEN_LEN, "TOKEN",
                "token %d is too long" % position)
        values.append(int(token))
    return values


# ---------------------------------------------------------------------------
# erdos_160: colour-pair union method
# ---------------------------------------------------------------------------

def verify_160(colors, k, n):
    require(len(colors) == n, "LENGTH",
            "%d entries, expected N=%d" % (len(colors), n))

    classes = [[] for _ in range(k)]
    for index, color in enumerate(colors):
        require(0 <= color < k, "COLOR",
                "index %d has color %d outside [0,%d)" % (index, color, k))
        classes[color].append(index)

    require(sum(len(c) for c in classes) == n, "PARTITION",
            "color classes do not partition the index set")

    unions = 0
    pairs = 0
    for c1 in range(k):
        for c2 in range(c1, k):
            union = sorted(classes[c1] + (classes[c2] if c2 != c1 else []))
            in_union = [False] * n
            for index in union:
                in_union[index] = True
            unions += 1
            for i, x in enumerate(union):
                for j in range(i + 1, len(union)):
                    y = union[j]
                    third = 2 * y - x
                    fourth = 3 * y - 2 * x
                    pairs += 1
                    if (third < n and fourth < n
                            and in_union[third] and in_union[fourth]):
                        raise Rejection(
                            "AP4",
                            "4-AP (%d,%d,%d,%d) inside colors {%d,%d}"
                            % (x, y, third, fourth, c1, c2))
    return "%d color unions, %d leading pairs, no 4-AP" % (unions, pairs)


# ---------------------------------------------------------------------------
# erdos_864: dense convolution array method
# ---------------------------------------------------------------------------

def repeated_sums(elements, n):
    """Return [(sum, multiplicity)] for sums with 2+ unordered representations."""
    ordered = sorted(elements)
    freq = [0] * (2 * n + 1)
    for i in range(len(ordered)):
        for j in range(i, len(ordered)):
            freq[ordered[i] + ordered[j]] += 1

    size = len(ordered)
    require(sum(freq) == size * (size + 1) // 2, "COUNT",
            "convolution total does not match the number of unordered pairs")
    return [(s, freq[s]) for s in range(2 * n + 1) if freq[s] > 1]


def verify_864(elements, n, size):
    require(len(elements) == size, "SIZE",
            "%d elements, expected size=%d" % (len(elements), size))

    seen = [False] * (n + 1)
    for a in elements:
        require(1 <= a <= n, "RANGE", "element %d outside [1,%d]" % (a, n))
        require(not seen[a], "DUPLICATE", "element %d is repeated" % a)
        seen[a] = True

    exceptions = repeated_sums(elements, n)
    require(len(exceptions) <= 1, "SUMS",
            "%d repeated sums, first ones (sum, multiplicity): %s"
            % (len(exceptions), exceptions[:4]))
    if exceptions:
        return "unique exception sum %d, multiplicity %d" % exceptions[0]
    return "no exception sum (all pair sums distinct)"


# ---------------------------------------------------------------------------
# erdos_357: convex prefix-sum sorted-difference method
# ---------------------------------------------------------------------------

def verify_357(sequence, k, n):
    require(len(sequence) == k, "LENGTH",
            "%d terms, expected k=%d" % (len(sequence), k))
    require(k >= 1, "LENGTH", "k must be positive")

    prefix = [0]
    for term in sequence:
        prefix.append(prefix[-1] + term)

    require(prefix[1] >= 1, "RANGE", "first term %d is below 1" % prefix[1])
    require(prefix[k] - prefix[k - 1] <= n, "RANGE",
            "last term %d exceeds N=%d" % (prefix[k] - prefix[k - 1], n))
    for i in range(1, k):
        require(prefix[i + 1] - prefix[i] > prefix[i] - prefix[i - 1], "CONVEX",
                "prefix sums are not strictly convex at i=%d" % i)

    diffs = [prefix[v] - prefix[u]
             for u in range(k) for v in range(u + 1, k + 1)]
    require(len(diffs) == k * (k + 1) // 2, "COUNT",
            "unexpected number of segment sums")
    diffs.sort()
    for t in range(len(diffs) - 1):
        require(diffs[t] < diffs[t + 1], "COLLISION",
                "two segments share the sum %d" % diffs[t])
    return "%d segment sums, all distinct" % len(diffs)


VERIFIERS = {
    "erdos_160": verify_160,
    "erdos_864": verify_864,
    "erdos_357": verify_357,
}


# ---------------------------------------------------------------------------
# Manifest
# ---------------------------------------------------------------------------

def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "MANIFEST", "duplicate JSON key %r" % key)
        result[key] = value
    return result


def load_manifest(raw):
    try:
        return json.loads(raw.decode("utf-8"),
                          object_pairs_hook=no_duplicate_keys)
    except (ValueError, RecursionError) as exc:
        raise Rejection("MANIFEST", "invalid JSON: %s" % exc) from exc


def check_manifest(manifest):
    """Validate structure and the exact witness set; return {key: entry}."""
    require(isinstance(manifest, dict), "MANIFEST", "top level is not an object")
    require(manifest.get("bundle") == BUNDLE, "MANIFEST",
            "bundle is %r, expected %r" % (manifest.get("bundle"), BUNDLE))
    require(manifest.get("problems") == PROBLEMS, "MANIFEST",
            "problems is %r, expected %r" % (manifest.get("problems"), PROBLEMS))
    witnesses = manifest.get("witnesses")
    require(isinstance(witnesses, list), "MANIFEST", "'witnesses' is not a list")

    table = {}
    paths = set()
    for position, entry in enumerate(witnesses):
        where = "witness entry %d" % position
        require(isinstance(entry, dict), "MANIFEST", where + " is not an object")
        problem = entry.get("problem")
        require(isinstance(problem, str) and problem in PARAMS, "MANIFEST",
                "%s has unknown problem %r" % (where, problem))
        first, second = (entry.get(name) for name in PARAMS[problem])
        require(is_int(first) and is_int(second), "MANIFEST",
                where + " has missing or non-integer parameters")
        path = entry.get("path")
        require(isinstance(path, str) and path != "" and "\0" not in path,
                "MANIFEST", where + " has an invalid path")

        key = (problem, first, second)
        require(key not in table, "WITNESS_SET", "duplicate witness %r" % (key,))
        require(path not in paths, "WITNESS_SET", "path %r is reused" % path)
        table[key] = entry
        paths.add(path)

    missing = [key for key in EXPECTED if key not in table]
    extra = [key for key in table if key not in EXPECTED]
    require(not missing and not extra, "WITNESS_SET",
            "missing %r, unexpected %r" % (missing, extra))
    require(len(table) == len(EXPECTED), "WITNESS_SET", "wrong witness count")
    return table


def read_witness(root, relative):
    require(not os.path.isabs(relative), "PATH",
            "absolute path not allowed: %r" % relative)
    root = os.path.realpath(root)
    full = os.path.realpath(os.path.join(root, relative))
    require(os.path.commonpath([root, full]) == root, "PATH",
            "path escapes the bundle directory: %r" % relative)
    require(os.path.isfile(full), "PATH", "not a regular file: %r" % relative)
    with open(full, "rb") as handle:
        return handle.read()


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

SAMPLE = b"1 2 4\n"
SAMPLE_SHA = hashlib.sha256(SAMPLE).hexdigest()


def synthetic_manifest():
    witnesses = []
    for position, (problem, first, second) in enumerate(EXPECTED):
        name_a, name_b = PARAMS[problem]
        witnesses.append({
            "problem": problem,
            "path": "witnesses/synthetic_%d.txt" % position,
            "bytes": len(SAMPLE),
            "sha256": SAMPLE_SHA,
            name_a: first,
            name_b: second,
        })
    return {"bundle": BUNDLE, "problems": list(PROBLEMS), "witnesses": witnesses}


def manifest_missing_entry():
    manifest = synthetic_manifest()
    manifest["witnesses"].pop()
    return check_manifest(manifest)


def manifest_duplicate_entry():
    manifest = synthetic_manifest()
    clone = dict(manifest["witnesses"][0])
    clone["path"] = "witnesses/clone.txt"
    manifest["witnesses"].append(clone)
    return check_manifest(manifest)


def manifest_altered_parameter():
    manifest = synthetic_manifest()
    manifest["witnesses"][0]["N"] += 1
    return check_manifest(manifest)


def tampered_sha():
    flipped = ("1" if SAMPLE_SHA[0] == "0" else "0") + SAMPLE_SHA[1:]
    return check_integrity(SAMPLE, len(SAMPLE), flipped)


def positive_controls():
    """Small valid instances; these show the verifiers do not reject everything."""
    return [
        ("160 valid 3-coloring",
         lambda: verify_160([0, 1, 2, 0, 1, 2, 0], 3, 7)),
        ("864 Sidon set",
         lambda: verify_864([1, 2, 5, 7], 7, 4)),
        ("864 one exception sum",
         lambda: verify_864([1, 2, 3], 3, 3)),
        ("357 valid sequence",
         lambda: verify_357([1, 2, 4], 3, 4)),
        ("integrity of intact bytes",
         lambda: check_integrity(SAMPLE, len(SAMPLE), SAMPLE_SHA)),
        ("complete manifest",
         lambda: check_manifest(synthetic_manifest())),
    ]


def negative_controls():
    """(name, required rejection code, callable that must be rejected)."""
    return [
        # erdos_160: the planted 4-AP sits at indices 0,2,4,6
        ("160 one-color 4-AP (AAAA)", "AP4",
         lambda: verify_160([0, 1, 0, 2, 0, 3, 0], 4, 7)),
        ("160 two-color 4-AP (ABAB)", "AP4",
         lambda: verify_160([0, 2, 1, 3, 0, 4, 1], 5, 7)),
        ("160 two-color 4-AP (AABB)", "AP4",
         lambda: verify_160([0, 2, 0, 3, 1, 4, 1], 5, 7)),
        ("160 two-color 4-AP (ABBA)", "AP4",
         lambda: verify_160([0, 2, 1, 3, 1, 4, 0], 5, 7)),
        ("160 two-color 4-AP (AAAB)", "AP4",
         lambda: verify_160([0, 2, 0, 3, 0, 4, 1], 5, 7)),
        ("160 color equal to k", "COLOR",
         lambda: verify_160([0, 1, 2, 0, 1, 2, 3], 3, 7)),
        ("160 negative color", "COLOR",
         lambda: verify_160([0, 1, 2, 0, 1, 2, -1], 3, 7)),
        ("160 wrong length", "LENGTH",
         lambda: verify_160([0, 1, 2, 0, 1, 2], 3, 7)),
        # erdos_864: the first case has exactly two repeated sums, 4 and 50
        ("864 two repeated sums", "SUMS",
         lambda: verify_864([1, 2, 3, 20, 25, 30], 30, 6)),
        ("864 duplicate element", "DUPLICATE",
         lambda: verify_864([1, 2, 2, 7], 7, 4)),
        ("864 element equal to 0", "RANGE",
         lambda: verify_864([0, 1, 5], 7, 3)),
        ("864 element equal to N+1", "RANGE",
         lambda: verify_864([1, 2, 8], 7, 3)),
        ("864 size mismatch", "SIZE",
         lambda: verify_864([1, 2, 5], 7, 4)),
        # erdos_357
        ("357 two segments with equal sum", "COLLISION",
         lambda: verify_357([1, 2, 3], 3, 3)),
        ("357 duplicate adjacent elements", "CONVEX",
         lambda: verify_357([1, 3, 3], 3, 3)),
        ("357 decreasing pair", "CONVEX",
         lambda: verify_357([2, 5, 4], 3, 5)),
        ("357 element above N", "RANGE",
         lambda: verify_357([1, 2, 5], 3, 4)),
        ("357 first element 0", "RANGE",
         lambda: verify_357([0, 1, 3], 3, 3)),
        ("357 wrong length", "LENGTH",
         lambda: verify_357([1, 2], 3, 4)),
        # manifest, integrity and parsing
        ("tampered SHA-256", "SHA256", tampered_sha),
        ("tampered byte count", "BYTES",
         lambda: check_integrity(SAMPLE, len(SAMPLE) + 1, SAMPLE_SHA)),
        ("tampered content, same length", "SHA256",
         lambda: check_integrity(b"1 2 5\n", len(SAMPLE), SAMPLE_SHA)),
        ("missing manifest entry", "WITNESS_SET", manifest_missing_entry),
        ("duplicate manifest entry", "WITNESS_SET", manifest_duplicate_entry),
        ("altered manifest parameter", "WITNESS_SET", manifest_altered_parameter),
        ("non-integer token", "TOKEN", lambda: parse_tokens(b"1 2.0 4")),
        ("plus-signed token", "TOKEN", lambda: parse_tokens(b"1 +2 4")),
    ]


def run_self_tests():
    """Run all controls; return the number of failures."""
    failures = 0

    for name, action in positive_controls():
        try:
            action()
        except Rejection as exc:
            failures += 1
            print("  FAIL positive control: %s (rejected: %s)" % (name, exc))
        else:
            print("  ok   accepted: %s" % name)

    if repeated_sums([1, 2, 3], 3) == [(4, 2)]:
        print("  ok   exception report: sum 4, multiplicity 2")
    else:
        failures += 1
        print("  FAIL exception sum or multiplicity reported incorrectly")

    controls = negative_controls()
    rejected = 0
    for name, code, action in controls:
        try:
            action()
        except Rejection as exc:
            if exc.code == code:
                rejected += 1
                print("  ok   rejected [%s]: %s" % (code, name))
            else:
                failures += 1
                print("  FAIL %s: rejected with %s, expected %s"
                      % (name, exc.code, code))
        else:
            failures += 1
            print("  FAIL negative control was accepted: %s" % name)

    if len(controls) < MIN_NEGATIVE_CONTROLS:
        failures += 1
        print("  FAIL only %d negative controls defined" % len(controls))
    print("  negative controls rejected: %d/%d" % (rejected, len(controls)))
    return failures


def check_own_source():
    """Return the number of failures found in this file's syntax tree."""
    with open(os.path.abspath(__file__), "rb") as handle:
        tree = ast.parse(handle.read())
    count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    print("  %s ast.Assert nodes in this file: %d"
          % ("ok  " if count == 0 else "FAIL", count))
    return 0 if count == 0 else 1


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def verify_bundle(manifest_path):
    """Verify every witness; return the number of failures."""
    with open(manifest_path, "rb") as handle:
        manifest = load_manifest(handle.read())
    table = check_manifest(manifest)
    print("  ok   manifest lists exactly the %d expected witnesses" % len(table))

    root = os.path.dirname(os.path.abspath(manifest_path))
    passed = 0
    for key in EXPECTED:
        problem, first, second = key
        name_a, name_b = PARAMS[problem]
        label = "%s %s=%d %s=%d" % (problem, name_a, first, name_b, second)
        entry = table[key]
        try:
            raw = read_witness(root, entry["path"])
            check_integrity(raw, entry.get("bytes"), entry.get("sha256"))
            report = VERIFIERS[problem](parse_tokens(raw), first, second)
        except (Rejection, OSError, ValueError) as exc:
            print("  FAIL %s: %s" % (label, exc))
        else:
            passed += 1
            print("  ok   %s: %s" % (label, report))
    print("  witnesses verified: %d/%d" % (passed, len(EXPECTED)))
    return len(EXPECTED) - passed


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 1

    failures = 0
    try:
        print("[1] source check")
        failures += check_own_source()
        print("[2] self-tests")
        failures += run_self_tests()
        print("[3] witness bundle")
        failures += verify_bundle(argv[1])
    except (Rejection, OSError, ValueError, SyntaxError) as exc:
        failures += 1
        print("  FAIL %s" % exc)

    if failures:
        print("RESULT: FAIL (%d failure(s))" % failures)
        return 1
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
