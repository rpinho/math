#!/usr/bin/env python3
"""verify_b.py - independent Method B verifier for packet erdos_1227_w3.

Usage:  python3 -O verify_b.py manifest.json
Exit:   0 = everything passed, 1 = any check failed, 2 = bad command line.

Manifest format accepted (anything else is rejected):
  * Top level: a list of entries, or an object holding that list under exactly
    one of "witnesses", "entries" or "files".
  * Per entry (JSON null counts as absent; aliases that disagree are rejected):
      id      : "id" (or "name" when "id" is absent)
      problem : "problem", an integer
      N       : "N" or "n"
      #773/425: "size" and/or "k", each equal to the set size;
                "bound" is optional and, if present, must equal the set size
      #176    : "k" and "bound" are required;
                "size" is optional and, if present, must equal N
      path    : "path", "file" or "filename", relative to the manifest directory
      length  : "bytes", "byte_length" or "size_bytes"
      digest  : "sha256", 64 lowercase hex digits
  * Any other entry field is reported as unverified and is not relied upon.

Witness file format:
  * #773/#425: decimal integers separated by ASCII whitespace, or by commas.
  * #176: one line of '+' and '-', with at most one trailing newline.

Method B uses sorted differences and sums (#773), a dense product table (#425)
and prefix sums per residue class (#176). All arithmetic is on integers.
"""

import hashlib
import json
import pathlib
import sys

PACKET = "erdos_1227_w3"

# (id, problem, N, size)
SET_CATALOG = (
    ("e773_n100_k42", 773, 100, 42),
    ("e773_n150_k56", 773, 150, 56),
    ("e773_n200_k68", 773, 200, 68),
    ("e773_n300_k90", 773, 300, 90),
    ("e773_n500_k126", 773, 500, 126),
    ("e425_n100_k44", 425, 100, 44),
    ("e425_n150_k61", 425, 150, 61),
    ("e425_n200_k78", 425, 200, 78),
    ("e425_n300_k106", 425, 300, 106),
    ("e425_n500_k158", 425, 500, 158),
)

# (id, problem, k, N, bound)
COLORING_CATALOG = (
    ("e176_k19_n343", 176, 19, 343, 344),
    ("e176_k21_n144", 176, 21, 144, 145),
    ("e176_k23_n507", 176, 23, 507, 508),
    ("e176_k25_n218", 176, 25, 218, 219),
    ("e176_k29_n813", 176, 29, 813, 814),
)

EXPECTED_WITNESSES = 15
MIN_NEGATIVE_CONTROLS = 21
EXPECTED_POSITIVE_CONTROLS = 3

LIST_KEYS = ("witnesses", "entries", "files")
N_KEYS = ("N", "n")
PATH_KEYS = ("path", "file", "filename")
LENGTH_KEYS = ("bytes", "byte_length", "size_bytes")
KNOWN_KEYS = frozenset(
    ("id", "name", "problem", "size", "k", "bound", "sha256")
    + N_KEYS + PATH_KEYS + LENGTH_KEYS
)


def build_catalog():
    """Return {id: spec}, where spec holds problem, N, k, size and bound."""
    catalog = {}
    for wid, problem, n, size in SET_CATALOG:
        catalog[wid] = {"id": wid, "problem": problem, "N": n,
                        "k": None, "size": size, "bound": None}
    for wid, problem, k, n, bound in COLORING_CATALOG:
        catalog[wid] = {"id": wid, "problem": problem, "N": n,
                        "k": k, "size": None, "bound": bound}
    if len(catalog) != EXPECTED_WITNESSES:
        raise RuntimeError("internal catalog does not hold 15 distinct ids")
    return catalog


# --------------------------------------------------------------------------
# Raw bytes and parsing
# --------------------------------------------------------------------------

def check_raw_bytes(raw, expected_length, expected_sha256):
    if len(raw) != expected_length:
        raise RuntimeError(
            f"byte length mismatch: file has {len(raw)}, "
            f"manifest says {expected_length}")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != expected_sha256:
        raise RuntimeError(
            f"SHA-256 mismatch: file has {digest}, "
            f"manifest says {expected_sha256}")


def parse_integer_set(raw, n, size):
    """Parse exactly `size` strictly increasing integers in [1, n]."""
    for byte in raw:
        if byte not in b"0123456789 \t\r\n,":
            raise RuntimeError(f"illegal byte {byte} in integer witness")
    if b"," in raw:
        tokens = [token.strip() for token in raw.split(b",")]
    else:
        tokens = raw.split()

    max_digits = len(str(n))
    values = []
    previous = None
    for token in tokens:
        if not token.isdigit():
            raise RuntimeError(f"malformed integer token {token[:40]!r}")
        if len(token) > 1 and token.startswith(b"0"):
            raise RuntimeError(f"non-canonical integer {token[:40]!r}")
        if len(token) > max_digits:
            raise RuntimeError(f"integer outside [1, {n}]: {token[:40]!r}")
        value = int(token)
        if value < 1 or value > n:
            raise RuntimeError(f"integer outside [1, {n}]: {value}")
        if previous is not None and value <= previous:
            raise RuntimeError(
                f"not strictly increasing: {previous} then {value}")
        values.append(value)
        previous = value

    if len(values) != size:
        raise RuntimeError(
            f"element count mismatch: found {len(values)}, expected {size}")
    return values


# --------------------------------------------------------------------------
# Problem 773: Sidon subset of squares
# --------------------------------------------------------------------------

def require_strictly_increasing(ordered, label):
    """Require positive, pairwise distinct values in a sorted list."""
    previous = 0
    for value in ordered:
        if value <= previous:
            raise RuntimeError(f"Sidon violation: repeated {label} {value}")
        previous = value


def check_square_differences(squares):
    size = len(squares)
    differences = []
    for i in range(size):
        low = squares[i]
        for j in range(i + 1, size):
            differences.append(squares[j] - low)
    if len(differences) != size * (size - 1) // 2:
        raise RuntimeError("internal error: wrong number of differences")
    differences.sort()
    require_strictly_increasing(differences, "difference")
    return len(differences)


def check_square_sums(squares):
    size = len(squares)
    sums = []
    for i in range(size):
        first = squares[i]
        for j in range(i, size):
            sums.append(first + squares[j])
    if len(sums) != size * (size + 1) // 2:
        raise RuntimeError("internal error: wrong number of sums")
    sums.sort()
    require_strictly_increasing(sums, "sum")
    return len(sums)


def verify_773(raw, n, size):
    values = parse_integer_set(raw, n, size)
    squares = [value * value for value in values]
    differences = check_square_differences(squares)
    sums = check_square_sums(squares)
    return (f"N={n} size={size}: {differences} differences and "
            f"{sums} sums all distinct")


# --------------------------------------------------------------------------
# Problem 425: distinct products a*b with a < b
# --------------------------------------------------------------------------

def verify_425(raw, n, size):
    values = parse_integer_set(raw, n, size)
    freq = bytearray(n * n + 1)
    for i in range(size):
        left = values[i]
        for j in range(i + 1, size):
            product = left * values[j]
            freq[product] += 1
            # Checking at once also keeps the byte counter from overflowing.
            if freq[product] > 1:
                raise RuntimeError(
                    f"product collision: {product} arises from two pairs")
    marked = len(freq) - freq.count(0)
    expected = size * (size - 1) // 2
    if marked != expected or freq.count(1) != expected:
        raise RuntimeError(
            f"product total mismatch: marked {marked}, expected {expected}")
    return f"N={n} size={size}: {marked} products all distinct"


# --------------------------------------------------------------------------
# Problem 176: AP discrepancy colorings
# --------------------------------------------------------------------------

def verify_176(raw, n, k, bound):
    if k < 3 or k % 2 != 1:
        raise RuntimeError(f"k must be odd and at least 3, got {k}")
    if n < k:
        raise RuntimeError(f"N={n} is too small to contain a {k}-term AP")
    if bound != n + 1:
        raise RuntimeError(f"bound must equal N + 1 = {n + 1}, got {bound}")

    line = raw[:-1] if raw.endswith(b"\n") else raw
    if b"\n" in line:
        raise RuntimeError("coloring is not a single line")
    if len(line) != n:
        raise RuntimeError(
            f"coloring length mismatch: found {len(line)}, expected {n}")

    plus = ord("+")
    minus = ord("-")
    signs = []
    for position, byte in enumerate(line):
        if byte == plus:
            signs.append(1)
        elif byte == minus:
            signs.append(-1)
        else:
            raise RuntimeError(
                f"illegal coloring byte {byte} at offset {position}")

    max_stride = (n - 1) // (k - 1)
    verified = 0
    for d in range(1, max_stride + 1):
        for r in range(d):
            prefix = [0]
            running = 0
            for index in range(r, n, d):
                running += signs[index]
                prefix.append(running)
            for t in range(len(prefix) - k):
                total = prefix[t + k] - prefix[t]
                if abs(total) > 1:
                    raise RuntimeError(
                        f"AP discrepancy violation: start={r + t * d + 1} "
                        f"stride={d} k={k} sum={total}")
                verified += 1

    expected = 0
    for d in range(1, max_stride + 1):
        expected += n - (k - 1) * d
    if verified != expected:
        raise RuntimeError(
            f"AP count mismatch: verified {verified}, formula {expected}")
    return (f"k={k} N={n}: {verified} APs have |sum| <= 1, "
            f"so N({k},2) >= {bound}")


def verify_entry(entry, raw):
    """Check file integrity, then the mathematical claim."""
    check_raw_bytes(raw, entry["bytes"], entry["sha256"])
    problem = entry["problem"]
    if problem == 773:
        return verify_773(raw, entry["N"], entry["size"])
    if problem == 425:
        return verify_425(raw, entry["N"], entry["size"])
    if problem == 176:
        return verify_176(raw, entry["N"], entry["k"], entry["bound"])
    raise RuntimeError(f"unsupported problem {problem}")


# --------------------------------------------------------------------------
# Manifest
# --------------------------------------------------------------------------

def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise RuntimeError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def parse_manifest_text(text):
    # Non-integer numbers stay as text, so no float is ever created and
    # any such value in an integer field is rejected by its type.
    return json.loads(text, object_pairs_hook=reject_duplicate_keys,
                      parse_float=str, parse_constant=str)


def read_field(entry, names, label, kind, required):
    """Read a field through its aliases, requiring type and agreement."""
    found = [entry[name] for name in names if entry.get(name) is not None]
    if not found:
        if required:
            raise RuntimeError(f"missing field {label}")
        return None
    for value in found:
        if type(value) is not kind:
            wanted = "an integer" if kind is int else "a string"
            raise RuntimeError(f"field {label} must be {wanted}")
        if value != found[0]:
            raise RuntimeError(f"conflicting values for field {label}")
    return found[0]


def require_equal(actual, expected, label, wid):
    if actual != expected:
        raise RuntimeError(
            f"catalog mismatch for {wid}: {label} is {actual}, "
            f"expected {expected}")


def check_relative_path(text):
    if text == "" or "\x00" in text:
        raise RuntimeError("unsafe witness path: empty or contains NUL")
    path = pathlib.PurePath(text)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise RuntimeError(f"unsafe witness path {text!r}")
    return path


def check_digest(text):
    if len(text) != 64 or any(c not in "0123456789abcdef" for c in text):
        raise RuntimeError("malformed sha256: need 64 lowercase hex digits")
    return text


def validate_manifest(document):
    """Enforce the exact catalog. Return (entries, unverified field names)."""
    if type(document) is dict:
        present = [key for key in LIST_KEYS if key in document]
        if len(present) != 1:
            raise RuntimeError(
                "manifest needs exactly one of: " + ", ".join(LIST_KEYS))
        items = document[present[0]]
    else:
        items = document
    if type(items) is not list:
        raise RuntimeError("manifest witnesses must be a list")

    catalog = build_catalog()
    accepted = {}
    paths = set()
    unverified = set()

    for item in items:
        if type(item) is not dict:
            raise RuntimeError("manifest entry must be an object")
        id_key = "id" if item.get("id") is not None else "name"
        wid = read_field(item, (id_key,), "id", str, True)
        if wid not in catalog:
            raise RuntimeError(f"unexpected witness {wid!r}")
        if wid in accepted:
            raise RuntimeError(f"duplicate witness {wid!r}")
        spec = catalog[wid]

        problem = read_field(item, ("problem",), "problem", int, True)
        require_equal(problem, spec["problem"], "problem", wid)
        n = read_field(item, N_KEYS, "N", int, True)
        require_equal(n, spec["N"], "N", wid)

        if spec["problem"] == 176:
            k = read_field(item, ("k",), "k", int, True)
            require_equal(k, spec["k"], "k", wid)
            bound = read_field(item, ("bound",), "bound", int, True)
            require_equal(bound, spec["bound"], "bound", wid)
            size = read_field(item, ("size",), "size", int, False)
            if size is not None:
                require_equal(size, spec["N"], "size", wid)
        else:
            size = read_field(item, ("size", "k"), "size", int, True)
            require_equal(size, spec["size"], "size", wid)
            bound = read_field(item, ("bound",), "bound", int, False)
            if bound is not None:
                require_equal(bound, spec["size"], "bound", wid)

        path = check_relative_path(
            read_field(item, PATH_KEYS, "path", str, True))
        if path in paths:
            raise RuntimeError(f"duplicate witness path {str(path)!r}")
        paths.add(path)

        length = read_field(item, LENGTH_KEYS, "bytes", int, True)
        if length < 1:
            raise RuntimeError("field bytes must be positive")
        digest = check_digest(
            read_field(item, ("sha256",), "sha256", str, True))

        entry = dict(spec)
        entry.update({"path": path, "bytes": length, "sha256": digest})
        accepted[wid] = entry
        unverified.update(key for key in item if key not in KNOWN_KEYS)

    missing = [wid for wid in catalog if wid not in accepted]
    if missing:
        raise RuntimeError("missing witness: " + ", ".join(missing))
    if len(items) != EXPECTED_WITNESSES:
        raise RuntimeError("manifest does not hold exactly 15 entries")
    return [accepted[wid] for wid in catalog], sorted(unverified)


def load_witness(base, relative):
    target = base.joinpath(relative).resolve(strict=True)
    if not target.is_relative_to(base):
        raise RuntimeError(f"witness path escapes packet: {relative}")
    if not target.is_file():
        raise RuntimeError(f"witness is not a regular file: {relative}")
    return target.read_bytes()


# --------------------------------------------------------------------------
# Self-tests (in memory; nothing is written to disk)
# --------------------------------------------------------------------------

def make_entry(raw, problem, n, k=None, size=None, bound=None):
    return {"id": "control", "problem": problem, "N": n, "k": k,
            "size": size, "bound": bound, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest()}


def synthetic_items():
    """Build manifest entries that match the catalog, with dummy digests."""
    items = []
    for wid, spec in build_catalog().items():
        item = {"id": wid, "problem": spec["problem"], "N": spec["N"]}
        for key in ("k", "size", "bound"):
            if spec[key] is not None:
                item[key] = spec[key]
        item.update({"path": f"witnesses/{wid}.txt", "bytes": 1,
                     "sha256": "0" * 64})
        items.append(item)
    return items


def validate_items(items):
    text = json.dumps({"witnesses": items})
    return validate_manifest(parse_manifest_text(text))


def validate_changed(wid, **changes):
    items = synthetic_items()
    for item in items:
        if item["id"] == wid:
            item.update(changes)
    return validate_items(items)


def validate_replaced(old, new):
    text = json.dumps({"witnesses": synthetic_items()})
    if old not in text:
        raise RuntimeError("internal error: self-test text not found")
    return validate_manifest(parse_manifest_text(text.replace(old, new, 1)))


def run_self_tests():
    good_773 = b"1 2 3 4 5 6\n"
    good_425 = b"1\n2\n4\n5\n7\n"
    good_176 = b"++--++--\n"
    entry_773 = make_entry(good_773, 773, 10, size=6)

    # The set {1,2,4,5,7} also confirms that only a < b counts: 1*4 = 2*2.
    positives = (
        ("773 squares of 1..6", "15 differences and 21 sums",
         lambda: verify_entry(entry_773, good_773)),
        ("425 set {1,2,4,5,7}", "10 products",
         lambda: verify_entry(make_entry(good_425, 425, 10, size=5),
                              good_425)),
        ("176 k=3 N=8 coloring", "12 APs",
         lambda: verify_entry(make_entry(good_176, 176, 8, k=3, bound=9),
                              good_176)),
    )

    # Each control names the error it must trigger, so a rejection for an
    # unrelated reason counts as a self-test failure.
    negatives = (
        # Problem 773
        ("773 difference check, 1+49=25+25", "repeated difference",
         lambda: check_square_differences([1, 25, 49])),
        ("773 sum check, 1+49=25+25", "repeated sum",
         lambda: check_square_sums([1, 25, 49])),
        ("773 difference check, 1+64=16+49", "repeated difference",
         lambda: check_square_differences([1, 16, 49, 64])),
        ("773 sum check, 1+64=16+49", "repeated sum",
         lambda: check_square_sums([1, 16, 49, 64])),
        ("773 full check on a non-Sidon set", "Sidon violation",
         lambda: verify_773(b"1 4 7 8\n", 10, 4)),
        ("773 wrong element count", "element count mismatch",
         lambda: verify_773(b"1 2 3\n", 10, 4)),
        ("773 decreasing elements", "not strictly increasing",
         lambda: verify_773(b"1 3 2\n", 10, 3)),
        ("773 element above N", "outside [1, 10]",
         lambda: verify_773(b"1 2 11\n", 10, 3)),
        ("773 element zero", "outside [1, 10]",
         lambda: verify_773(b"0 1 2\n", 10, 3)),
        ("773 non-numeric data", "illegal byte",
         lambda: verify_773(b"1 2 x\n", 10, 3)),
        ("773 leading zero", "non-canonical integer",
         lambda: verify_773(b"01 2 3\n", 10, 3)),
        ("773 empty comma field", "malformed integer token",
         lambda: verify_773(b"1,,2\n", 10, 2)),
        # Problem 425
        ("425 collision 1*6=2*3", "product collision",
         lambda: verify_425(b"1 2 3 6\n", 10, 4)),
        ("425 collision 2*6=3*4", "product collision",
         lambda: verify_425(b"2 3 4 6\n", 10, 4)),
        ("425 wrong element count", "element count mismatch",
         lambda: verify_425(b"1 2 3 5\n", 10, 3)),
        ("425 repeated element", "not strictly increasing",
         lambda: verify_425(b"2 3 3\n", 10, 3)),
        ("425 element above N", "outside [1, 10]",
         lambda: verify_425(b"2 3 11\n", 10, 3)),
        # Problem 176
        ("176 violation in the last window", "start=7 stride=1",
         lambda: verify_176(b"++--++---\n", 9, 3, 10)),
        ("176 violation at the largest stride", "start=1 stride=4",
         lambda: verify_176(b"++--++--+\n", 9, 3, 10)),
        ("176 sum 3 without a constant AP", "sum=3",
         lambda: verify_176(b"++++-\n", 5, 5, 6)),
        ("176 coloring too short", "coloring length mismatch",
         lambda: verify_176(b"++--++-\n", 8, 3, 9)),
        ("176 illegal symbol", "illegal coloring byte",
         lambda: verify_176(b"++--++-0\n", 8, 3, 9)),
        ("176 two lines", "not a single line",
         lambda: verify_176(b"++--\n++--\n", 8, 3, 9)),
        ("176 even k", "k must be odd",
         lambda: verify_176(good_176, 8, 4, 9)),
        ("176 k below 3", "k must be odd",
         lambda: verify_176(good_176, 8, 1, 9)),
        ("176 inflated bound", "bound must equal",
         lambda: verify_176(good_176, 8, 3, 10)),
        # File integrity
        ("file with one changed byte", "SHA-256 mismatch",
         lambda: verify_entry(entry_773, b"1 2 3 4 5 7\n")),
        ("file truncated", "byte length mismatch",
         lambda: verify_entry(entry_773, good_773[:-1])),
        ("file with an appended byte", "byte length mismatch",
         lambda: verify_entry(entry_773, good_773 + b"\n")),
        ("manifest digest replaced", "SHA-256 mismatch",
         lambda: verify_entry(dict(entry_773, sha256="0" * 64), good_773)),
        # Manifest and catalog
        ("catalog witness missing", "missing witness",
         lambda: validate_items(synthetic_items()[1:])),
        ("catalog witness added", "unexpected witness",
         lambda: validate_items(
             synthetic_items() + [{"id": "e773_n999_k999"}])),
        ("catalog witness duplicated", "duplicate witness",
         lambda: validate_items(synthetic_items() + synthetic_items()[:1])),
        ("catalog problem changed", "problem is 425",
         lambda: validate_changed("e773_n100_k42", problem=425)),
        ("catalog N changed", "N is 101",
         lambda: validate_changed("e773_n100_k42", N=101)),
        ("catalog size changed", "size is 45",
         lambda: validate_changed("e425_n100_k44", size=45)),
        ("catalog k changed", "k is 21",
         lambda: validate_changed("e176_k19_n343", k=21)),
        ("catalog bound changed", "bound is 345",
         lambda: validate_changed("e176_k19_n343", bound=345)),
        ("size and k disagree", "conflicting values",
         lambda: validate_changed("e773_n100_k42", k=43)),
        ("boolean in an integer field", "must be an integer",
         lambda: validate_changed("e773_n100_k42", bytes=True)),
        ("non-integer number for N", "must be an integer",
         lambda: validate_replaced('"N": 100,', '"N": 100.0,')),
        ("duplicate JSON key", "duplicate JSON key",
         lambda: validate_replaced('"N": 100,', '"N": 101, "N": 100,')),
        ("malformed digest", "malformed sha256",
         lambda: validate_changed("e773_n100_k42", sha256="abc")),
        ("parent directory in path", "unsafe witness path",
         lambda: validate_changed("e773_n100_k42", path="../w.txt")),
        ("absolute path", "unsafe witness path",
         lambda: validate_changed("e773_n100_k42", path="/w.txt")),
        ("two witnesses sharing a file", "duplicate witness path",
         lambda: validate_changed("e773_n100_k42",
                                  path="witnesses/e773_n150_k56.txt")),
    )

    # The untampered synthetic manifest must validate; otherwise the
    # catalog controls above would prove nothing.
    baseline, _ = validate_items(synthetic_items())
    if len(baseline) != EXPECTED_WITNESSES:
        raise RuntimeError("self-test baseline manifest was not accepted")

    positive_count = 0
    for name, expected, action in positives:
        try:
            detail = action()
        except RuntimeError as error:
            raise RuntimeError(
                f"positive control rejected [{name}]: {error}") from error
        if expected not in detail:
            raise RuntimeError(
                f"positive control gave a wrong count [{name}]: {detail}")
        positive_count += 1

    negative_count = 0
    for name, expected, action in negatives:
        message = None
        try:
            action()
        except RuntimeError as error:
            message = str(error)
        if message is None:
            raise RuntimeError(f"negative control accepted [{name}]")
        if expected not in message:
            raise RuntimeError(
                f"negative control failed for the wrong reason "
                f"[{name}]: {message}")
        negative_count += 1

    if positive_count != EXPECTED_POSITIVE_CONTROLS:
        raise RuntimeError("wrong number of positive controls")
    if negative_count < MIN_NEGATIVE_CONTROLS:
        raise RuntimeError("too few negative controls")
    return negative_count, positive_count


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------

def main(argv):
    print(f"verify_b.py (Method B) - packet {PACKET}")
    try:
        negative_count, positive_count = run_self_tests()
    except Exception as error:
        print(f"SELF-TEST FAIL: {type(error).__name__}: {error}")
        return 1
    print(f"SELF-TEST PASS: {negative_count} negative controls rejected, "
          f"{positive_count} positive controls accepted")

    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2

    try:
        manifest_path = pathlib.Path(argv[1]).resolve(strict=True)
        manifest_raw = manifest_path.read_bytes()
        document = parse_manifest_text(manifest_raw.decode("utf-8"))
        entries, unverified = validate_manifest(document)
    except Exception as error:
        print(f"MANIFEST FAIL: {type(error).__name__}: {error}")
        print("RESULT: FAIL")
        return 1
    print(f"MANIFEST PASS: exact {len(entries)}-witness catalog, sha256 "
          f"{hashlib.sha256(manifest_raw).hexdigest()}")
    if unverified:
        print("NOTE: manifest fields not verified: "
              + ", ".join(repr(name) for name in unverified))

    base = manifest_path.parent
    passed = 0
    for entry in entries:
        label = f"#{entry['problem']} {entry['id']}"
        try:
            detail = verify_entry(entry, load_witness(base, entry["path"]))
        except Exception as error:
            print(f"FAIL {label}: {type(error).__name__}: {error}")
            continue
        passed += 1
        print(f"PASS {label}: {detail} "
              f"[{entry['bytes']} bytes, sha256 {entry['sha256']}]")

    print(f"SUMMARY: {passed}/{EXPECTED_WITNESSES} witnesses verified; "
          f"self-tests {negative_count} negative, {positive_count} positive")
    if passed != EXPECTED_WITNESSES:
        print("RESULT: FAIL")
        return 1
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
