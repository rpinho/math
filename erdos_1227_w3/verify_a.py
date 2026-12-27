#!/usr/bin/env python3
"""verify_a.py: standalone Method A verifier for the packet erdos_1227_w3.

Usage:
    python3 -O verify_a.py manifest.json

Standard library only, integer arithmetic only, and every check is an explicit
"if ...: raise VerificationError(...)", so -O does not change behaviour.

Claims checked
  #773  A subset of {1..N}, |A| = size, all sums a^2 + b^2 (a <= b) distinct.
  #425  A subset of {1..N}, |A| = size, all products a * b (a < b) distinct.
  #176  A +/- colouring of {1..N} in which every k-term AP has |sum| <= 1,
        which proves N(k,2) >= N + 1.

Manifest schema
  Either a JSON list of entries, or an object holding that list under exactly
  one of "witnesses" / "entries". Accepted key names for each entry:
    id       "id" | "name" | "witness_id"
    problem  "problem" | "problem_id" | "erdos_problem"      (JSON integer)
    N        "N" | "n"                                       (JSON integer)
    size     "size" | "k"       (#773 and #425 only)         (JSON integer)
    k        "k"                (#176 only)                  (JSON integer)
    bound    "bound" | "lower_bound"  (required for #176)    (JSON integer)
    path     "path" | "file" | "filename"
    bytes    "bytes" | "size_bytes" | "byte_length" | "num_bytes"
    sha256   "sha256" | "sha256_hex"  (64 hex digits)
  If several names for one field are present, they must agree. null means absent.
  Optional fields are still checked when present: "bound" on #773/#425 must
  equal size, and "size" on #176 must equal N. Other keys are ignored.
  Paths are relative to the manifest's directory and may not leave it.

Exit status: 0 = everything passed, 1 = a check failed, 2 = usage error.
"""

import hashlib
import json
import pathlib
import sys


class VerificationError(Exception):
    """A failed check. `code` lets self-tests confirm the rejection reason."""

    def __init__(self, code: str, message: str):
        super().__init__(f"[{code}] {message}")
        self.code = code


# --------------------------------------------------------------------------
# Expected catalog
# --------------------------------------------------------------------------

# (id, problem, N, size)
SIDON_CATALOG = (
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
DISCREPANCY_CATALOG = (
    ("e176_k19_n343", 176, 19, 343, 344),
    ("e176_k21_n144", 176, 21, 144, 145),
    ("e176_k23_n507", 176, 23, 507, 508),
    ("e176_k25_n218", 176, 25, 218, 219),
    ("e176_k29_n813", 176, 29, 813, 814),
)

EXPECTED_COUNT = 15


def build_catalog() -> dict:
    catalog = {}
    for wid, problem, n, size in SIDON_CATALOG:
        catalog[wid] = {"problem": problem, "N": n, "size": size}
    for wid, problem, k, n, bound in DISCREPANCY_CATALOG:
        catalog[wid] = {"problem": problem, "k": k, "N": n, "bound": bound}
    if len(catalog) != EXPECTED_COUNT:
        raise VerificationError(
            "INTERNAL", f"catalog has {len(catalog)} ids, expected {EXPECTED_COUNT}"
        )
    return catalog


# --------------------------------------------------------------------------
# Witness parsing
# --------------------------------------------------------------------------


def single_line(data: bytes) -> str:
    """Decode as ASCII, strip one trailing LF or CRLF, require a single line."""
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError as exc:
        raise VerificationError("ENCODING", "witness is not pure ASCII") from exc
    if text.endswith("\r\n"):
        text = text[:-2]
    elif text.endswith("\n"):
        text = text[:-1]
    if "\n" in text or "\r" in text:
        raise VerificationError("MULTILINE", "witness must be a single line")
    return text


def parse_increasing_set(data: bytes, n: int, size: int) -> list[int]:
    """Parse a strictly increasing list of exactly `size` integers in [1, n]."""
    if n < 1 or size < 1:
        raise VerificationError("PARAM", f"invalid parameters N={n}, size={size}")
    max_digits = len(str(n))
    values = []
    for pos, token in enumerate(single_line(data).split(" ")):
        if not (token.isascii() and token.isdigit()):
            raise VerificationError(
                "TOKEN", f"token {pos} is not a non-negative integer: {token[:40]!r}"
            )
        if len(token) > 1 and token[0] == "0":
            raise VerificationError(
                "TOKEN", f"token {pos} has a leading zero: {token[:40]!r}"
            )
        if len(token) > max_digits:
            raise VerificationError("RANGE", f"token {pos} exceeds N={n}")
        values.append(int(token))

    if len(values) != size:
        raise VerificationError(
            "SIZE", f"found {len(values)} elements, expected {size}"
        )
    previous = None
    for pos, value in enumerate(values):
        if value < 1 or value > n:
            raise VerificationError(
                "RANGE", f"element {value} at index {pos} is outside [1, {n}]"
            )
        if previous is not None:
            if value == previous:
                raise VerificationError(
                    "DUPLICATE", f"element {value} is repeated at index {pos}"
                )
            if value < previous:
                raise VerificationError(
                    "ORDER", f"element {value} follows {previous} at index {pos}"
                )
        previous = value
    return values


# --------------------------------------------------------------------------
# Method A verification
# --------------------------------------------------------------------------


def verify_773(data: bytes, n: int, size: int) -> int:
    """Check that all sums a^2 + b^2 with a <= b are distinct. Return pair count."""
    a = parse_increasing_set(data, n, size)
    seen = {}
    for i in range(size):
        for j in range(i, size):
            total = a[i] * a[i] + a[j] * a[j]
            if total in seen:
                p, q = seen[total]
                raise VerificationError(
                    "COLLISION",
                    f"{p}^2 + {q}^2 = {a[i]}^2 + {a[j]}^2 = {total}",
                )
            seen[total] = (a[i], a[j])
    expected = size * (size + 1) // 2
    if len(seen) != expected:
        raise VerificationError(
            "PAIRCOUNT", f"{len(seen)} distinct sums, expected {expected}"
        )
    return len(seen)


def verify_425(data: bytes, n: int, size: int) -> int:
    """Check that all products a * b with a < b are distinct. Return pair count."""
    a = parse_increasing_set(data, n, size)
    seen = {}
    for i in range(size):
        for j in range(i + 1, size):
            product = a[i] * a[j]
            if product in seen:
                p, q = seen[product]
                raise VerificationError(
                    "COLLISION", f"{p} * {q} = {a[i]} * {a[j]} = {product}"
                )
            seen[product] = (a[i], a[j])
    expected = size * (size - 1) // 2
    if len(seen) != expected:
        raise VerificationError(
            "PAIRCOUNT", f"{len(seen)} distinct products, expected {expected}"
        )
    return len(seen)


def verify_176(data: bytes, k: int, n: int, bound: int) -> int:
    """Check that every k-AP in the colouring has |sum| <= 1. Return AP count."""
    if k < 3 or k % 2 != 1:
        raise VerificationError("K", f"k must be odd and >= 3, got {k}")
    if bound != n + 1:
        raise VerificationError("BOUND", f"bound {bound} is not N + 1 = {n + 1}")
    line = single_line(data)
    if len(line) != n:
        raise VerificationError("LENGTH", f"length {len(line)}, expected {n}")
    signs = []
    for pos, char in enumerate(line):
        if char == "+":
            signs.append(1)
        elif char == "-":
            signs.append(-1)
        else:
            raise VerificationError(
                "CHAR", f"invalid character {char!r} at index {pos}"
            )

    checked = 0
    for a in range(n):
        d = 1
        while a + (k - 1) * d < n:
            total = 0
            for t in range(k):
                total += signs[a + t * d]
            if total < -1 or total > 1:
                raise VerificationError(
                    "DISCREPANCY",
                    f"AP with 0-based start {a}, difference {d}, "
                    f"length {k} has sum {total}",
                )
            checked += 1
            d += 1

    # Closed-form count: the sum of N - (k-1)*d over all admissible d.
    d_max = (n - 1) // (k - 1)
    expected = d_max * n - (k - 1) * (d_max * (d_max + 1) // 2)
    if checked != expected:
        raise VerificationError(
            "APCOUNT", f"checked {checked} APs, expected {expected}"
        )
    if checked == 0:
        raise VerificationError("APCOUNT", "no k-APs exist, claim is vacuous")
    return checked


# --------------------------------------------------------------------------
# Manifest handling
# --------------------------------------------------------------------------

ID_KEYS = ("id", "name", "witness_id")
PROBLEM_KEYS = ("problem", "problem_id", "erdos_problem")
N_KEYS = ("N", "n")
SIDON_SIZE_KEYS = ("size", "k")
BOUND_KEYS = ("bound", "lower_bound")
PATH_KEYS = ("path", "file", "filename")
BYTES_KEYS = ("bytes", "size_bytes", "byte_length", "num_bytes")
SHA_KEYS = ("sha256", "sha256_hex")

HEX_DIGITS = frozenset("0123456789abcdef")


def unique_object(pairs: list) -> dict:
    """JSON object hook that rejects repeated keys."""
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError("JSON", f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def reject_constant(name: str):
    raise VerificationError("JSON", f"non-finite JSON constant {name}")


def parse_manifest(raw: bytes) -> list:
    """Parse manifest bytes and return the list of witness entries."""
    try:
        # Non-integer numbers stay as strings, so no float is ever created and
        # one can never satisfy an integer field.
        document = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=unique_object,
            parse_float=str,
            parse_constant=reject_constant,
        )
    except ValueError as exc:
        raise VerificationError("JSON", f"cannot parse manifest: {exc}") from exc

    if isinstance(document, dict):
        present = [key for key in ("witnesses", "entries") if key in document]
        if len(present) != 1:
            raise VerificationError(
                "SCHEMA", "manifest needs exactly one of 'witnesses' or 'entries'"
            )
        document = document[present[0]]
    if not isinstance(document, list):
        raise VerificationError("SCHEMA", "witness collection must be a JSON list")
    return document


def get_field(entry: dict, keys: tuple, kind: type, required: bool = True):
    """Read a field by any accepted name; all names present must agree."""
    found = None
    for key in keys:
        value = entry.get(key)
        if value is None:
            continue
        if type(value) is not kind:  # exact match, so bool is not an int
            raise VerificationError(
                "SCHEMA", f"field {key!r} must be {kind.__name__}, got {value!r}"
            )
        if found is not None and value != found:
            raise VerificationError(
                "SCHEMA", f"conflicting values under {keys}: {found!r}, {value!r}"
            )
        found = value
    if found is None and required:
        raise VerificationError("SCHEMA", f"missing field, expected one of {keys}")
    return found


def require_equal(wid: str, field: str, actual, expected) -> None:
    if actual != expected:
        raise VerificationError(
            "CATALOG_FIELD", f"{wid}: {field} is {actual}, catalog says {expected}"
        )


def validate_catalog(entries: list, catalog: dict) -> dict:
    """Require exactly the catalog's ids and parameters. Return entries by id."""
    by_id = {}
    for index, entry in enumerate(entries):
        if not isinstance(entry, dict):
            raise VerificationError("SCHEMA", f"entry {index} is not an object")
        wid = get_field(entry, ID_KEYS, str)
        if wid in by_id:
            raise VerificationError("CATALOG_DUPLICATE", f"repeated id {wid!r}")
        by_id[wid] = entry

    extra = sorted(set(by_id) - set(catalog))
    if extra:
        raise VerificationError("CATALOG_EXTRA", f"unexpected witnesses: {extra}")
    missing = sorted(set(catalog) - set(by_id))
    if missing:
        raise VerificationError("CATALOG_MISSING", f"missing witnesses: {missing}")

    for wid, spec in catalog.items():
        entry = by_id[wid]
        problem = get_field(entry, PROBLEM_KEYS, int)
        require_equal(wid, "problem", problem, spec["problem"])
        require_equal(wid, "N", get_field(entry, N_KEYS, int), spec["N"])
        if spec["problem"] == 176:
            require_equal(wid, "k", get_field(entry, ("k",), int), spec["k"])
            bound = get_field(entry, BOUND_KEYS, int)
            require_equal(wid, "bound", bound, spec["bound"])
            size = get_field(entry, ("size",), int, required=False)
            if size is not None:
                require_equal(wid, "size", size, spec["N"])
        else:
            size = get_field(entry, SIDON_SIZE_KEYS, int)
            require_equal(wid, "size", size, spec["size"])
            bound = get_field(entry, BOUND_KEYS, int, required=False)
            if bound is not None:
                require_equal(wid, "bound", bound, spec["size"])
    return by_id


def check_integrity(data: bytes, expected_bytes: int, expected_sha: str) -> str:
    """Check exact byte length and SHA-256. Return the hex digest."""
    if len(data) != expected_bytes:
        raise VerificationError(
            "BYTES", f"file has {len(data)} bytes, manifest says {expected_bytes}"
        )
    wanted = expected_sha.lower()
    if len(wanted) != 64 or not set(wanted) <= HEX_DIGITS:
        raise VerificationError("SCHEMA", "sha256 must be 64 hex digits")
    actual = hashlib.sha256(data).hexdigest()
    if actual != wanted:
        raise VerificationError(
            "SHA256", f"digest is {actual}, manifest says {wanted}"
        )
    return actual


def resolve_witness_path(base_dir: pathlib.Path, relative: str) -> pathlib.Path:
    """Resolve a manifest path, refusing anything outside base_dir."""
    if relative == "" or "\x00" in relative:
        raise VerificationError("PATH", "empty or malformed witness path")
    candidate = pathlib.PurePath(relative)
    if candidate.is_absolute() or ".." in candidate.parts:
        raise VerificationError("PATH", f"path must stay relative: {relative!r}")
    base = base_dir.resolve()
    resolved = base.joinpath(candidate).resolve()
    if not resolved.is_relative_to(base):
        raise VerificationError(
            "PATH", f"path leaves the manifest directory: {relative!r}"
        )
    return resolved


def verify_witness(data: bytes, spec: dict) -> int:
    """Dispatch to the verifier for this problem. Return pairs or APs checked."""
    if spec["problem"] == 773:
        return verify_773(data, spec["N"], spec["size"])
    if spec["problem"] == 425:
        return verify_425(data, spec["N"], spec["size"])
    if spec["problem"] == 176:
        return verify_176(data, spec["k"], spec["N"], spec["bound"])
    raise VerificationError("INTERNAL", f"no verifier for {spec['problem']}")


# --------------------------------------------------------------------------
# Self-tests
# --------------------------------------------------------------------------


def synthetic_entries(catalog: dict) -> list:
    """Well-formed manifest entries for the catalog, with placeholder files."""
    entries = []
    for wid, spec in catalog.items():
        entry = {"id": wid, "path": f"{wid}.txt", "bytes": 0, "sha256": "0" * 64}
        entry.update(spec)
        entries.append(entry)
    return entries


def mutated_entries(catalog: dict, wid: str, field: str, value) -> list:
    entries = synthetic_entries(catalog)
    for entry in entries:
        if entry["id"] == wid:
            entry[field] = value
    return entries


def run_self_tests(catalog: dict) -> tuple[int, int]:
    """Run all controls. Return (positive count, negative count) or raise."""
    # Positive controls: (name, callable, expected count).
    positives = [
        # Includes the diagonal: 6 elements give 21 sums.
        ("773 valid {1..6}", lambda: verify_773(b"1 2 3 4 5 6\n", 6, 6), 21),
        # 1*4 = 2*2 is allowed here because only a < b counts.
        ("425 valid {1..5}", lambda: verify_425(b"1 2 3 4 5\n", 5, 5), 10),
        ("176 valid k=3 N=8", lambda: verify_176(b"++--++--\n", 3, 8, 9), 12),
    ]
    for name, func, expected in positives:
        try:
            actual = func()
        except VerificationError as exc:
            raise VerificationError(
                "SELFTEST", f"positive control {name!r} was rejected: {exc}"
            ) from exc
        if actual != expected:
            raise VerificationError(
                "SELFTEST",
                f"positive control {name!r} counted {actual}, expected {expected}",
            )

    # The unmodified synthetic manifest must be accepted. Otherwise the
    # manifest mutations below would prove nothing.
    try:
        validate_catalog(synthetic_entries(catalog), catalog)
    except VerificationError as exc:
        raise VerificationError(
            "SELFTEST", f"baseline manifest was rejected: {exc}"
        ) from exc

    sample = b"++--++--\n"
    sample_sha = hashlib.sha256(sample).hexdigest()
    extra_entry = {
        "id": "e773_n10_k3", "problem": 773, "N": 10, "size": 3,
        "path": "extra.txt", "bytes": 0, "sha256": "0" * 64,
    }

    # Negative controls: (name, expected error code, callable).
    negatives = [
        # Problem 773
        ("773 collision 1^2+8^2=4^2+7^2", "COLLISION",
         lambda: verify_773(b"1 4 7 8\n", 8, 4)),
        ("773 diagonal collision 1^2+7^2=5^2+5^2", "COLLISION",
         lambda: verify_773(b"1 5 7\n", 7, 3)),
        ("773 duplicate element", "DUPLICATE",
         lambda: verify_773(b"1 2 2\n", 5, 3)),
        ("773 element above N", "RANGE",
         lambda: verify_773(b"1 2 6\n", 5, 3)),
        ("773 element 0", "RANGE",
         lambda: verify_773(b"0 1 2\n", 5, 3)),
        ("773 unsorted", "ORDER",
         lambda: verify_773(b"1 3 2\n", 5, 3)),
        ("773 wrong size", "SIZE",
         lambda: verify_773(b"1 2 3\n", 5, 4)),
        ("773 non-integer token", "TOKEN",
         lambda: verify_773(b"1 x 3\n", 5, 3)),
        ("773 decimal token", "TOKEN",
         lambda: verify_773(b"1 2.0 3\n", 5, 3)),
        ("773 two lines", "MULTILINE",
         lambda: verify_773(b"1 2\n3\n", 5, 3)),
        # Problem 425
        ("425 collision 2*6=3*4", "COLLISION",
         lambda: verify_425(b"2 3 4 6\n", 6, 4)),
        ("425 duplicate element", "DUPLICATE",
         lambda: verify_425(b"1 3 3\n", 5, 3)),
        ("425 element above N", "RANGE",
         lambda: verify_425(b"1 2 9\n", 5, 3)),
        ("425 unsorted", "ORDER",
         lambda: verify_425(b"2 1 3\n", 5, 3)),
        ("425 wrong size", "SIZE",
         lambda: verify_425(b"1 2 3\n", 5, 2)),
        ("425 element 0", "RANGE",
         lambda: verify_425(b"0 2 3\n", 5, 3)),
        ("425 empty file", "TOKEN",
         lambda: verify_425(b"", 5, 3)),
        # Problem 176
        ("176 monochromatic 3-AP, d=1", "DISCREPANCY",
         lambda: verify_176(b"+++-\n", 3, 4, 5)),
        ("176 sum +3 on 3-AP, d=2", "DISCREPANCY",
         lambda: verify_176(b"+-+-+\n", 3, 5, 6)),
        ("176 sum -3 on 3-AP, d=3", "DISCREPANCY",
         lambda: verify_176(b"-++-++-\n", 3, 7, 8)),
        ("176 non-monochromatic 5-AP with sum 3", "DISCREPANCY",
         lambda: verify_176(b"++++-\n", 5, 5, 6)),
        ("176 invalid character", "CHAR",
         lambda: verify_176(b"++0-++--\n", 3, 8, 9)),
        ("176 wrong length", "LENGTH",
         lambda: verify_176(b"++--++-\n", 3, 8, 9)),
        ("176 empty string", "LENGTH",
         lambda: verify_176(b"", 3, 8, 9)),
        ("176 even k", "K",
         lambda: verify_176(b"++--++--\n", 4, 8, 9)),
        ("176 k below 3", "K",
         lambda: verify_176(b"++--++--\n", 1, 8, 9)),
        ("176 bound is not N+1", "BOUND",
         lambda: verify_176(b"++--++--\n", 3, 8, 10)),
        # File integrity
        ("integrity wrong SHA-256", "SHA256",
         lambda: check_integrity(sample, len(sample), "0" * 64)),
        ("integrity same-length tampering", "SHA256",
         lambda: check_integrity(b"++--++-+\n", len(sample), sample_sha)),
        ("integrity wrong byte count", "BYTES",
         lambda: check_integrity(sample, len(sample) + 1, sample_sha)),
        # Manifest
        ("manifest missing entry", "CATALOG_MISSING",
         lambda: validate_catalog(synthetic_entries(catalog)[1:], catalog)),
        ("manifest extra entry", "CATALOG_EXTRA",
         lambda: validate_catalog(
             synthetic_entries(catalog) + [extra_entry], catalog)),
        ("manifest repeated id", "CATALOG_DUPLICATE",
         lambda: validate_catalog(
             synthetic_entries(catalog) + synthetic_entries(catalog)[:1],
             catalog)),
        ("manifest modified problem", "CATALOG_FIELD",
         lambda: validate_catalog(
             mutated_entries(catalog, "e773_n100_k42", "problem", 425), catalog)),
        ("manifest modified N", "CATALOG_FIELD",
         lambda: validate_catalog(
             mutated_entries(catalog, "e425_n100_k44", "N", 101), catalog)),
        ("manifest modified size", "CATALOG_FIELD",
         lambda: validate_catalog(
             mutated_entries(catalog, "e773_n500_k126", "size", 127), catalog)),
        ("manifest modified k", "CATALOG_FIELD",
         lambda: validate_catalog(
             mutated_entries(catalog, "e176_k19_n343", "k", 21), catalog)),
        ("manifest modified bound", "CATALOG_FIELD",
         lambda: validate_catalog(
             mutated_entries(catalog, "e176_k29_n813", "bound", 815), catalog)),
        ("manifest duplicate JSON key", "JSON",
         lambda: parse_manifest(b'{"witnesses": [], "witnesses": []}')),
        ("manifest path traversal", "PATH",
         lambda: resolve_witness_path(pathlib.Path("."), "../outside.txt")),
    ]
    for name, expected_code, func in negatives:
        try:
            func()
        except VerificationError as exc:
            if exc.code != expected_code:
                raise VerificationError(
                    "SELFTEST",
                    f"negative control {name!r} was rejected for the wrong "
                    f"reason: expected {expected_code}, got {exc}",
                ) from exc
        else:
            raise VerificationError(
                "SELFTEST", f"negative control {name!r} was accepted"
            )

    if len(positives) < 3 or len(negatives) < 21:
        raise VerificationError("SELFTEST", "too few self-test controls")
    return len(positives), len(negatives)


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def describe(spec: dict, count: int) -> str:
    if spec["problem"] == 176:
        return (
            f"#176 k={spec['k']} N={spec['N']} APs={count} "
            f"=> N({spec['k']},2) >= {spec['bound']}"
        )
    kind = "square sums" if spec["problem"] == 773 else "products"
    return (
        f"#{spec['problem']} N={spec['N']} size={spec['size']} "
        f"distinct {kind}={count}"
    )


def run(manifest_path: pathlib.Path) -> int:
    print("verify_a.py: erdos_1227_w3 (Method A)")
    catalog = build_catalog()

    positive_count, negative_count = run_self_tests(catalog)
    print(
        f"Self-tests: {positive_count} positive controls accepted, "
        f"{negative_count} negative controls rejected for the expected reason"
    )

    try:
        raw_manifest = manifest_path.read_bytes()
    except OSError as exc:
        raise VerificationError("IO", f"cannot read manifest: {exc}") from exc
    by_id = validate_catalog(parse_manifest(raw_manifest), catalog)
    print(f"Manifest: exact {len(by_id)}-witness catalog matched")
    print(f"Manifest SHA-256: {hashlib.sha256(raw_manifest).hexdigest()}")
    print()

    base_dir = manifest_path.resolve().parent
    used_paths = {}
    totals = {773: 0, 425: 0, 176: 0}
    verified = 0
    failures = []

    for wid, spec in catalog.items():
        entry = by_id[wid]
        try:
            path = resolve_witness_path(base_dir, get_field(entry, PATH_KEYS, str))
            if path in used_paths:
                raise VerificationError(
                    "PATH", f"same file is already used by {used_paths[path]}"
                )
            used_paths[path] = wid
            expected_bytes = get_field(entry, BYTES_KEYS, int)
            expected_sha = get_field(entry, SHA_KEYS, str)
            try:
                data = path.read_bytes()
            except OSError as exc:
                raise VerificationError(
                    "IO", f"cannot read witness: {exc}"
                ) from exc
            digest = check_integrity(data, expected_bytes, expected_sha)
            count = verify_witness(data, spec)
        except VerificationError as exc:
            failures.append(wid)
            print(f"FAIL {wid}: {exc}")
            continue
        totals[spec["problem"]] += count
        verified += 1
        print(f"PASS {wid}: {describe(spec, count)}")
        print(f"     bytes={len(data)} sha256={digest}")

    print()
    print("Summary")
    print(f"  Witnesses verified:     {verified}/{EXPECTED_COUNT}")
    print(f"  #773 pairs checked:     {totals[773]}")
    print(f"  #425 pairs checked:     {totals[425]}")
    print(f"  #176 APs checked:       {totals[176]}")
    print(f"  Positive controls:      {positive_count}/{positive_count}")
    print(f"  Negative controls:      {negative_count}/{negative_count}")

    if failures or verified != EXPECTED_COUNT:
        print(f"RESULT: FAIL ({len(failures)} failed: {', '.join(failures)})")
        return 1
    print("RESULT: PASS")
    return 0


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 2
    try:
        return run(pathlib.Path(argv[1]))
    except VerificationError as exc:
        print(f"RESULT: FAIL {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
