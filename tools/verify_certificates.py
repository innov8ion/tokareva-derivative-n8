#!/usr/bin/env python3
"""Check the 768 certificates in tools/certificates.json without Lean.

    python3 tools/verify_certificates.py                 the certificates themselves
    python3 tools/verify_certificates.py B-0-3-7.dat     also: against the published class list

For each entry {anf, h, g} it checks that
  * `h` is the truth table of `anf`, is balanced, and `anf` has degree at most 3;
  * `g` is bent on F_2^8: all 256 Walsh coefficients are +16 or -16;
  * g(0, y) + g(1, y) = h(y) for all 128 values of y, so that h, as a function of the last seven
    coordinates of F_2^8, is the derivative of g in the direction of the first coordinate.

With B-0-3-7.dat (V. Gillot, P. Langevin, arXiv:2208.02469; from
https://langevin.univ-tln.fr/project/agl7/aglclass.html, not redistributed here) it also checks
that the 768 entries are exactly the balanced functions among the file's 3,486 representatives.

Conventions: in an `anf` the variables a, ..., g are the binary digits 0, ..., 6 of y; the value
h(y) is binary digit y of `h`, and the value g(x1, y) is binary digit y + 128*x1 of `g`.

This script shares no code with the search that produced the certificates, and none with the
Lean proof. Its reader of algebraic normal forms is the same as in tools/check_tables.py. It
needs only Python 3. Exit status 0 only if every check passes.
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def check(condition, message):
    """Stop with an error unless `condition` holds (unlike `assert`, not removed by `python -O`)."""
    if not condition:
        sys.exit("FAILED: " + message)


def table_of_anf(s):
    monos = s.split("+")
    for m in monos:
        check(m in ("0", "1") or (m and set(m) <= set("abcdefg") and len(set(m)) == len(m)),
              "not a monomial in a, ..., g: %r" % m)
    t = 0
    for x in range(128):
        v = 0
        for m in monos:
            if m == "1" or (m != "0" and all((x >> (ord(c) - 97)) & 1 for c in m)):
                v ^= 1
        t |= v << x
    return t


def degree(s):
    return max(0 if m in ("0", "1") else len(m) for m in s.split("+"))


def walsh(signs):
    v = list(signs)
    h = 1
    while h < len(v):
        for i in range(0, len(v), 2 * h):
            for j in range(i, i + h):
                v[j], v[j + h] = v[j] + v[j + h], v[j] - v[j + h]
        h *= 2
    return v


def main():
    certs = json.loads((ROOT / "tools" / "certificates.json").read_text())
    check(len(certs) == 768, "expected 768 entries")
    check(len({c["anf"] for c in certs}) == 768, "two entries have the same anf")
    check(len({int(c["h"], 16) for c in certs}) == 768, "two entries have the same table h")
    for c in certs:
        h, g = int(c["h"], 16), int(c["g"], 16)
        check(0 <= h < 1 << 128 and 0 <= g < 1 << 256, "table out of range: " + c["anf"])
        check(h == table_of_anf(c["anf"]), "table differs from its anf: " + c["anf"])
        check(degree(c["anf"]) <= 3, "degree above 3: " + c["anf"])
        check(bin(h).count("1") == 64, "not balanced: " + c["anf"])
        spectrum = walsh(1 - 2 * ((g >> x) & 1) for x in range(256))
        check(all(abs(w) == 16 for w in spectrum), "g is not bent: " + c["anf"])
        check(all(((g >> y) ^ (g >> (128 + y)) ^ (h >> y)) & 1 == 0 for y in range(128)),
              "g(0,y) + g(1,y) differs from h(y): " + c["anf"])
    print("ok: 768 certificates; each h is balanced of degree at most 3, each g is bent, "
          "and g(0,y) + g(1,y) = h(y)")
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as published:
            anfs = [line.strip()[4:] for line in published if line.startswith("anf=")]
        check(len(anfs) == 3486, "expected 3486 representatives in the published file")
        check(all(degree(a) <= 3 for a in anfs), "representative of degree above 3")
        tables = [table_of_anf(a) for a in anfs]
        check(len(set(tables)) == 3486, "two representatives are the same function")
        balanced = [a for a, t in zip(anfs, tables) if bin(t).count("1") == 64]
        check(balanced == [c["anf"] for c in certs],
              "not the balanced entries of the published file, in its order")
        print("ok: they are exactly the 768 balanced entries of the published file, in its order")
    return 0


if __name__ == "__main__":
    sys.exit(main())
