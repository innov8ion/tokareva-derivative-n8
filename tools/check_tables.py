#!/usr/bin/env python3
"""Check tools/certificates.json against Gillot and Langevin's published class list.

    python3 tools/check_tables.py                    each table `h` equals the truth table of `anf`
    python3 tools/check_tables.py B-0-3-7.dat        also: the 768 `anf` entries are exactly the
                                                     balanced entries of the published file

B-0-3-7.dat is the file of 3,486 representatives of the Boolean functions of degree at most 3 in
7 variables under affine equivalence, from https://langevin.univ-tln.fr/project/agl7/aglclass.html
(V. Gillot, P. Langevin, arXiv:2208.02469). It is not redistributed here.

In an `anf`, the variables a, ..., g are the binary digits 0, ..., 6 of the position in the
table, so in Lean's `ofTable` the variable a is the last coordinate and g the first.

This script is outside the Lean proof. It is the evidence that `repTables` in
TokarevaDerivative/Defs.lean lists the functions that the published classification lists.
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def table_of_anf(s):
    monos = s.split("+")
    for m in monos:
        assert m in ("0", "1") or (m and set(m) <= set("abcdefg") and len(set(m)) == len(m)), m
    t = 0
    for x in range(128):
        v = 0
        for m in monos:
            if m == "1" or (m != "0" and all((x >> (ord(c) - 97)) & 1 for c in m)):
                v ^= 1
        t |= v << x
    return t


def main():
    certs = json.loads((ROOT / "tools" / "certificates.json").read_text())
    assert len(certs) == 768 and len({c["anf"] for c in certs}) == 768
    for c in certs:
        assert int(c["h"], 16) == table_of_anf(c["anf"]), "table differs from its anf: " + c["anf"]
        assert max(len(m) for m in c["anf"].split("+")) <= 3
    print("ok: each of the 768 tables is the truth table of its anf, of degree at most 3")
    if len(sys.argv) > 1:
        anfs = [l.strip()[4:] for l in open(sys.argv[1]) if l.startswith("anf=")]
        assert len(anfs) == len(set(anfs)) == 3486, "expected 3486 distinct representatives"
        balanced = {a for a in anfs if bin(table_of_anf(a)).count("1") == 64}
        assert balanced == {c["anf"] for c in certs}, "not the balanced entries of the file"
        assert [c["anf"] for c in certs] == [a for a in anfs if a in balanced], "order differs"
        print("ok: they are exactly the 768 balanced entries of the published file, in its order")
    return 0


if __name__ == "__main__":
    sys.exit(main())
