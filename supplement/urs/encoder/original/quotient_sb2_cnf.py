"""Quotient CNF + stronger (still sound) symmetry breaking.

Same three freedoms as `quotient_sb_cnf.py`, but the block-ordering normalisation
is strengthened from "sorted by the column-0 entry" to a full lexicographic
ordering of the representative rows:

  SB1  R_0 = identity        (column-permutation freedom; the identity is the
                              lexicographically least permutation, so it may be
                              kept as the first block)
  SB2  R_k[0] in T           (per-block choice of coset representative, T a
                              transversal of the <c>-orbits of symbols taken as
                              orbit minima)
  SB3' R_0 <=lex R_1 <=lex ... <=lex R_{K-1}   (blocks are interchangeable)

The three freedoms act independently, and the three normalisations are mutually
compatible, so satisfiability is preserved.  As always this is validated against
the plain quotient encoding on controls before use
(`quotient_sb_validate.py`, run with QUOTIENT_SB_MODULE=quotient_sb2_cnf).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import quotient_cnf as Q


def build_sb(n, lam, c, include_reflection=True):
    # include_reflection=False is used ONLY by the discriminating controls
    # (`control_mutations*.py`); the default reproduces the validated encoding.
    F, z, K, m = Q.build(n, lam, c, include_reflection=include_reflection)
    orbs = Q.orbits(c)
    T = sorted(min(O) for O in orbs)

    # SB1
    for j in range(n):
        F.add(z[0][j][j])

    # SB2
    for k in range(K):
        for s in range(n):
            if s not in T:
                F.add(-z[k][0][s])

    # SB3' : lexicographic order of consecutive blocks
    for k in range(K - 1):
        # d[j] <-> R_k[j] = R_{k+1}[j]
        d = [F.new() for _ in range(n)]
        for j in range(n):
            for s in range(n):
                F.add(-z[k][j][s], -z[k + 1][j][s], d[j])
                F.add(-d[j], -z[k][j][s], z[k + 1][j][s])
        # e[j] <-> the rows agree on all columns before j;  e[0] = true
        e = [None] * (n + 1)
        e[0] = F.new()
        F.add(e[0])
        for j in range(n):
            e[j + 1] = F.new()
            F.add(-e[j + 1], e[j])
            F.add(-e[j + 1], d[j])
            F.add(e[j + 1], -e[j], -d[j])
        # at the first difference the entry of R_k must be smaller
        for j in range(n):
            for a in range(n):
                for b in range(n):
                    if a > b:
                        F.add(-e[j], -z[k][j][a], -z[k + 1][j][b])
    return F, z, K, m


if __name__ == "__main__":
    n = int(sys.argv[1]); lam = int(sys.argv[2]); c = json.loads(sys.argv[3])
    out = sys.argv[4]
    F, z, K, m = build_sb(n, lam, c)
    open(out, "w").write(F.dimacs())
    print(json.dumps({"n": n, "lam": lam, "c": c, "K": K, "m": m,
                      "vars": F.n, "clauses": len(F.cls)}))
