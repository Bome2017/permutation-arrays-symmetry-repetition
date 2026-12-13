"""
Independent PSCA(v,3,lambda) CNF encoder — Run009 D1 qualification.

Written from the PSCA definition only. Does not import, copy, wrap or
translate Candidate 2's run009/encoder_a1.py. See INDEPENDENCE_DECLARATION.md.

Definition used:
  A PSCA(v,3,lambda) is a multiset of N permutations of {0..v-1} such that
  every ordered triple of distinct symbols occurs as a subsequence in exactly
  lambda of the rows (counted with multiplicity).
  Row count is forced: N*C(v,3) = v(v-1)(v-2)*lambda  =>  N = 6*lambda.

Variable families:
  X[r][p][s]   row r carries symbol s at position p
  B[r][a][b]   (a<b) symbol a precedes symbol b in row r      (one var per
               UNORDERED pair; b-before-a is the negation, so antisymmetry
               and totality are structural, not clausal)
  T[r][tau]    row r contains ordered triple tau
  S[i][j]      sequential-counter register: at least j of the first i rows
               contain tau
  E[r][p]      rows r,r+1 agree on positions 0..p   (lex prefix equality)
  A[r][p]      rows r,r+1 carry the same symbol at position p
"""
from __future__ import annotations
import itertools, json, hashlib
from pathlib import Path


class CNF:
    def __init__(self):
        self.n = 0
        self.cl: list[list[int]] = []
        self.tags: dict[str, int] = {}
        self._tag = "misc"

    def new(self, k=1):
        first = self.n + 1
        self.n += k
        return first if k == 1 else list(range(first, self.n + 1))

    def tag(self, t):
        self._tag = t

    def add(self, *lits):
        self.cl.append(list(lits))
        self.tags[self._tag] = self.tags.get(self._tag, 0) + 1

    def dimacs(self) -> str:
        out = [f"p cnf {self.n} {len(self.cl)}"]
        out += [" ".join(map(str, c)) + " 0" for c in self.cl]
        return "\n".join(out) + "\n"


def exactly_one(f: CNF, lits):
    f.add(*lits)
    for i in range(len(lits)):
        for j in range(i + 1, len(lits)):
            f.add(-lits[i], -lits[j])


def exactly_k(f: CNF, lits, k):
    """Sequential counter with full equivalence; asserts sum(lits) == k."""
    n = len(lits)
    assert 0 <= k <= n
    top = k + 1
    S: list[dict[int, int]] = [dict() for _ in range(n)]
    for i in range(n):
        for j in range(1, min(i + 1, top) + 1):
            S[i][j] = f.new()

    def prev(i, j):            # s[i-1][j] as a literal, or None if constant false
        if i == 0 or j not in S[i - 1]:
            return None
        return S[i - 1][j]

    for i in range(n):
        for j, sv in S[i].items():
            pj, pj1 = prev(i, j), prev(i, j - 1) if j >= 2 else "TRUE"
            if j == 1:
                if pj is None:
                    f.add(-sv, lits[i]); f.add(-lits[i], sv)
                else:
                    f.add(-sv, lits[i], pj); f.add(-lits[i], sv); f.add(-pj, sv)
            else:
                # s[i][j] <-> s[i-1][j] OR (lits[i] AND s[i-1][j-1])
                if pj is None:
                    f.add(-sv, lits[i])
                    if pj1 != "TRUE":
                        if pj1 is None:
                            f.add(-sv)          # both disjuncts impossible
                        else:
                            f.add(-sv, pj1)
                else:
                    f.add(-sv, pj, lits[i])
                    f.add(-sv, pj, *( [] if pj1 == "TRUE" else ([pj1] if pj1 is not None else []) ))
                    f.add(-pj, sv)
                if pj1 == "TRUE":
                    f.add(-lits[i], sv)
                elif pj1 is not None:
                    f.add(-lits[i], -pj1, sv)
    last = S[n - 1]
    if k == 0:
        if 1 in last: f.add(-last[1])
    else:
        f.add(last[k])                       # at least k
        if top in last: f.add(-last[top])    # at most k


def build(v: int, lam: int, *, identity_multiplicity: int | None = None,
          pin_identity: bool = True, lex_rows: bool = True,
          fixed_rows: list[list[int]] | None = None):
    """identity_multiplicity=m  =>  rows 0..m-1 are identity and row m is not.
    Requires lex_rows and pin_identity (identity is the lex-minimum row)."""
    N = 6 * lam
    assert N * len(list(itertools.combinations(range(v), 3))) == \
        v * (v - 1) * (v - 2) * lam, "row-count identity failed"
    f = CNF()
    X = [[[0] * v for _ in range(v)] for _ in range(N)]
    f.tag("vars")
    for r in range(N):
        for p in range(v):
            for s in range(v):
                X[r][p][s] = f.new()
    B = [{} for _ in range(N)]
    for r in range(N):
        for a in range(v):
            for b in range(a + 1, v):
                B[r][(a, b)] = f.new()

    f.tag("perm.position_exactly_one")
    for r in range(N):
        for p in range(v):
            exactly_one(f, [X[r][p][s] for s in range(v)])
    f.tag("perm.symbol_exactly_one")
    for r in range(N):
        for s in range(v):
            exactly_one(f, [X[r][p][s] for p in range(v)])

    f.tag("order.channel")
    for r in range(N):
        for a in range(v):
            for b in range(a + 1, v):
                bv = B[r][(a, b)]
                for p in range(v):
                    for q in range(v):
                        if p == q:
                            continue
                        f.add(-X[r][p][a], -X[r][q][b], bv if p < q else -bv)

    def before(r, a, b):
        return B[r][(a, b)] if a < b else -B[r][(b, a)]

    triples = [t for t in itertools.permutations(range(v), 3)]
    T = [dict() for _ in range(N)]
    f.tag("vars")
    for r in range(N):
        for t in triples:
            T[r][t] = f.new()
    f.tag("triple.definition")
    for r in range(N):
        for (a, b, c) in triples:
            tv, l1, l2 = T[r][(a, b, c)], before(r, a, b), before(r, b, c)
            f.add(-tv, l1); f.add(-tv, l2); f.add(-l1, -l2, tv)

    f.tag("coverage.exactly_lambda")
    for t in triples:
        exactly_k(f, [T[r][t] for r in range(N)], lam)

    if lex_rows:
        f.tag("row_order.nonstrict_lex")
        for r in range(N - 1):
            prefix = None
            for p in range(v):
                for s in range(v):
                    for s2 in range(s):        # row r has larger symbol -> forbidden
                        cl = [-X[r][p][s], -X[r + 1][p][s2]]
                        if prefix is not None:
                            cl.insert(0, -prefix)
                        f.add(*cl)
                same = f.new()
                for s in range(v):
                    f.add(-same, -X[r][p][s], X[r + 1][p][s])
                    f.add(-X[r][p][s], -X[r + 1][p][s], same)
                if prefix is None:
                    prefix = same
                else:
                    e = f.new()
                    f.add(-e, prefix); f.add(-e, same); f.add(-prefix, -same, e)
                    prefix = e

    if pin_identity:
        f.tag("identity.pin_row0")
        for p in range(v):
            f.add(X[0][p][p])

    if identity_multiplicity is not None:
        m = identity_multiplicity
        assert lex_rows and pin_identity, "branch needs sorted rows + pinned identity"
        assert 1 <= m < N
        f.tag("branch.identity_multiplicity_at_least")
        for r in range(1, m):
            for p in range(v):
                f.add(X[r][p][p])
        f.tag("branch.identity_multiplicity_at_most")
        f.add(*[-X[m][p][p] for p in range(v)])

    if fixed_rows is not None:
        f.tag("control.fixed_rows")
        assert len(fixed_rows) == N
        for r, row in enumerate(fixed_rows):
            for p, s in enumerate(row):
                f.add(X[r][p][s])

    meta = {
        "encoder": "run009-independent-psca-encoder-v1",
        "v": v, "t": 3, "lambda": lam, "rows": N,
        "ordered_triples": len(triples),
        "triples_per_row": len(list(itertools.combinations(range(v), 3))),
        "variables": f.n, "clauses": len(f.cl),
        "clause_provenance": dict(sorted(f.tags.items())),
        # No clause family in this encoder forbids two rows from being equal.
        # Non-strict lex ordering permits row r == row r+1. Verified empirically
        # in encoder/controls.py by accepting known repeated-row witnesses.
        "repeats_allowed": True,
        "row_order": "NONSTRICT_LEX" if lex_rows else "FREE",
        "strict_rows": False,
        "strict_rows_mutant": False,
        "identity_pinned": pin_identity,
        "exact_identity_multiplicity": identity_multiplicity,
        "global_distinctness": False, "pair_balance": False, "c_rev": False,
        "gw_redundancies": False, "both_before_balance": False,
        "position_moments": False, "urs": False, "a2": False, "track_b": False,
    }
    if identity_multiplicity is not None:
        meta["row_order"] = "NONSTRICT_LEX_WITH_EXACT_IDENTITY_MULTIPLICITY_BRANCH"
    return f, X, meta


def decode(model: set[int], X, v, N):
    rows = []
    for r in range(N):
        row = [None] * v
        for p in range(v):
            for s in range(v):
                if X[r][p][s] in model:
                    row[p] = s
        rows.append(row)
    return rows


def verify_psca(rows, v, lam):
    """Independent semantic verifier: recount every ordered triple."""
    from collections import Counter
    cnt = Counter()
    for row in rows:
        assert sorted(row) == list(range(v)), "row is not a permutation"
        for t in itertools.combinations(row, 3):
            cnt[t] += 1
    need = list(itertools.permutations(range(v), 3))
    ok = len(cnt) == len(need) and all(cnt[t] == lam for t in need)
    mult = Counter(tuple(r) for r in rows)
    return {"valid_psca": ok, "rows": len(rows), "distinct_rows": len(mult),
            "max_row_multiplicity": max(mult.values()),
            "identity_multiplicity": mult.get(tuple(range(v)), 0)}


def sha256_file(p) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for c in iter(lambda: fh.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()
