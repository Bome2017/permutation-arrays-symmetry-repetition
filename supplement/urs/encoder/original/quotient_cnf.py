"""Compact 'quotient' CNF for URS(n,lambda) matrices with a prescribed symbol symmetry.

POSITIVE BRANCH ONLY.  This is a *restriction*: it searches the subclass of
URS(n,lambda) matrices whose row multiset is invariant under relabelling symbols by
a prescribed permutation c, with the invariance realised by a free row action of
<c>.  A model therefore yields a genuine URS witness (independently re-verified);
UNSAT of this encoding says nothing about URS(n,lambda) as a whole and is never
used to conclude anything negative.

Rows are laid out in L/m blocks of m = order(c):
    A[m*k + t][j] = c^t ( R_k[j] ),      t = 0..m-1
so the only variables are the K = L/m representative rows R_k, a factor m fewer
than the direct encoding, and the URS conditions are rewritten as conditions on the
representatives:

  (row)     each R_k is a permutation of [n];
  (column)  for every column j and every <c>-orbit O of symbols,
                #{k : R_k[j] in O} = lambda*|O|/m
            (which must be an integer, else the whole restriction is infeasible);
  (reflect) for every column pair j1 < j2 and every orbit C of the diagonal action
            of <c> on ordered pairs of distinct symbols,
                #{k : (R_k[j1], R_k[j2]) in C} = #{k : (R_k[j1], R_k[j2]) in C^rev}.

Derivation of the last two: for a fixed k, as t ranges over 0..m-1 the entry
c^t(R_k[j]) hits a symbol q exactly m/|orbit(q)| times if R_k[j] lies in orbit(q)
and never otherwise; likewise for pairs under the diagonal action.
"""
import sys, itertools, json


class CNF:
    def __init__(self):
        self.n = 0
        self.cls = []

    def new(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.cls.append(list(lits))

    def dimacs(self):
        out = ["p cnf %d %d" % (self.n, len(self.cls))]
        out += [" ".join(map(str, c)) + " 0" for c in self.cls]
        return "\n".join(out) + "\n"


def exactly_one(F, lits):
    F.add(*lits)
    for a, b in itertools.combinations(lits, 2):
        F.add(-a, -b)


def at_most_one(F, lits):
    for a, b in itertools.combinations(lits, 2):
        F.add(-a, -b)


def unary_count(F, lits):
    """Sequential counter: returns s[t] meaning 'at least t+1 of lits are true'."""
    K = len(lits)
    s = [[F.new() for _ in range(K)] for _ in range(K)]
    # s[i][t] : at least t+1 among lits[0..i]
    for i in range(K):
        for t in range(K):
            if i == 0:
                if t == 0:
                    F.add(-lits[0], s[0][0]); F.add(lits[0], -s[0][0])
                else:
                    F.add(-s[0][t])
            else:
                # s[i][t] <-> s[i-1][t] or (lits[i] and s[i-1][t-1] or (t==0 and lits[i]))
                F.add(-s[i - 1][t], s[i][t])
                if t == 0:
                    F.add(-lits[i], s[i][t])
                    F.add(s[i - 1][t], lits[i], -s[i][t])
                else:
                    F.add(-lits[i], -s[i - 1][t - 1], s[i][t])
                    F.add(s[i - 1][t], lits[i], -s[i][t])
                    F.add(s[i - 1][t], s[i - 1][t - 1], -s[i][t])
    return s[K - 1]


def exactly_k(F, lits, k):
    K = len(lits)
    if k < 0 or k > K:
        F.add()  # empty clause: infeasible
        return
    for S in itertools.combinations(lits, k + 1):
        F.add(*[-x for x in S])
    for S in itertools.combinations(lits, K - k + 1):
        F.add(*list(S))


def order_of(c):
    n = len(c); k = 1; q = list(c); idn = list(range(n))
    while q != idn:
        q = [c[x] for x in q]; k += 1
    return k


def orbits(c):
    n = len(c); seen = [False] * n; out = []
    for s in range(n):
        if seen[s]:
            continue
        o = []; x = s
        while not seen[x]:
            seen[x] = True; o.append(x); x = c[x]
        out.append(tuple(sorted(o)))
    return out


def pair_orbits(c, n):
    seen = set(); out = []
    for p in range(n):
        for q in range(n):
            if p == q or (p, q) in seen:
                continue
            o = []; a, b = p, q
            while (a, b) not in seen:
                seen.add((a, b)); o.append((a, b)); a, b = c[a], c[b]
            out.append(tuple(sorted(o)))
    return out


def build(n, lam, c, include_reflection=True):
    """`include_reflection=False` is used ONLY for discriminating controls:
    it drops the pairwise-reflection constraints, which must make an instance
    easier (never harder).  The default is the validated encoding."""
    m = order_of(c)
    L = lam * n
    assert L % m == 0, (L, m)
    K = L // m
    F = CNF()
    z = [[[F.new() for _ in range(n)] for _ in range(n)] for _ in range(K)]

    for k in range(K):
        for j in range(n):
            exactly_one(F, z[k][j])
        for s in range(n):
            exactly_one(F, [z[k][j][s] for j in range(n)])

    # column condition
    for O in orbits(c):
        num = lam * len(O)
        if num % m:
            F.add()  # infeasible restriction
            return F, z, K, m
        t = num // m
        for j in range(n):
            lits = []
            for k in range(K):
                y = F.new()
                for s in O:
                    F.add(-z[k][j][s], y)
                F.add(*([-y] + [z[k][j][s] for s in O]))
                lits.append(y)
            exactly_k(F, lits, t)

    # reflection condition
    if not include_reflection:
        return F, z, K, m
    POs = pair_orbits(c, n)
    idx = {}
    for i, C in enumerate(POs):
        for pr in C:
            idx[pr] = i
    rev = [idx[(C[0][1], C[0][0])] for C in POs]
    for j1 in range(n):
        for j2 in range(j1 + 1, n):
            u = [[F.new() for _ in POs] for _ in range(K)]
            for k in range(K):
                for i, C in enumerate(POs):
                    for (a, b) in C:
                        F.add(-z[k][j1][a], -z[k][j2][b], u[k][i])
                at_most_one(F, u[k])
            counts = {}
            for i in range(len(POs)):
                if rev[i] == i or rev[i] < i:
                    continue
                ci = counts.get(i) or unary_count(F, [u[k][i] for k in range(K)])
                cj = counts.get(rev[i]) or unary_count(F, [u[k][rev[i]] for k in range(K)])
                counts[i] = ci; counts[rev[i]] = cj
                for t in range(K):
                    F.add(-ci[t], cj[t]); F.add(ci[t], -cj[t])
    return F, z, K, m


def decode(model, z, c, n, lam, K, m):
    R = []
    for k in range(K):
        row = []
        for j in range(n):
            v = [s for s in range(n) if z[k][j][s] in model]
            assert len(v) == 1, (k, j, v)
            row.append(v[0])
        R.append(row)
    A = []
    for k in range(K):
        cur = list(R[k])
        for t in range(m):
            A.append([x + 1 for x in cur])
            cur = [c[x] for x in cur]
    return A


def parse_model(text):
    lits = set()
    for line in text.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                v = int(tok)
                if v > 0:
                    lits.add(v)
    return lits


if __name__ == "__main__":
    n = int(sys.argv[1]); lam = int(sys.argv[2])
    c = json.loads(sys.argv[3])          # 0-indexed images
    out = sys.argv[4]
    F, z, K, m = build(n, lam, c)
    open(out, "w").write(F.dimacs())
    meta = {"n": n, "lam": lam, "c": c, "K": K, "m": m,
            "vars": F.n, "clauses": len(F.cls),
            "zbase": z[0][0][0]}
    open(out + ".meta.json", "w").write(json.dumps(meta))
    print(json.dumps(meta))
