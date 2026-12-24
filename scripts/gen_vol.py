# Generator of Packets/GenVol.lean: face-fan volume certificates (Packets/VolCert.lean) for the OG (codes read from
# Packets/GenOG.lean) and for the centred cell of the body-centred network. Exact arithmetic in Z[sqrt5] and
# Q(sqrt5); every fact is checked here first and again by Lean. Run from the repository root:
#   python3 scripts/gen_vol.py Packets/GenOG.lean scripts/gen_vol.tpl > Packets/GenVol.lean
import re, sys, math
from fractions import Fraction as Fr

class Q5:
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a, s.b = Fr(a), Fr(b)
    def __add__(s, o): return Q5(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Q5(s.a - o.a, s.b - o.b)
    def __neg__(s): return Q5(-s.a, -s.b)
    def __mul__(s, o): return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    def inv(s):
        n = s.a * s.a - 5 * s.b * s.b
        return Q5(s.a / n, -s.b / n)
    def __truediv__(s, o): return s * o.inv()
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def iszero(s): return s.a == 0 and s.b == 0
    def fl(s): return float(s.a) + float(s.b) * math.sqrt(5)
    def sign(s):
        a, b = s.a, s.b
        if a >= 0 and b >= 0: return 1 if (a > 0 or b > 0) else 0
        if a <= 0 and b <= 0: return -1
        if a > 0: return 1 if a * a > 5 * b * b else -1
        return 1 if 5 * b * b > a * a else -1
    def code(s):
        assert s.a.denominator == 1 and s.b.denominator == 1
        return "(%d, %d)" % (s.a, s.b)

def dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def cross(u, v): return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
def det(u, v, w): return dot(u, cross(v, w))

def fan(name, N, B, P, F, K):
    L, G, Mn, Md = [], [], [], []
    T = Q5(0)
    for j in range(F):
        vs = [p for p in range(K) if dot(N[j], P[p]) == B[j]]
        assert len(vs) >= 3
        n = [c.fl() for c in N[j]]
        pts = {p: [c.fl() for c in P[p]] for p in vs}
        cen = [sum(pts[p][t] for p in vs) / len(vs) for t in range(3)]
        e1 = [pts[vs[0]][t] - cen[t] for t in range(3)]
        e2 = [n[1] * e1[2] - n[2] * e1[1], n[2] * e1[0] - n[0] * e1[2], n[0] * e1[1] - n[1] * e1[0]]
        def ang(p):
            d = [pts[p][t] - cen[t] for t in range(3)]
            return math.atan2(sum(d[t] * e2[t] for t in range(3)) / math.sqrt(sum(c * c for c in n)),
                              sum(d[t] * e1[t] for t in range(3)))
        vs.sort(key=ang)
        if det(P[vs[0]], P[vs[1]], P[vs[2]]).sign() < 0: vs = [vs[0]] + vs[:0:-1]
        m = len(vs)
        for k in range(1, m - 1):
            d = det(P[vs[0]], P[vs[k]], P[vs[k + 1]]); assert d.sign() > 0; T = T + d
        for l in range(m):
            for i in range(1, l): assert det(P[vs[0]], P[vs[i]], P[vs[l]]).sign() >= 0
        gs, mns, mds = [], [], []
        for k in range(m):
            p, q = vs[k], vs[(k + 1) % m]
            cand = [g for g in range(F) if g != j and dot(N[g], P[p]) == B[g] and dot(N[g], P[q]) == B[g]]
            assert len(cand) == 1, (j, k, cand)
            g = cand[0]
            c = cross(P[p], P[q])
            W = [B[g] * N[j][t] - B[j] * N[g][t] for t in range(3)]
            t0 = [t for t in range(3) if not W[t].iszero()][0]
            mu = c[t0] / W[t0]
            for t in range(3): assert mu * W[t] == c[t]
            assert mu.sign() > 0
            den = math.lcm(mu.a.denominator, mu.b.denominator)
            gs.append(g); mns.append(Q5(mu.a * den, mu.b * den)); mds.append(den)
        L.append(vs); G.append(gs); Mn.append(mns); Md.append(mds)
    for p in range(K):
        for i in range(F): assert (B[i] - dot(N[i], P[p])).sign() >= 0
    for j in range(F):
        assert B[j].sign() > 0
        for j2 in range(F):
            if j != j2: assert any(not (B[j2] * N[j][t] - B[j] * N[j2][t]).iszero() for t in range(3))
    def rows(xs, f, per=1):
        return ",\n    ".join("[" + ", ".join(f(x) for x in r) + "]" for r in xs)
    o = []
    o.append("/-- The corners of each face in order (seen from outside, anticlockwise). -/")
    o.append("def %sFanL : Fin %d → List (Fin %d) :=\n  ![%s]" % (name, F, K, rows(L, str)))
    o.append("/-- The face across each edge of each face. -/")
    o.append("def %sFanGL : Fin %d → List (Fin %d) :=\n  ![%s]" % (name, F, F, rows(G, str)))
    o.append("/-- The multipliers of the edge identities (numerators and denominators). -/")
    o.append("def %sFanML : Fin %d → List Zd :=\n  ![%s]" % (name, F, rows(Mn, lambda x: x.code())))
    o.append("def %sFanDL : Fin %d → List ℕ :=\n  ![%s]" % (name, F, rows(Md, str)))
    o.append("def %sFanG (j : Fin %d) (k : ℕ) : Fin %d := (%sFanGL j).getD k 0" % (name, F, F, name))
    o.append("def %sFanM (j : Fin %d) (k : ℕ) : Zd := (%sFanML j).getD k (0, 0)" % (name, F, name))
    o.append("def %sFanD (j : Fin %d) (k : ℕ) : ℕ := (%sFanDL j).getD k 0" % (name, F, name))
    return "\n".join(o), T

src = open(sys.argv[1]).read()
def ints(nm):
    m = re.search(r"def %s : List ℤ :=\s*\[(.*?)\]" % nm, src, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(",")]
Nc = ints("ogNcL0") + ints("ogNcL1"); Bc = ints("ogBcL"); Pc = ints("ogPcL0") + ints("ogPcL1") + ints("ogPcL2")
assert len(Nc) == 480 and len(Bc) == 160 and len(Pc) == 612
N = [[Q5(Nc[6 * i + 2 * t], Nc[6 * i + 2 * t + 1]) for t in range(3)] for i in range(80)]
B = [Q5(Bc[2 * i], Bc[2 * i + 1]) for i in range(80)]
P = [[Q5(Pc[6 * i + 2 * t], Pc[6 * i + 2 * t + 1]) for t in range(3)] for i in range(102)]
ogtxt, ogT = fan("og", N, B, P, 80, 102)

# the centred cell: |y|, |z| <= h/2, |x| + |y| <= h, |x| + |z| <= h, with h = 76 + 76 sqrt5
z, one, h, hh = Q5(0), Q5(1), Q5(76, 76), Q5(38, 38)
cN, cB = [], []
for s in (1, -1):
    cN.append([z, Q5(s), z]); cB.append(hh)
    cN.append([z, z, Q5(s)]); cB.append(hh)
for s in (1, -1):
    for t in (1, -1):
        cN.append([Q5(s), Q5(t), z]); cB.append(h)
        cN.append([Q5(s), z, Q5(t)]); cB.append(h)
cP = [[h, z, z], [-h, z, z]]
for s in (1, -1):
    for t in (1, -1):
        for u in (1, -1):
            cP.append([Q5(s) * hh, Q5(t) * hh, Q5(u) * hh])
celltxt, cT = fan("cell", cN, cB, cP, 12, 10)
def vec(v): return "![" + ", ".join(c.code() for c in v) + "]"
celldefs = "/-- The centred cell: outward normals, offsets and corners. -/\ndef cellNc : Fin 12 → V3 :=\n  ![%s]\ndef cellBc : Fin 12 → Zd :=\n  ![%s]\ndef cellPc : Fin 10 → V3 :=\n  ![%s]" % (
    ",\n    ".join(vec(v) for v in cN), ", ".join(c.code() for c in cB), ",\n    ".join(vec(v) for v in cP))
print(open(sys.argv[2]).read().replace("@OG@", ogtxt).replace("@OGT@", ogT.code()).replace("@CELLDEFS@", celldefs)
      .replace("@CELL@", celltxt).replace("@CELLT@", cT.code()), end="")
sys.stderr.write("og T = %s  vol = %.6f ; cell T = %s vol = %.6f\n" % (ogT.code(), ogT.fl() / 6, cT.code(), cT.fl() / 6))
