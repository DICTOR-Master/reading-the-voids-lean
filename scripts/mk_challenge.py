#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean library (Packets/).

Every definition and every theorem statement is copied character for character from the library file named in the
comment before its group; the namespaces DehnCanon.Library and PacketsGen become ReadingTheVoids. Challenge.lean
proves nothing (each proof is `sorry`); Solution.lean is the same text with each proof taken from the library.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
P = ROOT / "Packets"


def block(fname, name):
    """The docstring and text of the declaration `name` in Packets/fname: up to the next blank line or docstring."""
    lines = (P / fname).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem) " + re.escape(name) + r"[ :{(]")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                start = i - 1
                while not lines[start].startswith("/--"):
                    start -= 1
            end = i + 1
            stops = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
                     "end ", "namespace ", "open ", "section")
            while end < len(lines) and lines[end].strip() != "" and not lines[end].startswith(stops):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    head, sep, _ = text.partition(" :=")
    if not sep:
        raise SystemExit(f"no := in {name}")
    return head


DEFS = [
    ("Canon/DehnCanon1.lean", "open Real TensorProduct", ["ratPi", "Angle", "DehnSpace", "edgeTerm"], ""),
    ("Canon/Dehn2Poly.lean", "open scoped RealInnerProductSpace\nopen Set", ["sol", "IsPoly"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]"),
    ("Canon/Dehn2Local.lean", "open scoped RealInnerProductSpace\nopen Set MeasureTheory Module TensorProduct",
     ["tcone", "linSpace", "wedgeSet", "wedgeAngle", "theta", "edgeAngle", "dehnSet"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]\n"
     "  [MeasurableSpace E] [BorelSpace E]"),
    ("Canon/Dehn2R3.lean", "open scoped RealInnerProductSpace", ["R3", "cubeN", "cubeSet"], ""),
    ("Canon/Dehn4Similar.lean", "open scoped RealInnerProductSpace Pointwise\nopen Set MeasureTheory Measure Module TensorProduct",
     ["IsSimilarCopy"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]\n"
     "  [MeasurableSpace E] [BorelSpace E]"),
    ("Canon/Dehn4Rational.lean", "open scoped RealInnerProductSpace", ["crZ", "crN"], ""),
    ("Canon/Dehn7Gold.lean", "open scoped RealInnerProductSpace Real",
     ["q5", "rtZ", "rtN", "gpF", "gpB", "goldProlateSet", "goF", "goB", "goldOblateSet", "rdSet"], ""),
    ("Canon/Dehn11Union.lean", "open scoped RealInnerProductSpace Real\nopen Set MeasureTheory Measure Module TensorProduct",
     ["ltcone", "invSpace", "thetaLoc", "edgeAngleLoc", "dehnLocal"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]\n"
     "  [MeasurableSpace E] [BorelSpace E]"),
    ("OGAngles.lean", "open Polynomial", ["cHex", "cTP", "cKK"], ""),
    ("GenOG.lean", "open scoped RealInnerProductSpace Real\nopen Set Module", ["ogN", "ogB", "ogSet"], ""),
    ("GenCutOG.lean", "open scoped RealInnerProductSpace Real\nopen Set Module", ["cogN", "cogB", "cogSet"], ""),
    ("OGDehn.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set", ["cutOGSet"], ""),
    ("OGEdges.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", ["edgeSet", "edgesAtAngle"],
     ""),
    ("Voronoi.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory",
     ["voronoi", "latticeOf", "roomAdaptor"], ""),
    ("BullHorns.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory",
     ["bullH", "bccSites", "bccHoles", "bullHorns"], ""),
]

# (library file, the opens of its section, [(theorem, proof term in the library, or PROOF and the proof lines)])
THEOREM_FILES = [
    ("OGDehn.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set", [
    ("og_dehn", "PacketsGen.og_dehn"),
    ("og_dehn_ne_zero", "PacketsGen.og_dehn_ne_zero"),
    ("cutOG_dehn", "PacketsGen.cutOG_dehn"),
    ("cutOG_dehn_ne_zero", "PacketsGen.cutOG_dehn_ne_zero"),
    ("og_similarCopy_dehn_ne_zero", "PacketsGen.og_similarCopy_dehn_ne_zero h"),
    ("cutOG_similarCopy_dehn_ne_zero", "PacketsGen.cutOG_similarCopy_dehn_ne_zero h"),
    ("og_paper_dehn_ne_zero", "PacketsGen.og_paper_dehn_ne_zero"),
    ("cutOG_paper_dehn_ne_zero", "PacketsGen.cutOG_paper_dehn_ne_zero"),
    ]),
    ("OGEdges.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", [
    ("shared_rim_edges", "PacketsGen.shared_rim_edges"),
    ("rim_edges_all", "PacketsGen.rim_edges_all"),
    ("og_obstruction_on_edges", "PacketsGen.og_obstruction_on_edges"),
    ("cutOG_obstruction_on_edges", "PacketsGen.cutOG_obstruction_on_edges"),
    ("og_dehn_on_edges", "PacketsGen.og_dehn_on_edges"),
    ("cutOG_dehn_on_edges", "PacketsGen.cutOG_dehn_on_edges"),
    ]),
    ("Voronoi.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", [
    ("voronoi_lattice", "PacketsGen.voronoi_lattice b c"),
    ("roomAdaptor_dehn", "PacketsGen.roomAdaptor_dehn b c hP hpack"),
    ]),
    ("Theorem2.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", [
    ("dehnLocal_convex", "PacketsGen.dehnLocal_convex hP"),
    ("og_roomAdaptor_dehn", "PacketsGen.og_roomAdaptor_dehn b c hQ hpack"),
    ("cutOG_roomAdaptor_dehn", "PacketsGen.cutOG_roomAdaptor_dehn b c hQ hpack"),
    ("no_zero_dissection", "PacketsGen.no_zero_dissection hA p hp hd h0"),
    ("no_rational_dissection", "PacketsGen.no_rational_dissection hA p hp hd hang"),
    ("og_network_packing", "PacketsGen.og_network_packing"),
    ("brick_dehn_zero", "PacketsGen.brick_dehn_zero h"),
    ("skin_dehn", "PacketsGen.skin_dehn hC hP hCd h0 hcov"),
    ("roomAdaptor_fills", "PacketsGen.roomAdaptor_fills b c P"),
    ]),
    ("OGIndependent.lean", "open scoped Real", [
    ("og_angles_independent", "PacketsGen.og_angles_independent a b c d e f h"),
    ("cutOG_pentagon_angle_independent", "PacketsGen.cutOG_pentagon_angle_independent a c d e f h"),
    ]),
    ("BullHorns.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", [
    ("bullHorns_dehn", """PROOF
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  have e2 : bccSites = PacketsGen.bccSites := rfl
  have e3 : (ogSet : Set R3) = PacketsGen.ogSet := rfl
  have e4 : bullHorns = PacketsGen.bullHorns := by
    unfold bullHorns PacketsGen.bullHorns
    rw [e1, e2, e3]
  rw [e4]
  exact PacketsGen.bullHorns_dehn"""),
    ]),
    ("BullVol.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", [
    ("og_volume", "PacketsGen.og_volume"),
    ("bcc_cell_volume", """PROOF
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  rw [e1]
  exact PacketsGen.bcc_cell_volume"""),
    ("bullHorns_volume", """PROOF
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  have e2 : bccSites = PacketsGen.bccSites := rfl
  have e3 : (ogSet : Set R3) = PacketsGen.ogSet := rfl
  have e4 : bullHorns = PacketsGen.bullHorns := by
    unfold bullHorns PacketsGen.bullHorns
    rw [e1, e2, e3]
  rw [e4]
  exact PacketsGen.bullHorns_volume"""),
    ]),
]

HEADER = '''/-!
# Reading the Voids, Theorems 1 and 2: the OG and the cut OG have nonzero Dehn invariants, their adaptors carry minus that invariant, or a third of it, and their angles are independent of the golden angles; the exact volumes of the OG and of the Bull-horns adaptor

**Informal statement.** The Dehn invariant `dehnSet P` is defined from the set `P` alone, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`, as in
DICTO's *The Dehn Canon*: at a point `x` of `P` the directions that stay in `P` form a cone (`tcone`); where the
directions `v` with `v` and `-v` both in it span a line `K` (`linSpace`), the angle at `x` is 2π times the share of the
unit disc of `Kᗮ` in the cone (`wedgeAngle`, a real number), taken modulo rational multiples of π (`theta`,
`edgeAngle`); `dehnSet P` sums, over the angle classes `θ`, the 1-dimensional Hausdorff measure of the points of class
`θ`, tensored with `θ`. `edgeTerm L θ` is `L ⊗ (θ mod ℚπ)`. A similar copy (`IsSimilarCopy P Q`) is `P` scaled by
`a > 0` and moved by an isometry (reflections allowed). An edge of a set `P` is an exposed segment (Mathlib's
`IsExposed`): a segment `[p, q]`, `p ≠ q`, on which some linear function takes its maximum over `P` and nowhere else in
`P`; `edgeSet P` is the union of the edges of `P`; `edgesAtAngle P α` is the set of the edges of `P` at every point
inside which `linSpace` is a line and the real angle `wedgeAngle` is `α` (the edges of dihedral angle `α`).

The OG (DICTO's Ogdoecontahedron, `ogSet`, 80 inequalities) and the cut OG (`cogSet`, also `cutOGSet`, 92
inequalities) are the solution sets of their face inequalities `⟪N k, x⟫ ≤ B k`, exact in ℚ(√5); the OG's corners
are those of the paper times 342, the cut OG's times 18. The hexagon-rim angle is `arccos(-cHex)`.

Theorem 1.
1. `og_dehn`: the OG's invariant is `60 · (54 + 6√5) ⊗ arccos(-cKK) + 120 · 38√3(√5 - 1) ⊗ arccos(-cHex)`
   (the paper's 60 kite–kite and 120 hexagon-rim edges).
2. `og_dehn_ne_zero` (**Theorem 1, the OG**): `dehnSet ogSet ≠ 0`.
3. `cutOG_dehn`: the cut OG's invariant is `120 · 2√3(√5 - 1) ⊗ arccos(-cHex) + 60 · 4 ⊗ arccos(-cTP)`
   (the paper's 120 hexagon-rim and 60 triangle–pentagon edges).
4. `cutOG_dehn_ne_zero` (**Theorem 1, the cut OG**): `dehnSet cogSet ≠ 0`.
5. `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`: the same for every similar copy;
   `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero`: in particular at the paper's scale.
6. `shared_rim_edges`: at the paper's scale (`ogSet` shrunk by 342, `cutOGSet` by 18) there are 120 different
   segments, each of length √3(√5 - 1)/9, each an edge of the OG and an edge of the cut OG, and at every point inside
   each of them both solids have the angle class `arccos(-cHex)`.
7. `rim_edges_all` (with 6, **they share their 120 hexagon-rim edges**): at the paper's scale the edges of the OG of
   dihedral angle `arccos(-cHex)` are the edges of the cut OG of that angle, and there are 120 of them.
8. `og_obstruction_on_edges`, `cutOG_obstruction_on_edges` (**the obstruction lives only on the edges**): every point
   where the solid's angle class is not zero lies on an edge of the solid.
9. `og_dehn_on_edges`, `cutOG_dehn_on_edges`: each Dehn invariant is the same sum taken over the points of the edges
   only.

Theorem 2. An adaptor is not convex, so its invariant is read near each point (`dehnLocal`, from DICTO's *The Dehn
Canon*, version 2): the cone at `x` is the set of directions that stay in the set for a short way (`ltcone`), its line
is the set of directions along which the cone is unchanged by translation (`invSpace`), and the angle is the same
sector share (`thetaLoc`, `edgeAngleLoc`); for a convex polytope (`IsPoly`: a bounded intersection of finitely many
half-spaces) `dehnLocal` is `dehnSet` (`dehnLocal_convex`). `voronoi S p` is the set of points at least as near to `p` as to every point of
`S`; `latticeOf b` is the lattice of the whole-number combinations of a basis `b`; `roomAdaptor b c P` is the Voronoi
cell of the room centre `c` among the centres `c + l` minus the open solids `l +ᵥ P`, `l` in the lattice. In the
body-centred double network, at the scale of `ogSet`, the OGs sit at the sites `bullH · (i, j, k)` with `i`, `j`, `k`
whole numbers all even or all odd (`bccSites`), `bullH = 76 + 76√5` (342 times the paper's `a/2 = 4φ/9`); the holes
(`bccHoles`) are the other points `bullH · (i, j, k)`; DICTO's Bull-horns OG adaptor `bullHorns` is the Voronoi cell of
the hole `(bullH, 0, 0)` among all holes minus the open OGs.
10. `voronoi_lattice`: for every lattice and every centre `c`, the Voronoi cell is a convex polytope of Dehn invariant
    zero whose lattice translates cover space with pairwise disjoint interiors.
11. `roomAdaptor_dehn` (**Theorem 2, lattice packings**): for every lattice packing of a convex polytope `P` and every
    room centre, `dehnLocal (roomAdaptor b c P) = -dehnSet P`.
12. `og_roomAdaptor_dehn`, `cutOG_roomAdaptor_dehn`: for every lattice packing of a similar copy `Q` of the OG, or of
    the cut OG, the room adaptor has invariant `-dehnSet Q`, and it is not zero.
13. `og_network_packing`: the OGs of the body-centred double network do not overlap.
14. `bullHorns_dehn` (**Theorem 2, the Bull-horns OG adaptor**): `dehnLocal bullHorns = -(1/3) • dehnSet ogSet`, and
    it is not zero.
15. `no_zero_dissection`, `no_rational_dissection` (**no dissection**): a set with `dehnLocal ≠ 0` is no finite union,
    with pairwise disjoint interiors, of convex polytopes of Dehn invariant zero; in particular of convex polytopes
    all of whose dihedral angles are rational multiples of π (angle class `edgeAngle` zero at every point). `brick_dehn_zero`: every similar
    copy of the prolate or oblate golden rhombohedron (`goldProlateSet`, `goldOblateSet`), of the cube (`cubeSet 1`)
    or of the rhombic dodecahedron (`rdSet 1`) has Dehn invariant zero.
16. `skin_dehn` (the Golden Skin, for every cluster): a finite cluster of convex polytopes of Dehn invariant zero,
    with pairwise disjoint interiors, that covers a convex polytope `P`, minus the open `P`, has invariant `-dehnSet P`.
17. `roomAdaptor_fills`: the lattice translates of the room adaptor, with the open solids, cover space.

The angles (the paper gives numerical evidence; here it is proved).
18. `og_angles_independent`: if `a · arccos(-cKK) + b · arccos(-cHex) + c · arccos(1/3) + d · arccos(1/√5)
    + e · arccos((3 - √5)/√(3(10 - 2√5))) + f · arccos((τ + 1)/(√3 √(τ + 2)))`, `τ = (1 + √5)/2`, with rational
    `a`, …, `f`, is a rational multiple of π, then `a = 0` and `b = 0`: the two angles of the OG are independent of
    π, of the tetrahedron's angle `arccos(1/3)`, of `arccos(1/√5)` (π minus the dodecahedron's angle) and of the
    paper's golden angles δ (the fifth angle; its cosine equals `(τ - 1)/(√3 √(τ + 2))`) and β (the sixth).
19. `cutOG_pentagon_angle_independent`: the same for the pentagon-edge angle `arccos(-cTP)` of the cut OG.

The volumes (Mathlib's Lebesgue measure `MeasureTheory.volume` of the sets themselves).
20. `og_volume`: `ogSet` has volume `32230080√5 - 25992000`; at the paper's scale (`ogSet` over 342) the OG has volume
    `(1240√5 - 1000)/1539` ≈ 1.151868.
21. `bcc_cell_volume`: the Voronoi cell of the hole `(bullH, 0, 0)` among all holes has volume `(4/3) bullH³`, a
    third of the volume `4 bullH³` of the body-centred double network per OG.
22. `bullHorns_volume` (**the volume of the Bull-horns OG adaptor**): `(4 bullH³ - vol OG)/3`; at the paper's scale
    `(18728 - 6296√5)/41553` ≈ 0.111898, the paper's value.

**Sources.** DICTO, *Reading the Voids: Spherical Waves, Harmonics and Golden Bricks in the Gaps of a Packing*
(paper #96), Zenodo, version 4, doi:10.5281/zenodo.25417664: Theorems 1 and 2 and their statements in the abstract.
The Dehn invariant is M. Dehn's (Math. Ann. 55, 1901); its set-defined form, the reading for sets that are not convex
and its additivity are those of DICTO's *The Dehn Canon* (Palomar PALOMAR-2026-11-20-000003). Voronoi cells are
G. Voronoi's (J. reine angew. Math. 134, 1908). The independence of the angles is proved by the method of
J. H. Conway, C. Radin and L. Sadun (Discrete Comput. Geom. 22, 1999), at a prime above 109. The OG, the body-centred double network and the Bull-horns adaptor
are DICTO's. Every definition and statement is copied character for character from the Lean library (namespaces
`DehnCanon.Library` and `PacketsGen`, here `ReadingTheVoids`) by `scripts/mk_challenge.py`; the comment before each
group names its file. The Lean code was written with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import Packets.Theorem2", "public import Packets.BullVol"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace ReadingTheVoids", ""]
    for fname, opens, names, variables in DEFS:
        out += [f"-- from {fname.split('/')[-1]}", "section"]
        if opens:
            out.append(opens)
        out.append("")
        if variables:
            out += [variables, ""]
        for n in names:
            out += block(fname, n) + [""]
        out += ["end", ""]
    for fname, opens, theorems in THEOREM_FILES:
        out += [f"-- from {fname}", "section"] + opens.split("\n") + [""]
        for name, proof in theorems:
            out.append(statement(fname, name) + " := by")
            if not solution:
                out.append("  sorry")
            elif proof.startswith("PROOF\n"):
                out.append(proof[len("PROOF\n"):])
            else:
                out.append(f"  exact {proof}")
            out.append("")
        out += ["end", ""]
    out += ["end ReadingTheVoids", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
