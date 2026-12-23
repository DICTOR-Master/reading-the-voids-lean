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
    ("Canon/Dehn2Poly.lean", "open scoped RealInnerProductSpace\nopen Set", ["sol"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]"),
    ("Canon/Dehn2Local.lean", "open scoped RealInnerProductSpace\nopen Set MeasureTheory Module TensorProduct",
     ["tcone", "linSpace", "wedgeSet", "wedgeAngle", "theta", "edgeAngle", "dehnSet"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]\n"
     "  [MeasurableSpace E] [BorelSpace E]"),
    ("Canon/Dehn2R3.lean", "open scoped RealInnerProductSpace", ["R3"], ""),
    ("Canon/Dehn4Similar.lean", "open scoped RealInnerProductSpace Pointwise\nopen Set MeasureTheory Measure Module TensorProduct",
     ["IsSimilarCopy"],
     "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]\n"
     "  [MeasurableSpace E] [BorelSpace E]"),
    ("OGAngles.lean", "open Polynomial", ["cHex", "cTP", "cKK"], ""),
    ("GenOG.lean", "open scoped RealInnerProductSpace Real\nopen Set Module", ["ogN", "ogB", "ogSet"], ""),
    ("GenCutOG.lean", "open scoped RealInnerProductSpace Real\nopen Set Module", ["cogN", "cogB", "cogSet"], ""),
    ("OGDehn.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set", ["cutOGSet"], ""),
    ("OGEdges.lean", "open scoped RealInnerProductSpace TensorProduct Pointwise\nopen Set Module MeasureTheory", ["edgeSet", "edgesAtAngle"],
     ""),
]

# (library file, the opens of its section, [(theorem, proof term in the library)])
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
]

HEADER = '''/-!
# Reading the Voids, Theorem 1: the OG and the cut OG have nonzero Dehn invariants, share their 120 hexagon-rim edges, and the obstruction lives only on the edges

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

**Sources.** DICTO, *Reading the Voids: Spherical Waves, Harmonics and Golden Bricks in the Gaps of a Packing*
(paper #96), Zenodo, version 4, doi:10.5281/zenodo.25417664: Theorem 1 and its statement in the abstract. The Dehn
invariant is M. Dehn's (Math. Ann. 55, 1901); its set-defined form is that of DICTO's *The Dehn Canon* (Palomar
PALOMAR-2026-11-20-000003). The OG is DICTO's. Every definition and statement is copied character for character from
the Lean library (namespaces `DehnCanon.Library` and `PacketsGen`, here `ReadingTheVoids`) by
`scripts/mk_challenge.py`; the comment before each group names its file. The Lean code was written with Claude
(Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out.append("public import Packets.OGEdges")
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
            out.append(f"  exact {proof}" if solution else "  sorry")
            out.append("")
        out += ["end", ""]
    out += ["end ReadingTheVoids", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
