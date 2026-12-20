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
]

THEOREMS = [
    ("og_dehn", "PacketsGen.og_dehn"),
    ("og_dehn_ne_zero", "PacketsGen.og_dehn_ne_zero"),
    ("cutOG_dehn", "PacketsGen.cutOG_dehn"),
    ("cutOG_dehn_ne_zero", "PacketsGen.cutOG_dehn_ne_zero"),
    ("og_similarCopy_dehn_ne_zero", "PacketsGen.og_similarCopy_dehn_ne_zero h"),
    ("cutOG_similarCopy_dehn_ne_zero", "PacketsGen.cutOG_similarCopy_dehn_ne_zero h"),
    ("og_paper_dehn_ne_zero", "PacketsGen.og_paper_dehn_ne_zero"),
    ("cutOG_paper_dehn_ne_zero", "PacketsGen.cutOG_paper_dehn_ne_zero"),
]

HEADER = '''/-!
# Reading the Voids, Theorem 1: the OG and the cut OG have nonzero Dehn invariants

**Informal statement.** The Dehn invariant `dehnSet P` is defined from the set `P` alone, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`, as in
DICTO's *The Dehn Canon*: at a point `x` of `P` the directions that stay in `P` form a cone (`tcone`); where the
directions `v` with `v` and `-v` both in it span a line `K` (`linSpace`), the angle at `x` is 2π times the share of the
unit disc of `Kᗮ` in the cone (`wedgeAngle`), taken modulo rational multiples of π (`theta`, `edgeAngle`); `dehnSet P`
sums, over the angle classes `θ`, the 1-dimensional Hausdorff measure of the points of class `θ`, tensored with `θ`.
`edgeTerm L θ` is `L ⊗ (θ mod ℚπ)`. A similar copy (`IsSimilarCopy P Q`) is `P` scaled by `a > 0` and moved by an
isometry (reflections allowed).

The OG (DICTO's Ogdoecontahedron, `ogSet`, 80 faces) and the cut OG (`cogSet`, also `cutOGSet`, 92 faces) are the
solution sets of their face inequalities `⟪N k, x⟫ ≤ B k`, exact in ℚ(√5); the OG's corners are those of the paper
times 342, the cut OG's times 18.

1. `og_dehn`: the OG's invariant is 60 kite–kite edges of length 54 + 6√5 at the angle `arccos(-cKK)` plus 120
   kite–hexagon (hexagon-rim) edges of length 38√3(√5 - 1) at `arccos(-cHex)`.
2. `og_dehn_ne_zero` (**Theorem 1, the OG**): `dehnSet ogSet ≠ 0`.
3. `cutOG_dehn`: the cut OG's invariant is 120 hexagon-rim edges of length 2√3(√5 - 1) at `arccos(-cHex)` plus 60
   triangle–pentagon edges of length 4 at `arccos(-cTP)`.
4. `cutOG_dehn_ne_zero` (**Theorem 1, the cut OG**): `dehnSet cogSet ≠ 0`.
5. `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`: the same for every similar copy;
   `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero`: in particular at the paper's scale.

**Sources.** DICTO, *Reading the Voids: Spherical Waves, Harmonics and Golden Bricks in the Gaps of a Packing*
(paper #96), Zenodo, version 4, doi:10.5281/zenodo.25417664: Theorem 1. The Dehn invariant is M. Dehn's (Math. Ann. 55,
1901); its set-defined form is that of DICTO's *The Dehn Canon* (Palomar PALOMAR-2026-11-20-000003). The OG is
DICTO's. Every definition and statement is copied character for character from the Lean library (namespaces
`DehnCanon.Library` and `PacketsGen`, here `ReadingTheVoids`) by `scripts/mk_challenge.py`; the comment before each
group names its file. The Lean code was written with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out.append("public import Packets.OGDehn")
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
    out += ["-- from OGDehn.lean", "section",
            "open scoped RealInnerProductSpace TensorProduct Pointwise", "open Set", ""]
    for name, proof in THEOREMS:
        out.append(statement("OGDehn.lean", name) + " := by")
        out.append(f"  exact {proof}" if solution else "  sorry")
        out.append("")
    out += ["end", "", "end ReadingTheVoids", ""]
    return "\n".join(out)


(ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
(ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
print("wrote Challenge.lean and Solution.lean")
