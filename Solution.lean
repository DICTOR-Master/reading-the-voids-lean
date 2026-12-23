module

public import Mathlib
public import Packets.OGEdges

@[expose] public section

/-!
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
-/

namespace ReadingTheVoids

-- from DehnCanon1.lean
section
open Real TensorProduct

/-- The rational multiples of π, a ℚ-subspace of ℝ. -/
noncomputable def ratPi : Submodule ℚ ℝ := Submodule.span ℚ {π}

/-- Angles modulo rational multiples of π. -/
abbrev Angle := ℝ ⧸ ratPi

/-- Where Dehn invariants live. -/
abbrev DehnSpace := ℝ ⊗[ℚ] Angle

/-- One edge: length `L`, interior dihedral angle `θ`. -/
noncomputable def edgeTerm (L θ : ℝ) : DehnSpace := L ⊗ₜ[ℚ] (Submodule.Quotient.mk θ : Angle)

end

-- from Dehn2Poly.lean
section
open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The solution set of a system of linear inequalities `⟪a i, x⟫ ≤ b i`. -/
def sol {ι : Type} (a : ι → E) (b : ι → ℝ) : Set E := {x | ∀ i, ⟪a i, x⟫ ≤ b i}

end

-- from Dehn2Local.lean
section
open scoped RealInnerProductSpace
open Set MeasureTheory Module TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cone of directions that stay in `P` near the point `x` of `P` (empty when `x ∉ P`). -/
def tcone (P : Set E) (x : E) : Set E := {v | x ∈ P ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P}

/-- The span of the directions `v` of a cone for which `-v` is in the cone too. -/
def linSpace (T : Set E) : Submodule ℝ E := Submodule.span ℝ {v | v ∈ T ∧ -v ∈ T}

/-- The part of the cone `T` inside the open unit disc of the space perpendicular to `K`. -/
def wedgeSet (T : Set E) (K : Submodule ℝ E) : Set Kᗮ := {w | (w : E) ∈ T ∧ ‖w‖ < 1}

/-- The angle of the cone `T` around the line `K`: 2π × area(T ∩ unit disc of Kᗮ) / area(unit disc of Kᗮ). -/
noncomputable def wedgeAngle (T : Set E) (K : Submodule ℝ E) : ℝ :=
  2 * Real.pi * ((volume (wedgeSet T K)).toReal / (volume (Metric.ball (0 : Kᗮ) 1)).toReal)

/-- The angle class in ℝ/ℚπ of a cone: its angle around `linSpace` when that is a line, else 0. -/
noncomputable def theta (T : Set E) : Angle :=
  if finrank ℝ (linSpace T) = 1 then Submodule.Quotient.mk (wedgeAngle T (linSpace T)) else 0

/-- The dihedral angle class of the set `P` at the point `x` (0 unless `x` is an edge point). -/
noncomputable def edgeAngle (P : Set E) (x : E) : Angle := theta (tcone P x)

/-- **The Dehn invariant of a set**, in ℝ ⊗[ℚ] (ℝ/ℚπ): Σ over angle classes θ of length{edge points with class θ} ⊗ θ. -/
noncomputable def dehnSet (P : Set E) : DehnSpace :=
  ∑ᶠ θ : Angle, (μH[1] {x | edgeAngle P x = θ}).toReal ⊗ₜ[ℚ] θ

end

-- from Dehn2R3.lean
section
open scoped RealInnerProductSpace

/-- Coordinate 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

end

-- from Dehn4Similar.lean
section
open scoped RealInnerProductSpace Pointwise
open Set MeasureTheory Measure Module TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Q` is a similar copy of `P`: `P` scaled by a factor `a > 0` and then moved by an isometry of the space
(rotation, translation, reflection). Any size, any position. -/
def IsSimilarCopy (P Q : Set E) : Prop := ∃ a : ℝ, 0 < a ∧ ∃ g : E ≃ᵃⁱ[ℝ] E, Q = g '' (a • P)

end

-- from OGAngles.lean
section
open Polynomial

/-- Cosine of the outer-normal angle at a hexagon-rim edge (OG and cut OG): `c² = (51 + 18√5)/109`. -/
noncomputable def cHex : ℝ := √((51 + 18 * √5) / 109)

/-- At a triangle–pentagon edge of the cut OG: `c² = (445 + 16√5)/545`. -/
noncomputable def cTP : ℝ := √((445 + 16 * √5) / 545)

/-- At a kite–kite edge of the OG: `c = (80 + 9√5)/109`. -/
noncomputable def cKK : ℝ := (80 + 9 * √5) / 109

end

-- from GenOG.lean
section
open scoped RealInnerProductSpace Real
open Set Module

/-- Outward face normals. -/
noncomputable def ogN : Fin 80 → R3 :=
  ![!₂[0, (3 - 3 * √5), (-3 + √5)], !₂[(-23 - 11 * √5), (-18 - 2 * √5), (-7 - 5 * √5)], !₂[0, (-21 - 15 * √5), (9 + √5)], !₂[(1 + √5), (-6 + 2 * √5), (-1 + √5)],
    !₂[(-3 + 3 * √5), (-3 + √5), 0], !₂[(-1 + √5), (-1 - √5), (6 - 2 * √5)], !₂[(3 - √5), 0, (3 - 3 * √5)], !₂[(6 - 2 * √5), (1 - √5), (-1 - √5)],
    !₂[(18 + 2 * √5), (7 + 5 * √5), (-23 - 11 * √5)], !₂[(-5 + √5), (3 - √5), (2 - 2 * √5)], !₂[(-6 + 2 * √5), (-1 + √5), (-1 - √5)], !₂[0, (-4 + 2 * √5), (1 - √5)],
    !₂[(-5 + √5), (-3 + √5), (2 - 2 * √5)], !₂[(-3 + √5), (-3 + √5), (-3 + √5)], !₂[(1 - √5), (-1 - √5), (-6 + 2 * √5)], !₂[(-3 + √5), 0, (3 - 3 * √5)],
    !₂[(-6 + 2 * √5), (1 - √5), (-1 - √5)], !₂[0, (4 - 2 * √5), (1 - √5)], !₂[(3 - √5), (2 - 2 * √5), (-5 + √5)], !₂[(-9 - √5), (-14 - 10 * √5), (-25 - 7 * √5)],
    !₂[(3 - 3 * √5), (-3 + √5), 0], !₂[(-6 + 2 * √5), (1 - √5), (1 + √5)], !₂[(1 - √5), 0, (4 - 2 * √5)], !₂[(3 - 3 * √5), (3 - √5), 0],
    !₂[(9 + √5), (-14 - 10 * √5), (25 + 7 * √5)], !₂[(23 + 11 * √5), (-18 - 2 * √5), (-7 - 5 * √5)], !₂[(14 + 10 * √5), (25 + 7 * √5), (9 + √5)], !₂[(-1 - √5), (-6 + 2 * √5), (-1 + √5)],
    !₂[(4 - 2 * √5), (1 - √5), 0], !₂[(2 - 2 * √5), (-5 + √5), (-3 + √5)], !₂[(-14 - 10 * √5), (-25 - 7 * √5), (9 + √5)], !₂[(-3 + √5), (-3 + √5), (3 - √5)],
    !₂[(-3 + √5), (2 - 2 * √5), (5 - √5)], !₂[(-7 - 5 * √5), (-23 - 11 * √5), (18 + 2 * √5)], !₂[(-23 - 11 * √5), (18 + 2 * √5), (-7 - 5 * √5)], !₂[(-5 + √5), (-3 + √5), (-2 + 2 * √5)],
    !₂[(1 - √5), 0, (-4 + 2 * √5)], !₂[(-9 - √5), 0, (21 + 15 * √5)], !₂[(2 - 2 * √5), (5 - √5), (-3 + √5)], !₂[(-1 + √5), 0, (-4 + 2 * √5)],
    !₂[(23 + 11 * √5), (18 + 2 * √5), (7 + 5 * √5)], !₂[0, (4 - 2 * √5), (-1 + √5)], !₂[(9 + √5), 0, (21 + 15 * √5)], !₂[(3 - √5), (-3 + √5), (3 - √5)],
    !₂[(5 - √5), (-3 + √5), (-2 + 2 * √5)], !₂[(6 - 2 * √5), (1 - √5), (1 + √5)], !₂[(3 - √5), (-3 + √5), (-3 + √5)], !₂[(7 + 5 * √5), (-23 - 11 * √5), (-18 - 2 * √5)],
    !₂[(25 + 7 * √5), (-9 - √5), (-14 - 10 * √5)], !₂[(5 - √5), (3 - √5), (2 - 2 * √5)], !₂[(-1 + √5), 0, (4 - 2 * √5)], !₂[(21 + 15 * √5), (9 + √5), 0],
    !₂[(3 - √5), (3 - √5), (-3 + √5)], !₂[(14 + 10 * √5), (25 + 7 * √5), (-9 - √5)], !₂[(23 + 11 * √5), (18 + 2 * √5), (-7 - 5 * √5)], !₂[(3 - √5), (-2 + 2 * √5), (-5 + √5)],
    !₂[(-1 + √5), (1 + √5), (-6 + 2 * √5)], !₂[0, (-3 + 3 * √5), (-3 + √5)], !₂[(-1 - √5), (6 - 2 * √5), (-1 + √5)], !₂[(-25 - 7 * √5), (9 + √5), (14 + 10 * √5)],
    !₂[(-4 + 2 * √5), (-1 + √5), 0], !₂[(-1 + √5), (1 + √5), (6 - 2 * √5)], !₂[(3 - √5), (-2 + 2 * √5), (5 - √5)], !₂[0, (-3 + 3 * √5), (3 - √5)],
    !₂[(3 - √5), (3 - √5), (3 - √5)], !₂[(18 + 2 * √5), (7 + 5 * √5), (23 + 11 * √5)], !₂[(5 - √5), (3 - √5), (-2 + 2 * √5)], !₂[(-4 + 2 * √5), (1 - √5), 0],
    !₂[(-2 + 2 * √5), (-5 + √5), (3 - √5)], !₂[(14 + 10 * √5), (-25 - 7 * √5), (-9 - √5)], !₂[(-3 + √5), (3 - √5), (-3 + √5)], !₂[(-3 + √5), (-2 + 2 * √5), (-5 + √5)],
    !₂[(1 - √5), (1 + √5), (-6 + 2 * √5)], !₂[(-18 - 2 * √5), (7 + 5 * √5), (23 + 11 * √5)], !₂[0, (-4 + 2 * √5), (-1 + √5)], !₂[(-3 + √5), (-2 + 2 * √5), (5 - √5)],
    !₂[(-3 + √5), (3 - √5), (3 - √5)], !₂[(-14 - 10 * √5), (25 + 7 * √5), (9 + √5)], !₂[(4 - 2 * √5), (-1 + √5), 0], !₂[(-7 - 5 * √5), (23 + 11 * √5), (18 + 2 * √5)]]

/-- Offsets. -/
noncomputable def ogB : Fin 80 → ℝ := ![(-684 + 684 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-684 + 684 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (-684 + 684 * √5), (-228 + 228 * √5), (4788 + 3420 * √5), (-228 + 228 * √5), (4788 + 3420 * √5)]

/-- The solid. -/
def ogSet : Set R3 := sol ogN ogB

end

-- from GenCutOG.lean
section
open scoped RealInnerProductSpace Real
open Set Module

/-- Outward face normals. -/
noncomputable def cogN : Fin 92 → R3 :=
  ![!₂[0, (3 - 3 * √5), (-3 + √5)], !₂[(-23 - 11 * √5), (-18 - 2 * √5), (-7 - 5 * √5)], !₂[0, (-21 - 15 * √5), (9 + √5)], !₂[(1 + √5), (-6 + 2 * √5), (-1 + √5)],
    !₂[(-3 + 3 * √5), (-3 + √5), 0], !₂[(-1 + √5), (-1 - √5), (6 - 2 * √5)], !₂[(3 - √5), 0, (3 - 3 * √5)], !₂[(6 - 2 * √5), (1 - √5), (-1 - √5)],
    !₂[(18 + 2 * √5), (7 + 5 * √5), (-23 - 11 * √5)], !₂[(-5 + √5), (3 - √5), (2 - 2 * √5)], !₂[(-6 + 2 * √5), (-1 + √5), (-1 - √5)], !₂[0, (-4 + 2 * √5), (1 - √5)],
    !₂[(-5 + √5), (-3 + √5), (2 - 2 * √5)], !₂[(-3 + √5), (-3 + √5), (-3 + √5)], !₂[(1 - √5), (-1 - √5), (-6 + 2 * √5)], !₂[(-3 + √5), 0, (3 - 3 * √5)],
    !₂[(-6 + 2 * √5), (1 - √5), (-1 - √5)], !₂[0, (4 - 2 * √5), (1 - √5)], !₂[(3 - √5), (2 - 2 * √5), (-5 + √5)], !₂[(-9 - √5), (-14 - 10 * √5), (-25 - 7 * √5)],
    !₂[(3 - 3 * √5), (-3 + √5), 0], !₂[(-6 + 2 * √5), (1 - √5), (1 + √5)], !₂[(1 - √5), 0, (4 - 2 * √5)], !₂[(3 - 3 * √5), (3 - √5), 0],
    !₂[(9 + √5), (-14 - 10 * √5), (25 + 7 * √5)], !₂[(23 + 11 * √5), (-18 - 2 * √5), (-7 - 5 * √5)], !₂[(14 + 10 * √5), (25 + 7 * √5), (9 + √5)], !₂[(-1 - √5), (-6 + 2 * √5), (-1 + √5)],
    !₂[(4 - 2 * √5), (1 - √5), 0], !₂[(2 - 2 * √5), (-5 + √5), (-3 + √5)], !₂[(-14 - 10 * √5), (-25 - 7 * √5), (9 + √5)], !₂[(-3 + √5), (-3 + √5), (3 - √5)],
    !₂[(-3 + √5), (2 - 2 * √5), (5 - √5)], !₂[(-7 - 5 * √5), (-23 - 11 * √5), (18 + 2 * √5)], !₂[(-23 - 11 * √5), (18 + 2 * √5), (-7 - 5 * √5)], !₂[(-5 + √5), (-3 + √5), (-2 + 2 * √5)],
    !₂[(1 - √5), 0, (-4 + 2 * √5)], !₂[(-9 - √5), 0, (21 + 15 * √5)], !₂[(2 - 2 * √5), (5 - √5), (-3 + √5)], !₂[(-1 + √5), 0, (-4 + 2 * √5)],
    !₂[(23 + 11 * √5), (18 + 2 * √5), (7 + 5 * √5)], !₂[0, (4 - 2 * √5), (-1 + √5)], !₂[(9 + √5), 0, (21 + 15 * √5)], !₂[(3 - √5), (-3 + √5), (3 - √5)],
    !₂[(5 - √5), (-3 + √5), (-2 + 2 * √5)], !₂[(6 - 2 * √5), (1 - √5), (1 + √5)], !₂[(3 - √5), (-3 + √5), (-3 + √5)], !₂[(7 + 5 * √5), (-23 - 11 * √5), (-18 - 2 * √5)],
    !₂[(25 + 7 * √5), (-9 - √5), (-14 - 10 * √5)], !₂[(5 - √5), (3 - √5), (2 - 2 * √5)], !₂[(-1 + √5), 0, (4 - 2 * √5)], !₂[(21 + 15 * √5), (9 + √5), 0],
    !₂[(3 - √5), (3 - √5), (-3 + √5)], !₂[(14 + 10 * √5), (25 + 7 * √5), (-9 - √5)], !₂[(23 + 11 * √5), (18 + 2 * √5), (-7 - 5 * √5)], !₂[(3 - √5), (-2 + 2 * √5), (-5 + √5)],
    !₂[(-1 + √5), (1 + √5), (-6 + 2 * √5)], !₂[0, (-3 + 3 * √5), (-3 + √5)], !₂[(-1 - √5), (6 - 2 * √5), (-1 + √5)], !₂[(-25 - 7 * √5), (9 + √5), (14 + 10 * √5)],
    !₂[(-4 + 2 * √5), (-1 + √5), 0], !₂[(-1 + √5), (1 + √5), (6 - 2 * √5)], !₂[(3 - √5), (-2 + 2 * √5), (5 - √5)], !₂[0, (-3 + 3 * √5), (3 - √5)],
    !₂[(3 - √5), (3 - √5), (3 - √5)], !₂[(18 + 2 * √5), (7 + 5 * √5), (23 + 11 * √5)], !₂[(5 - √5), (3 - √5), (-2 + 2 * √5)], !₂[(-4 + 2 * √5), (1 - √5), 0],
    !₂[(-2 + 2 * √5), (-5 + √5), (3 - √5)], !₂[(14 + 10 * √5), (-25 - 7 * √5), (-9 - √5)], !₂[(-3 + √5), (3 - √5), (-3 + √5)], !₂[(-3 + √5), (-2 + 2 * √5), (-5 + √5)],
    !₂[(1 - √5), (1 + √5), (-6 + 2 * √5)], !₂[(-18 - 2 * √5), (7 + 5 * √5), (23 + 11 * √5)], !₂[0, (-4 + 2 * √5), (-1 + √5)], !₂[(-3 + √5), (-2 + 2 * √5), (5 - √5)],
    !₂[(-3 + √5), (3 - √5), (3 - √5)], !₂[(-14 - 10 * √5), (25 + 7 * √5), (9 + √5)], !₂[(4 - 2 * √5), (-1 + √5), 0], !₂[(-7 - 5 * √5), (23 + 11 * √5), (18 + 2 * √5)],
    !₂[0, (-9 - √5), (-2 + 4 * √5)], !₂[(9 + √5), (-2 + 4 * √5), 0], !₂[(2 - 4 * √5), 0, (9 + √5)], !₂[(-9 - √5), (2 - 4 * √5), 0],
    !₂[(-2 + 4 * √5), 0, (9 + √5)], !₂[(-2 + 4 * √5), 0, (-9 - √5)], !₂[(-9 - √5), (-2 + 4 * √5), 0], !₂[(9 + √5), (2 - 4 * √5), 0],
    !₂[0, (-9 - √5), (2 - 4 * √5)], !₂[0, (9 + √5), (-2 + 4 * √5)], !₂[0, (9 + √5), (2 - 4 * √5)], !₂[(2 - 4 * √5), 0, (-9 - √5)]]

/-- Offsets. -/
noncomputable def cogB : Fin 92 → ℝ := ![(-36 + 36 * √5), (252 + 180 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (252 + 180 * √5), (252 + 180 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (252 + 180 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-12 + 12 * √5), (252 + 180 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-36 + 36 * √5), (252 + 180 * √5), (-12 + 12 * √5), (-36 + 36 * √5), (-12 + 12 * √5), (252 + 180 * √5), (-12 + 12 * √5), (252 + 180 * √5), 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152]

/-- The solid. -/
def cogSet : Set R3 := sol cogN cogB

end

-- from OGDehn.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set

/-- The names of the paper. -/
abbrev cutOGSet : Set R3 := cogSet

end

-- from OGEdges.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **The edges of a set** `P`: the union of its exposed segments, the segments `[p, q]` (`p ≠ q`) on which some linear
function takes its maximum over `P` and nowhere else in `P`. -/
def edgeSet (P : Set R3) : Set R3 := ⋃₀ {S | ∃ p q : R3, p ≠ q ∧ S = segment ℝ p q ∧ IsExposed ℝ P S}

/-- **The edges of `P` at the dihedral angle `α`**: the exposed segments `[p, q]` (`p ≠ q`) of `P` such that at every
point `x` inside the segment the directions that stay in `P` form a wedge around a line (`linSpace (tcone P x)` has
dimension 1) whose angle (`wedgeAngle`, a real number) is `α`. -/
def edgesAtAngle (P : Set R3) (α : ℝ) : Set (Set R3) :=
  {S | ∃ p q : R3, p ≠ q ∧ S = segment ℝ p q ∧ IsExposed ℝ P S ∧ ∀ x ∈ openSegment ℝ p q,
    finrank ℝ (linSpace (tcone P x)) = 1 ∧ wedgeAngle (tcone P x) (linSpace (tcone P x)) = α}

end

-- from OGDehn.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set

/-- **The Dehn invariant of the OG** (corners scaled by 342): 60 kite–kite edges of length 54 + 6√5 at the angle
`arccos(-cKK) = π - arccos((80 + 9√5)/109)` and 120 kite–hexagon edges of length 38√3(√5 - 1) at
`arccos(-cHex) = π - arccos √((51 + 18√5)/109)`. -/
theorem og_dehn : dehnSet ogSet =
    edgeTerm (60 * (54 + 6 * √5)) (Real.arccos (-cKK)) +
      edgeTerm (120 * (38 * √3 * (√5 - 1))) (Real.arccos (-cHex)) := by
  exact PacketsGen.og_dehn

/-- **Theorem 1 (OG): the OG has a nonzero Dehn invariant.** -/
theorem og_dehn_ne_zero : dehnSet ogSet ≠ 0 := by
  exact PacketsGen.og_dehn_ne_zero

/-- **The Dehn invariant of the cut OG** (corners scaled by 18): 120 hexagon-rim edges of length 2√3(√5 - 1) at
`arccos(-cHex)` and 60 triangle–pentagon edges of length 4 at `arccos(-cTP) = π - arccos √((445 + 16√5)/545)`. -/
theorem cutOG_dehn : dehnSet cogSet =
    edgeTerm (120 * (2 * √3 * (√5 - 1))) (Real.arccos (-cHex)) + edgeTerm (60 * 4) (Real.arccos (-cTP)) := by
  exact PacketsGen.cutOG_dehn

/-- **Theorem 1 (cut OG): the cut OG has a nonzero Dehn invariant.** -/
theorem cutOG_dehn_ne_zero : dehnSet cogSet ≠ 0 := by
  exact PacketsGen.cutOG_dehn_ne_zero

/-- Every similar copy of the OG (any position, any scale, mirror images included) has a nonzero Dehn invariant. -/
theorem og_similarCopy_dehn_ne_zero {Q : Set R3} (h : IsSimilarCopy ogSet Q) : dehnSet Q ≠ 0 := by
  exact PacketsGen.og_similarCopy_dehn_ne_zero h

/-- Every similar copy of the cut OG has a nonzero Dehn invariant. -/
theorem cutOG_similarCopy_dehn_ne_zero {Q : Set R3} (h : IsSimilarCopy cutOGSet Q) : dehnSet Q ≠ 0 := by
  exact PacketsGen.cutOG_similarCopy_dehn_ne_zero h

/-- At the paper's scale: the OG with the paper's corners (`ogSet` shrunk by 342). -/
theorem og_paper_dehn_ne_zero : dehnSet ((342 : ℝ)⁻¹ • ogSet) ≠ 0 := by
  exact PacketsGen.og_paper_dehn_ne_zero

/-- At the paper's scale: the cut OG with the paper's corners (`cogSet` shrunk by 18). -/
theorem cutOG_paper_dehn_ne_zero : dehnSet ((18 : ℝ)⁻¹ • cutOGSet) ≠ 0 := by
  exact PacketsGen.cutOG_paper_dehn_ne_zero

end

-- from OGEdges.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **120 common edges of the OG and the cut OG at the hexagon-rim angle class.** At the paper's scale (`ogSet`
shrunk by 342, `cutOGSet` by 18) there are 120 different segments, each of length √3(√5 - 1)/9, each an edge (an
exposed segment) of the OG and of the cut OG, and at every point inside each of them both solids have the hexagon-rim
angle class `arccos(-cHex)`. -/
theorem shared_rim_edges : ∃ s : Fin 120 → R3 × R3,
    Function.Injective (fun i => segment ℝ (s i).1 (s i).2) ∧ ∀ i, (s i).1 ≠ (s i).2 ∧
      dist (s i).1 (s i).2 = √3 * (√5 - 1) / 9 ∧
      IsExposed ℝ ((342 : ℝ)⁻¹ • ogSet) (segment ℝ (s i).1 (s i).2) ∧
      IsExposed ℝ ((18 : ℝ)⁻¹ • cutOGSet) (segment ℝ (s i).1 (s i).2) ∧
      ∀ x ∈ openSegment ℝ (s i).1 (s i).2,
        edgeAngle ((342 : ℝ)⁻¹ • ogSet) x = (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) ∧
        edgeAngle ((18 : ℝ)⁻¹ • cutOGSet) x = (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) := by
  exact PacketsGen.shared_rim_edges

/-- **The OG and the cut OG have the same edges at the hexagon-rim angle, and there are 120 of them.** At the
paper's scale (`ogSet` shrunk by 342, `cutOGSet` by 18), the edges of the OG at the dihedral angle `arccos(-cHex)`
are the edges of the cut OG at that angle, and there are 120 of them. -/
theorem rim_edges_all :
    edgesAtAngle ((342 : ℝ)⁻¹ • ogSet) (Real.arccos (-cHex)) =
      edgesAtAngle ((18 : ℝ)⁻¹ • cutOGSet) (Real.arccos (-cHex)) ∧
    (edgesAtAngle ((342 : ℝ)⁻¹ • ogSet) (Real.arccos (-cHex))).ncard = 120 := by
  exact PacketsGen.rim_edges_all

/-- **The obstruction lives only on the edges (the OG)**: every point where the OG's angle class is not zero lies on
an edge of the OG. -/
theorem og_obstruction_on_edges : {x | edgeAngle ogSet x ≠ 0} ⊆ edgeSet ogSet := by
  exact PacketsGen.og_obstruction_on_edges

/-- **The obstruction lives only on the edges (the cut OG)**: every point where the cut OG's angle class is not zero
lies on an edge of the cut OG. -/
theorem cutOG_obstruction_on_edges : {x | edgeAngle cutOGSet x ≠ 0} ⊆ edgeSet cutOGSet := by
  exact PacketsGen.cutOG_obstruction_on_edges

/-- The OG's Dehn invariant read on its edges alone: the same sum over the angle classes, of the length of the points
**of the edges** of each class, tensored with the class. -/
theorem og_dehn_on_edges : dehnSet ogSet =
    ∑ᶠ θ : Angle, (μH[1] {x | x ∈ edgeSet ogSet ∧ edgeAngle ogSet x = θ}).toReal ⊗ₜ[ℚ] θ := by
  exact PacketsGen.og_dehn_on_edges

/-- The cut OG's Dehn invariant read on its edges alone. -/
theorem cutOG_dehn_on_edges : dehnSet cutOGSet =
    ∑ᶠ θ : Angle, (μH[1] {x | x ∈ edgeSet cutOGSet ∧ edgeAngle cutOGSet x = θ}).toReal ⊗ₜ[ℚ] θ := by
  exact PacketsGen.cutOG_dehn_on_edges

end

end ReadingTheVoids
