module

public import Mathlib
public import Packets.Theorem2
public import Packets.BullVol

@[expose] public section

/-!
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

/-- A convex polytope: a bounded intersection of finitely many closed half-spaces. -/
def IsPoly (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), P = sol a b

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

/-- Outward face normals of a cube: ± the three coordinate directions. -/
noncomputable def cubeN : Fin 3 × Bool → R3 :=
  fun p => if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1

/-- The cube `[-s, s]³` (edge 2s). -/
def cubeSet (s : ℝ) : Set R3 := sol cubeN (fun _ => s)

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

-- from Dehn4Rational.lean
section
open scoped RealInnerProductSpace

/-- The 18 face normals of the cube ∩ rhombic dodecahedron solids, in whole numbers: ± the three coordinate
directions (cube), then the twelve vectors ±eᵢ ± eⱼ (rhombic dodecahedron). -/
def crZ : Fin 18 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
    ![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0],
    ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

/-- The normals as vectors of ℝ³. -/
noncomputable def crN (i : Fin 18) : R3 := !₂[(crZ i 0 : ℝ), (crZ i 1 : ℝ), (crZ i 2 : ℝ)]

end

-- from Dehn7Gold.lean
section
open scoped RealInnerProductSpace Real

/-- A number a + b√5 with integers a, b. -/
noncomputable def q5 (z : ℤ × ℤ) : ℝ := z.1 + z.2 * √5

/-- The 30 two-fold directions, coordinates as pairs (a, b) for a + b√5: first ± 4 e_i, then the cyclic
permutations of (±(√5 − 1), ±(√5 + 1), ±2). Each has squared length 16 (exact list: `checks/gold_check.out`). -/
def rtZ : Fin 30 → Fin 3 → ℤ × ℤ :=
  ![![(4, 0), (0, 0), (0, 0)], ![(-4, 0), (0, 0), (0, 0)], ![(0, 0), (4, 0), (0, 0)],
    ![(0, 0), (-4, 0), (0, 0)], ![(0, 0), (0, 0), (4, 0)], ![(0, 0), (0, 0), (-4, 0)],
    ![(-1, 1), (1, 1), (2, 0)], ![(-1, 1), (1, 1), (-2, 0)], ![(-1, 1), (-1, -1), (2, 0)],
    ![(-1, 1), (-1, -1), (-2, 0)], ![(1, -1), (1, 1), (2, 0)], ![(1, -1), (1, 1), (-2, 0)],
    ![(1, -1), (-1, -1), (2, 0)], ![(1, -1), (-1, -1), (-2, 0)], ![(2, 0), (-1, 1), (1, 1)],
    ![(2, 0), (-1, 1), (-1, -1)], ![(2, 0), (1, -1), (1, 1)], ![(2, 0), (1, -1), (-1, -1)],
    ![(-2, 0), (-1, 1), (1, 1)], ![(-2, 0), (-1, 1), (-1, -1)], ![(-2, 0), (1, -1), (1, 1)],
    ![(-2, 0), (1, -1), (-1, -1)], ![(1, 1), (2, 0), (-1, 1)], ![(1, 1), (2, 0), (1, -1)],
    ![(1, 1), (-2, 0), (-1, 1)], ![(1, 1), (-2, 0), (1, -1)], ![(-1, -1), (2, 0), (-1, 1)],
    ![(-1, -1), (2, 0), (1, -1)], ![(-1, -1), (-2, 0), (-1, 1)], ![(-1, -1), (-2, 0), (1, -1)]]

/-- The 30 directions as vectors of ℝ³. -/
noncomputable def rtN (i : Fin 30) : R3 := !₂[q5 (rtZ i 0), q5 (rtZ i 1), q5 (rtZ i 2)]

/-- Its six faces: two-fold directions 10, 9 (= −10), 12, 7 (= −12), 0, 1 (= −0). -/
def gpF : Fin 6 → Fin 30 := ![10, 9, 12, 7, 0, 1]

noncomputable def gpB : Fin 6 → ℝ := ![2 + 2 * √5, 0, 2 + 2 * √5, 0, 2 + 2 * √5, 0]

/-- **The prolate golden rhombohedron**, as six half-spaces. -/
def goldProlateSet : Set R3 := sol (fun i => rtN (gpF i)) gpB

/-- Its six faces: two-fold directions 26, 25 (= −26), 24, 27 (= −24), 0, 1 (= −0). -/
def goF : Fin 6 → Fin 30 := ![26, 25, 24, 27, 0, 1]

noncomputable def goB : Fin 6 → ℝ := ![4, 0, 4, 0, 4, 0]

/-- **The oblate golden rhombohedron**, as six half-spaces. -/
def goldOblateSet : Set R3 := sol (fun i => rtN (goF i)) goB

/-- **The rhombic dodecahedron** `|x i ± x j| ≤ c`: its 12 faces, the directions ± e_i ± e_j. -/
def rdSet (c : ℝ) : Set R3 := sol (fun i : Fin 12 => crN (Fin.natAdd 6 i)) (fun _ => c)

end

-- from Dehn11Union.lean
section
open scoped RealInnerProductSpace Real
open Set MeasureTheory Measure Module TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cone of the set `P` near the point `x` of `P`: the directions `v` with `x + t • v ∈ P` for every `t` in
some interval `(0, ε]` (empty when `x ∉ P`). -/
def ltcone (P : Set E) (x : E) : Set E :=
  {v | x ∈ P ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → x + t • v ∈ P}

/-- The directions `d` along which the set of directions `T` is unchanged by translation:
`v + s • d ∈ T` for every `v ∈ T` and every real `s`. -/
def invSpace (T : Set E) : Submodule ℝ E where
  carrier := {d | ∀ v ∈ T, ∀ s : ℝ, v + s • d ∈ T}
  add_mem' := fun {d e} hd he => by
    show ∀ v ∈ T, ∀ s : ℝ, v + s • (d + e) ∈ T
    intro v hv s
    have h1 : v + s • d ∈ T := hd v hv s
    have h2 : v + s • d + s • e ∈ T := he _ h1 s
    rw [smul_add, ← add_assoc]; exact h2
  zero_mem' := by
    show ∀ v ∈ T, ∀ s : ℝ, v + s • (0 : E) ∈ T
    intro v hv s; rw [smul_zero, add_zero]; exact hv
  smul_mem' := fun r {d} hd => by
    show ∀ v ∈ T, ∀ s : ℝ, v + s • (r • d) ∈ T
    intro v hv s
    have h1 : v + (s * r) • d ∈ T := hd v hv (s * r)
    rw [smul_smul]; exact h1

/-- The angle class of a set of directions read by its translation directions: its angle around `invSpace T`
when that is a line, else 0. -/
noncomputable def thetaLoc (T : Set E) : Angle :=
  if finrank ℝ (invSpace T) = 1 then Submodule.Quotient.mk (wedgeAngle T (invSpace T)) else 0

/-- The dihedral angle class of the set `P` at the point `x`, read from the cone of `P` near `x`
(0 unless the cone of the solid near `x` is unchanged by translation along exactly one line: one wedge, or
several wedges, round that line). -/
noncomputable def edgeAngleLoc (P : Set E) (x : E) : Angle := thetaLoc (ltcone P x)

/-- **The Dehn invariant of a set, read near each point**, in ℝ ⊗[ℚ] (ℝ/ℚπ): Σ over angle classes θ of
length{points with class θ} ⊗ θ. For a convex polytope it is `dehnSet` (`dehnLocal_eq_dehnSet`). -/
noncomputable def dehnLocal (P : Set E) : DehnSpace :=
  ∑ᶠ θ : Angle, (μH[1] {x | edgeAngleLoc P x = θ}).toReal ⊗ₜ[ℚ] θ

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

-- from Voronoi.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **The Voronoi cell** of the point `p` among the points of `S`: the points at least as near to `p` as to every
point of `S`. -/
def voronoi (S : Set R3) (p : R3) : Set R3 := {x | ∀ q ∈ S, dist x p ≤ dist x q}

/-- **The lattice** of the basis `b` of 3-space: the integer combinations of the three basis vectors. -/
def latticeOf (b : Basis (Fin 3) ℝ R3) : AddSubgroup R3 := (Submodule.span ℤ (Set.range b)).toAddSubgroup

/-- **The room adaptor** of the packing of the solid `P` on the lattice of `b`, at the room centre `c`: the
Voronoi cell of `c` among the room centres `c + l` minus the open solids `l +ᵥ P`, `l` in the lattice. -/
def roomAdaptor (b : Basis (Fin 3) ℝ R3) (c : R3) (P : Set R3) : Set R3 :=
  voronoi (c +ᵥ (latticeOf b : Set R3)) c \ ⋃ l ∈ latticeOf b, interior (l +ᵥ P)

end

-- from BullHorns.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- The half period of the body-centred network at the scale of `ogSet`: 342 times the paper's `a/2 = 4φ/9`. -/
noncomputable def bullH : ℝ := 76 + 76 * √5

/-- **The sites of the OGs** in the body-centred double network: the points `bullH · (i, j, k)` with `i`, `j`, `k`
whole numbers, all even or all odd. -/
def bccSites : Set R3 :=
  {s | ∃ i j k : ℤ, (i % 2 = j % 2 ∧ j % 2 = k % 2) ∧ s = !₂[bullH * i, bullH * j, bullH * k]}

/-- **The holes** of the network: the other points `bullH · (i, j, k)` (one or two of `i`, `j`, `k` odd). -/
def bccHoles : Set R3 :=
  {s | ∃ i j k : ℤ, ¬ (i % 2 = j % 2 ∧ j % 2 = k % 2) ∧ s = !₂[bullH * i, bullH * j, bullH * k]}

/-- **DICTO's Bull-horns OG adaptor** (at the scale of `ogSet`): the Voronoi cell of the hole `(bullH, 0, 0)` among
all holes, minus the open OGs at the sites. -/
def bullHorns : Set R3 := voronoi bccHoles !₂[bullH, 0, 0] \ ⋃ s ∈ bccSites, interior (s +ᵥ ogSet)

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

-- from Voronoi.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **The Voronoi cell of a lattice**: a convex polytope with Dehn invariant zero whose lattice translates cover
space and have pairwise disjoint interiors. -/
theorem voronoi_lattice (b : Basis (Fin 3) ℝ R3) (c : R3) :
    IsPoly (voronoi (c +ᵥ (latticeOf b : Set R3)) c) ∧
    dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) = 0 ∧
    (⋃ l ∈ latticeOf b, l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c) = univ ∧
    ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior (voronoi (c +ᵥ (latticeOf b : Set R3)) c))
      (interior (l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c)) := by
  exact PacketsGen.voronoi_lattice b c

/-- **Theorem 2, the lattice case.** If the translates of the convex polytope `P` by the lattice of `b` have
pairwise disjoint interiors (a lattice packing of `P`), the room adaptor at any room centre `c` has Dehn
invariant, read from the set, minus that of `P`. -/
theorem roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {P : Set R3} (hP : IsPoly P)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior P) (interior (l +ᵥ P))) :
    dehnLocal (roomAdaptor b c P) = -dehnSet P := by
  exact PacketsGen.roomAdaptor_dehn b c hP hpack

end

-- from Theorem2.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- For a convex polytope the invariant read near each point is the Dehn invariant (the Canon's
`dehnLocal_eq_dehnSet`, here in 3-space). -/
theorem dehnLocal_convex {P : Set R3} (hP : IsPoly P) : dehnLocal P = dehnSet P := by
  exact PacketsGen.dehnLocal_convex hP

/-- **Theorem 2, the OG.** For every lattice packing of a similar copy `Q` of the OG and every room centre `c`, the
room adaptor has Dehn invariant minus that of `Q`, and it is not zero. -/
theorem og_roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {Q : Set R3} (hQ : IsSimilarCopy ogSet Q)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior Q) (interior (l +ᵥ Q))) :
    dehnLocal (roomAdaptor b c Q) = -dehnSet Q ∧ dehnLocal (roomAdaptor b c Q) ≠ 0 := by
  exact PacketsGen.og_roomAdaptor_dehn b c hQ hpack

/-- **Theorem 2, the cut OG.** For every lattice packing of a similar copy `Q` of the cut OG and every room centre
`c`, the room adaptor has Dehn invariant minus that of `Q`, and it is not zero. -/
theorem cutOG_roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {Q : Set R3} (hQ : IsSimilarCopy cutOGSet Q)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior Q) (interior (l +ᵥ Q))) :
    dehnLocal (roomAdaptor b c Q) = -dehnSet Q ∧ dehnLocal (roomAdaptor b c Q) ≠ 0 := by
  exact PacketsGen.cutOG_roomAdaptor_dehn b c hQ hpack

/-- **No dissection into pieces of Dehn invariant zero.** A set whose Dehn invariant, read from the set, is not
zero is no finite union of convex polytopes of Dehn invariant zero with pairwise disjoint interiors. -/
theorem no_zero_dissection {A : Set R3} (hA : dehnLocal A ≠ 0) {κ : Type} [Fintype κ] (p : κ → Set R3)
    (hp : ∀ k, IsPoly (p k)) (hd : Pairwise fun i j => Disjoint (interior (p i)) (interior (p j)))
    (h0 : ∀ k, dehnSet (p k) = 0) : A ≠ ⋃ k, p k := by
  exact PacketsGen.no_zero_dissection hA p hp hd h0

/-- **No dissection into pieces with rational angles.** A set whose Dehn invariant is not zero is no finite union,
with pairwise disjoint interiors, of convex polytopes all of whose dihedral angles are rational multiples of π (the
angle class `edgeAngle` of each piece is zero at every point). -/
theorem no_rational_dissection {A : Set R3} (hA : dehnLocal A ≠ 0) {κ : Type} [Fintype κ] (p : κ → Set R3)
    (hp : ∀ k, IsPoly (p k)) (hd : Pairwise fun i j => Disjoint (interior (p i)) (interior (p j)))
    (hang : ∀ k x, edgeAngle (p k) x = 0) : A ≠ ⋃ k, p k := by
  exact PacketsGen.no_rational_dissection hA p hp hd hang

/-- **The body-centred double network is a packing**: the OGs at two different sites have disjoint interiors
(stated for the site `0` and any other site; the sites are closed under differences). -/
theorem og_network_packing :
    ∀ s ∈ bccSites, s ≠ 0 → Disjoint (interior ogSet) (interior (s +ᵥ ogSet)) := by
  exact PacketsGen.og_network_packing

/-- **The bricks.** Every similar copy of the prolate or the oblate golden rhombohedron, of the cube or of the
rhombic dodecahedron has Dehn invariant zero. -/
theorem brick_dehn_zero {Q : Set R3} (h : IsSimilarCopy goldProlateSet Q ∨ IsSimilarCopy goldOblateSet Q ∨
    IsSimilarCopy (cubeSet 1) Q ∨ IsSimilarCopy (rdSet 1) Q) : dehnSet Q = 0 := by
  exact PacketsGen.brick_dehn_zero h

/-- **The skin.** A finite cluster of convex polytopes of Dehn invariant zero, with pairwise disjoint interiors,
that covers the convex polytope `P`, minus the open `P`, has Dehn invariant minus that of `P`. -/
theorem skin_dehn {κ : Type} [Fintype κ] {C : κ → Set R3} {P : Set R3} (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hCd : Pairwise fun k k' => Disjoint (interior (C k)) (interior (C k')))
    (h0 : ∀ k, dehnSet (C k) = 0) (hcov : P ⊆ ⋃ k, C k) :
    dehnLocal ((⋃ k, C k) \ interior P) = -dehnSet P := by
  exact PacketsGen.skin_dehn hC hP hCd h0 hcov

/-- **The room adaptor and the solids cover space.** The lattice translates of the room adaptor, with the open
solids of the packing, cover all of space. -/
theorem roomAdaptor_fills (b : Basis (Fin 3) ℝ R3) (c : R3) (P : Set R3) :
    (⋃ l ∈ latticeOf b, l +ᵥ roomAdaptor b c P) ∪ ⋃ l ∈ latticeOf b, interior (l +ᵥ P) = univ := by
  exact PacketsGen.roomAdaptor_fills b c P

end

-- from OGIndependent.lean
section
open scoped Real

/-- **The two angles of the OG are independent of π, of the tetrahedron's and the dodecahedron's angles and of the golden
angles.** If
`a · arccos(-cKK) + b · arccos(-cHex) + c · arccos(1/3) + d · arccos(1/√5) + e · arccos((3 - √5)/√(3(10 - 2√5)))
+ f · arccos((τ + 1)/(√3 √(τ + 2)))`, `τ = (1 + √5)/2`, is a rational multiple of π (`a`, …, `f` rational), then
`a = 0` and `b = 0`. -/
theorem og_angles_independent (a b c d e f : ℚ)
    (h : (a : ℝ) * Real.arccos (-cKK) + b * Real.arccos (-cHex) + c * Real.arccos (1 / 3) +
      d * Real.arccos (1 / √5) + e * Real.arccos ((3 - √5) / √(3 * (10 - 2 * √5))) +
      f * Real.arccos (((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2))) ∈ ratPi) :
    a = 0 ∧ b = 0 := by
  exact PacketsGen.og_angles_independent a b c d e f h

/-- **The pentagon-edge angle of the cut OG is independent of π, of the tetrahedron's and the dodecahedron's angles and of the golden
angles.** If `a · arccos(-cTP) + c · arccos(1/3) + d · arccos(1/√5) + e · arccos((3 - √5)/√(3(10 - 2√5)))
+ f · arccos((τ + 1)/(√3 √(τ + 2)))` is a rational multiple of π, then `a = 0`. -/
theorem cutOG_pentagon_angle_independent (a c d e f : ℚ)
    (h : (a : ℝ) * Real.arccos (-cTP) + c * Real.arccos (1 / 3) +
      d * Real.arccos (1 / √5) + e * Real.arccos ((3 - √5) / √(3 * (10 - 2 * √5))) +
      f * Real.arccos (((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2))) ∈ ratPi) :
    a = 0 := by
  exact PacketsGen.cutOG_pentagon_angle_independent a c d e f h

end

-- from BullHorns.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **Theorem 2, DICTO's Bull-horns OG adaptor.** Its Dehn invariant, read from the set, is minus a third of the
Dehn invariant of the OG, and it is not zero. -/
theorem bullHorns_dehn :
    dehnLocal bullHorns = -((1 / 3 : ℚ) • dehnSet ogSet) ∧ dehnLocal bullHorns ≠ 0 := by
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  have e2 : bccSites = PacketsGen.bccSites := rfl
  have e3 : (ogSet : Set R3) = PacketsGen.ogSet := rfl
  have e4 : bullHorns = PacketsGen.bullHorns := by
    unfold bullHorns PacketsGen.bullHorns
    rw [e1, e2, e3]
  rw [e4]
  exact PacketsGen.bullHorns_dehn

end

-- from BullVol.lean
section
open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

/-- **The volume of the OG.** The set `ogSet` has volume `32230080√5 − 25992000`; at the paper's scale (`ogSet` over
342) the OG has volume `(1240√5 − 1000)/1539` ≈ 1.151868. -/
theorem og_volume : volume ogSet = ENNReal.ofReal (32230080 * √5 - 25992000) ∧
    volume ((342 : ℝ)⁻¹ • ogSet) = ENNReal.ofReal ((1240 * √5 - 1000) / 1539) := by
  exact PacketsGen.og_volume

/-- **The volume of the cell.** The Voronoi cell of the hole `(bullH, 0, 0)` among all holes of the body-centred
double network has volume `(4/3) bullH³`: three cells per OG, in a network of volume `4 bullH³` per OG. -/
theorem bcc_cell_volume : volume (voronoi bccHoles !₂[bullH, 0, 0]) = ENNReal.ofReal (4 / 3 * bullH ^ 3) := by
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  rw [e1]
  exact PacketsGen.bcc_cell_volume

/-- **The volume of DICTO's Bull-horns OG adaptor.** A third of the volume `4 bullH³` of the network per OG less
the volume of the OG; at the paper's scale (the set over 342) `(18728 − 6296√5)/41553` ≈ 0.111898. -/
theorem bullHorns_volume :
    volume bullHorns = ENNReal.ofReal ((4 * bullH ^ 3 - (32230080 * √5 - 25992000)) / 3) ∧
    volume ((342 : ℝ)⁻¹ • bullHorns) = ENNReal.ofReal ((18728 - 6296 * √5) / 41553) := by
  have e1 : voronoi bccHoles !₂[bullH, 0, 0] =
      PacketsGen.voronoi PacketsGen.bccHoles !₂[PacketsGen.bullH, 0, 0] := rfl
  have e2 : bccSites = PacketsGen.bccSites := rfl
  have e3 : (ogSet : Set R3) = PacketsGen.ogSet := rfl
  have e4 : bullHorns = PacketsGen.bullHorns := by
    unfold bullHorns PacketsGen.bullHorns
    rw [e1, e2, e3]
  rw [e4]
  exact PacketsGen.bullHorns_volume

end

end ReadingTheVoids
