/-
Lean companion of DICTO's paper "Reading the Voids", **Theorem 2 and its consequences.**

* `og_roomAdaptor_dehn`, `cutOG_roomAdaptor_dehn`: for every lattice packing of a similar copy `Q` of the OG, or of
  the cut OG, and every room centre, the room adaptor has Dehn invariant `-dehnSet Q`, and it is not zero (from
  `roomAdaptor_dehn`, Packets/Voronoi.lean; the Bull-horns adaptor is `bullHorns_dehn`, Packets/BullHorns.lean).
* `no_zero_dissection`, `no_rational_dissection`: a set whose Dehn invariant is not zero is no finite union, with
  pairwise disjoint interiors, of convex polytopes of Dehn invariant zero; in particular of convex polytopes all of
  whose dihedral angles are rational multiples of π. `brick_dehn_zero`: the similar copies of the two golden
  rhombohedra, of the cube and of the rhombic dodecahedron are such pieces (the Canon's values).
* `skin_dehn`: a cluster of pieces of Dehn invariant zero that covers a convex polytope `P`, minus the open `P`, has
  Dehn invariant `-dehnSet P` (the Golden Skin of the paper, for every cluster).
* `og_network_packing`: the OGs of the body-centred double network do not overlap.
* `roomAdaptor_fills`: the lattice translates of the room adaptor, with the open solids, cover space.
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.BullHorns
public import Packets.OGEdges
public import Packets.OGIndependent
public import Packets.Canon.Dehn7Gold

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

/-- For a convex polytope the invariant read near each point is the Dehn invariant (the Canon's
`dehnLocal_eq_dehnSet`, here in 3-space). -/
theorem dehnLocal_convex {P : Set R3} (hP : IsPoly P) : dehnLocal P = dehnSet P := by
  exact dehnLocal_eq_dehnSet hP

/-- **Theorem 2, the OG.** For every lattice packing of a similar copy `Q` of the OG and every room centre `c`, the
room adaptor has Dehn invariant minus that of `Q`, and it is not zero. -/
theorem og_roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {Q : Set R3} (hQ : IsSimilarCopy ogSet Q)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior Q) (interior (l +ᵥ Q))) :
    dehnLocal (roomAdaptor b c Q) = -dehnSet Q ∧ dehnLocal (roomAdaptor b c Q) ≠ 0 := by
  have h := roomAdaptor_dehn b c (isPoly_og.similarCopy hQ) hpack
  exact ⟨h, by rw [h]; exact neg_ne_zero.2 (og_similarCopy_dehn_ne_zero hQ)⟩

/-- **Theorem 2, the cut OG.** For every lattice packing of a similar copy `Q` of the cut OG and every room centre
`c`, the room adaptor has Dehn invariant minus that of `Q`, and it is not zero. -/
theorem cutOG_roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {Q : Set R3} (hQ : IsSimilarCopy cutOGSet Q)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior Q) (interior (l +ᵥ Q))) :
    dehnLocal (roomAdaptor b c Q) = -dehnSet Q ∧ dehnLocal (roomAdaptor b c Q) ≠ 0 := by
  have h := roomAdaptor_dehn b c (isPoly_cog.similarCopy hQ) hpack
  exact ⟨h, by rw [h]; exact neg_ne_zero.2 (cutOG_similarCopy_dehn_ne_zero hQ)⟩

/-- **No dissection into pieces of Dehn invariant zero.** A set whose Dehn invariant, read from the set, is not
zero is no finite union of convex polytopes of Dehn invariant zero with pairwise disjoint interiors. -/
theorem no_zero_dissection {A : Set R3} (hA : dehnLocal A ≠ 0) {κ : Type} [Fintype κ] (p : κ → Set R3)
    (hp : ∀ k, IsPoly (p k)) (hd : Pairwise fun i j => Disjoint (interior (p i)) (interior (p j)))
    (h0 : ∀ k, dehnSet (p k) = 0) : A ≠ ⋃ k, p k := by
  intro h
  apply hA
  rw [h, dehnLocal_iUnion hp hd]
  exact Finset.sum_eq_zero fun k _ => h0 k

/-- **No dissection into pieces with rational angles.** A set whose Dehn invariant is not zero is no finite union,
with pairwise disjoint interiors, of convex polytopes all of whose dihedral angles are rational multiples of π (the
angle class `edgeAngle` of each piece is zero at every point). -/
theorem no_rational_dissection {A : Set R3} (hA : dehnLocal A ≠ 0) {κ : Type} [Fintype κ] (p : κ → Set R3)
    (hp : ∀ k, IsPoly (p k)) (hd : Pairwise fun i j => Disjoint (interior (p i)) (interior (p j)))
    (hang : ∀ k x, edgeAngle (p k) x = 0) : A ≠ ⋃ k, p k := by
  refine no_zero_dissection hA p hp hd fun k => ?_
  rw [dehnSet_eq_single (p k) 0 (fun x => Or.inl (hang k x)), TensorProduct.tmul_zero]

/-- **The body-centred double network is a packing**: the OGs at two different sites have disjoint interiors
(stated for the site `0` and any other site; the sites are closed under differences). -/
theorem og_network_packing :
    ∀ s ∈ bccSites, s ≠ 0 → Disjoint (interior ogSet) (interior (s +ᵥ ogSet)) := by
  exact fun s hs => og_bcc_packing s hs

/-- **The bricks.** Every similar copy of the prolate or the oblate golden rhombohedron, of the cube or of the
rhombic dodecahedron has Dehn invariant zero. -/
theorem brick_dehn_zero {Q : Set R3} (h : IsSimilarCopy goldProlateSet Q ∨ IsSimilarCopy goldOblateSet Q ∨
    IsSimilarCopy (cubeSet 1) Q ∨ IsSimilarCopy (rdSet 1) Q) : dehnSet Q = 0 := by
  rcases h with h | h | h | h
  · exact (dehnSet_similarCopy_eq_zero_iff h).2 dehnSet_goldProlate
  · exact (dehnSet_similarCopy_eq_zero_iff h).2 dehnSet_goldOblate
  · exact (dehnSet_similarCopy_eq_zero_iff h).2 (dehnSet_cube 1 one_pos)
  · exact (dehnSet_similarCopy_eq_zero_iff h).2 (dehnSet_rd 1)

/-- **The skin.** A finite cluster of convex polytopes of Dehn invariant zero, with pairwise disjoint interiors,
that covers the convex polytope `P`, minus the open `P`, has Dehn invariant minus that of `P`. -/
theorem skin_dehn {κ : Type} [Fintype κ] {C : κ → Set R3} {P : Set R3} (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hCd : Pairwise fun k k' => Disjoint (interior (C k)) (interior (C k')))
    (h0 : ∀ k, dehnSet (C k) = 0) (hcov : P ⊆ ⋃ k, C k) :
    dehnLocal ((⋃ k, C k) \ interior P) = -dehnSet P := by
  have h := dehnLocal_union_diff_translates (τ := Unit) (fun _ => (0 : R3)) hC hP hCd
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ?_ ?_
  · simp only [zero_vadd, iUnion_const, h0, Finset.sum_const_zero, zero_sub] at h
    exact h
  · intro u v huv
    simp only [neg_zero, zero_vadd]
    exact hCd fun h => huv (Prod.ext (Subsingleton.elim _ _) h)
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    refine mem_iUnion.2 ⟨((), k), ?_⟩
    simp only [neg_zero, zero_vadd]
    exact hk

/-- **The room adaptor and the solids cover space.** The lattice translates of the room adaptor, with the open
solids of the packing, cover all of space. -/
theorem roomAdaptor_fills (b : Basis (Fin 3) ℝ R3) (c : R3) (P : Set R3) :
    (⋃ l ∈ latticeOf b, l +ᵥ roomAdaptor b c P) ∪ ⋃ l ∈ latticeOf b, interior (l +ᵥ P) = univ := by
  obtain ⟨-, -, hcov, -⟩ := voronoi_lattice b c
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ ⋃ l ∈ latticeOf b, interior (l +ᵥ P)
  · exact Or.inr hx
  · left
    have hx' : x ∈ ⋃ l ∈ latticeOf b, l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c := by
      rw [hcov]; trivial
    obtain ⟨l, hl, y, hy, rfl⟩ := mem_iUnion₂.1 hx'
    refine mem_iUnion₂.2 ⟨l, hl, y, ⟨hy, fun hyU => hx ?_⟩, rfl⟩
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hyU
    refine mem_iUnion₂.2 ⟨l + m, (latticeOf b).add_mem hl hm, ?_⟩
    rw [add_vadd, interior_vadd]
    exact Set.vadd_mem_vadd_set hym

end PacketsGen
