/-
Lean companion of DICTO's paper "Reading the Voids", **Theorem 2, the general part: what is left of a cell when
solids are taken out of it carries the cell's Dehn invariant minus the solids'.**

The solids here need not be convex, so the invariant is the Canon's `dehnLocal` (the Dehn invariant of a set read
near each point; for a convex polytope it is `dehnSet`, and for a finite union of convex polytopes with disjoint
interiors it is the sum of their `dehnSet`, `dehnLocal_iUnion`).

* `dehnLocal_diff`: for convex polytopes `C k` and `Q i`, each family with pairwise disjoint interiors,
  `dehnLocal ((⋃ k, C k) \ ⋃ i, interior (Q i)) = Σ k, dehnSet (C k) - Σ k, Σ i, dehnSet (C k ∩ Q i)`.
  Proof: the face planes of the `Q i` cut each `C k` into cells, one for every choice of a side of every plane
  (`arrCell`); the cells with, for every `i`, a face plane of `Q i` on whose outer side they lie fill the
  difference, and with the parts `C k ∩ Q i` they dissect `C k` (the Canon's `dehnSet_dissection`).
* `dehnSet_exchange`: if the translates `-t i +ᵥ C k` have pairwise disjoint interiors and cover the convex
  polytope `P`, then `Σ k, Σ i, dehnSet (C k ∩ (t i +ᵥ P)) = dehnSet P` (the parts of the translates of `P` that
  fall in the cells, moved back, reassemble `P`).
* `dehnLocal_diff_translates` and `dehnLocal_union_diff_translates`: hence
  `Σ k, dehnLocal (C k \ ⋃ i, interior (t i +ᵥ P)) = Σ k, dehnSet (C k) - dehnSet P`, and the same for the union of
  the cells when they have disjoint interiors.
* `dehnLocal_diff_subgroup`: the same with the translations of a subgroup `L` with finitely many elements in every
  ball: `Σ k, dehnLocal (C k \ ⋃ l ∈ L, interior (l +ᵥ P)) = Σ k, dehnSet (C k) - dehnSet P`.
* `dehnSet_two_tilings`: if the `L`-translates of the pieces `p k` and the `L`-translates of `C` both tile,
  `dehnSet C = Σ k, dehnSet (p k)`.
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.Canon.Dehn11Union
public import Packets.Canon.DehnCanon2

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

section Cells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma interior_hsLe_lt {c : E} (hc : c ≠ 0) {d : ℝ} {x : E} (hx : x ∈ interior (hsLe c d)) : ⟪c, x⟫ < d := by
  have hx' : hsLe c d ∈ nhds x := mem_interior_iff_mem_nhds.1 hx
  have hcont : Continuous fun t : ℝ => x + t • c := by fun_prop
  have h0 : (fun t : ℝ => x + t • c) ⁻¹' (hsLe c d) ∈ nhds (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hx'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have h1 : ⟪c, x + (ε / 2) • c⟫ ≤ d := hball hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h3 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.2 hc) 2
  have h4 := mul_pos (half_pos hε) h3
  linarith

lemma interior_hsGe_lt {c : E} (hc : c ≠ 0) {d : ℝ} {x : E} (hx : x ∈ interior (hsGe c d)) : d < ⟪c, x⟫ := by
  have h := interior_hsLe_lt (neg_ne_zero.2 hc) hx
  rw [inner_neg_left] at h
  linarith

lemma lt_of_mem_interior_sol {ι : Type} {a : ι → E} {b : ι → ℝ} {x : E} (hx : x ∈ interior (sol a b)) {j : ι}
    (hj : a j ≠ 0) : ⟪a j, x⟫ < b j :=
  interior_hsLe_lt hj (interior_mono (show sol a b ⊆ hsLe (a j) (b j) from fun _ hy => hy j) hx)

lemma mem_interior_sol_of_lt {ι : Type} [Finite ι] {a : ι → E} {b : ι → ℝ} {x : E} (h : ∀ j, ⟪a j, x⟫ < b j) :
    x ∈ interior (sol a b) := by
  have hO : IsOpen {y : E | ∀ j, ⟪a j, y⟫ < b j} := by
    have e : {y : E | ∀ j, ⟪a j, y⟫ < b j} = ⋂ j, {y : E | ⟪a j, y⟫ < b j} := by ext; simp
    rw [e]; exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  exact interior_maximal (fun y hy j => (hy j).le) hO h

/-- A convex polytope cut by finitely many more half-spaces is a convex polytope. -/
lemma _root_.DehnCanon.Library.IsPoly.inter_sol {P : Set E} (hP : IsPoly P) {ι : Type} [Fintype ι] (a : ι → E) (b : ι → ℝ) :
    IsPoly (P ∩ sol a b) := by
  obtain ⟨hb, ι0, _, a0, b0, rfl⟩ := hP
  refine ⟨hb.subset inter_subset_left, ι0 ⊕ ι, inferInstance, Sum.elim a0 a, Sum.elim b0 b, ?_⟩
  ext x; constructor
  · rintro ⟨h1, h2⟩ (i | j)
    · exact h1 i
    · exact h2 j
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩

/-- Every convex polytope is the solution set of finitely many inequalities with nonzero normals. -/
lemma _root_.DehnCanon.Library.IsPoly.exists_nonzero [Nontrivial E] {P : Set E} (hP : IsPoly P) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), P = sol a b ∧ ∀ i, a i ≠ 0 := by
  classical
  obtain ⟨-, ι, _, a, b, rfl⟩ := hP
  rcases (sol a b).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · obtain ⟨c, hc⟩ := exists_ne (0 : E)
    refine ⟨Bool, inferInstance, fun s => if s then c else -c, fun _ => -1, ?_, ?_⟩
    · rw [he]; symm; rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : ⟪c, x⟫ ≤ -1 := by simpa using hx true
      have h2 : ⟪-c, x⟫ ≤ -1 := by simpa using hx false
      rw [inner_neg_left] at h2
      linarith
    · intro s; cases s <;> simp [hc]
  · refine ⟨{i // a i ≠ 0}, inferInstance, fun i => a i, fun i => b i, ?_, fun i => i.2⟩
    ext x; constructor
    · intro hx i; exact hx i
    · intro hx i
      by_cases hi : a i = 0
      · have h := hx0 i
        rw [hi, inner_zero_left] at h ⊢; exact h
      · exact hx ⟨i, hi⟩

variable {τ : Type} {ι : τ → Type}

/-- The normals of the cell with sides `σ` of the planes `⟪a i j, x⟫ = b i j`. -/
def sgnA (a : ∀ i, ι i → E) (σ : ∀ i, ι i → Bool) (u : Σ i, ι i) : E :=
  if σ u.1 u.2 then a u.1 u.2 else -a u.1 u.2

/-- The offsets of the cell with sides `σ`. -/
def sgnB (b : ∀ i, ι i → ℝ) (σ : ∀ i, ι i → Bool) (u : Σ i, ι i) : ℝ :=
  if σ u.1 u.2 then b u.1 u.2 else -b u.1 u.2

/-- The cell with sides `σ`: `⟪a i j, x⟫ ≤ b i j` where `σ i j` is true, `≥` where it is false. -/
def arrCell (a : ∀ i, ι i → E) (b : ∀ i, ι i → ℝ) (σ : ∀ i, ι i → Bool) : Set E := sol (sgnA a σ) (sgnB b σ)

lemma arrCell_le {a : ∀ i, ι i → E} {b : ∀ i, ι i → ℝ} {σ : ∀ i, ι i → Bool} {x : E} (hx : x ∈ arrCell a b σ)
    {i : τ} {j : ι i} (hs : σ i j = true) : ⟪a i j, x⟫ ≤ b i j := by
  have h := hx ⟨i, j⟩
  simp only [sgnA, sgnB, hs, ↓reduceIte] at h
  exact h

lemma arrCell_ge {a : ∀ i, ι i → E} {b : ∀ i, ι i → ℝ} {σ : ∀ i, ι i → Bool} {x : E} (hx : x ∈ arrCell a b σ)
    {i : τ} {j : ι i} (hs : σ i j = false) : b i j ≤ ⟪a i j, x⟫ := by
  have h := hx ⟨i, j⟩
  simp only [sgnA, sgnB, hs, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h
  linarith

lemma arrCell_interior_lt {a : ∀ i, ι i → E} {b : ∀ i, ι i → ℝ} {σ : ∀ i, ι i → Bool} {x : E}
    (hx : x ∈ interior (arrCell a b σ)) {i : τ} {j : ι i} (hne : a i j ≠ 0) (hs : σ i j = true) :
    ⟪a i j, x⟫ < b i j :=
  interior_hsLe_lt hne (interior_mono (show arrCell a b σ ⊆ hsLe (a i j) (b i j) from fun _ hy => arrCell_le hy hs) hx)

lemma arrCell_interior_gt {a : ∀ i, ι i → E} {b : ∀ i, ι i → ℝ} {σ : ∀ i, ι i → Bool} {x : E}
    (hx : x ∈ interior (arrCell a b σ)) {i : τ} {j : ι i} (hne : a i j ≠ 0) (hs : σ i j = false) :
    b i j < ⟪a i j, x⟫ :=
  interior_hsGe_lt hne (interior_mono (show arrCell a b σ ⊆ hsGe (a i j) (b i j) from fun _ hy => mem_hsGe.2 (arrCell_ge hy hs)) hx)

/-- Cells with different sides have disjoint interiors. -/
lemma arrCell_disjoint {a : ∀ i, ι i → E} {b : ∀ i, ι i → ℝ} (hne : ∀ i j, a i j ≠ 0) {σ σ' : ∀ i, ι i → Bool}
    (h : σ ≠ σ') (S S' : Set E) :
    Disjoint (interior (S ∩ arrCell a b σ)) (interior (S' ∩ arrCell a b σ')) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, σ i j ≠ σ' i j := by
    by_contra hno
    push Not at hno
    exact h (funext fun i => funext fun j => hno i j)
  rw [Set.disjoint_left]
  intro x hx hx'
  have hx1 := interior_mono inter_subset_right hx
  have hx2 := interior_mono inter_subset_right hx'
  cases hs : σ i j <;> cases hs' : σ' i j
  · exact hij (hs.trans hs'.symm)
  · have h1 := arrCell_interior_gt hx1 (hne i j) hs
    have h2 := arrCell_interior_lt hx2 (hne i j) hs'
    linarith
  · have h1 := arrCell_interior_lt hx1 (hne i j) hs
    have h2 := arrCell_interior_gt hx2 (hne i j) hs'
    linarith
  · exact hij (hs.trans hs'.symm)

/-- Every point outside the interiors of all the `sol (a i) (b i)` lies in a cell that has, for every `i`, a plane
of `i` on whose outer side it lies. -/
lemma exists_arrCell [∀ i, Finite (ι i)] (a : ∀ i, ι i → E) (b : ∀ i, ι i → ℝ) (x : E)
    (hx : ∀ i, x ∉ interior (sol (a i) (b i))) :
    ∃ σ : ∀ i, ι i → Bool, (∀ i, ∃ j, σ i j = false) ∧ x ∈ arrCell a b σ := by
  classical
  refine ⟨fun i j => decide (⟪a i j, x⟫ < b i j), fun i => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    exact hx i (mem_interior_sol_of_lt fun j => by simpa using hno j)
  · rintro ⟨i, j⟩
    show ⟪sgnA a _ ⟨i, j⟩, x⟫ ≤ sgnB b _ ⟨i, j⟩
    simp only [sgnA, sgnB]
    by_cases h : ⟪a i j, x⟫ < b i j
    · have hd : decide (⟪a i j, x⟫ < b i j) = true := by simpa using h
      simp only [hd, ↓reduceIte]; exact h.le
    · have hd : decide (⟪a i j, x⟫ < b i j) = false := by simpa using h
      simp only [hd, Bool.false_eq_true, ↓reduceIte, inner_neg_left]
      linarith [not_lt.1 h]

end Cells

section Diff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = 3)]

/-- **Cells minus solids.** For convex polytopes `C k` (the cells) and `Q i` (the solids), each family with pairwise
disjoint interiors, the Dehn invariant of the cells minus the open solids, read from the set, is the cells' minus
that of the parts of the solids in the cells. -/
theorem dehnLocal_diff {τ κ : Type} [Fintype τ] [Fintype κ] {C : κ → Set E} {Q : τ → Set E}
    (hC : ∀ k, IsPoly (C k)) (hQ : ∀ i, IsPoly (Q i))
    (hCd : Pairwise fun k k' => Disjoint (interior (C k)) (interior (C k')))
    (hQd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j))) :
    dehnLocal ((⋃ k, C k) \ ⋃ i, interior (Q i)) =
      ∑ k, dehnSet (C k) - ∑ k, ∑ i, dehnSet (C k ∩ Q i) := by
  classical
  have h3 : finrank ℝ E = 3 := Fact.out
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hQ' := fun i => (hQ i).exists_nonzero
  choose ι inst a b hab hne using hQ'
  have : ∀ i, Fintype (ι i) := inst
  let cl2 : (∀ i, ι i → Bool) → Prop := fun σ => ∀ i, ∃ j, σ i j = false
  have F1 : ∀ σ, cl2 σ → ∀ x ∈ arrCell a b σ, ∀ i, x ∉ interior (Q i) := by
    intro σ hσ x hx i hxi
    obtain ⟨j, hj⟩ := hσ i
    rw [hab i] at hxi
    have h1 := lt_of_mem_interior_sol hxi (hne i j)
    have h2 := arrCell_ge hx hj
    linarith
  have F2 : ∀ x, (∀ i, x ∉ interior (Q i)) → ∃ σ, cl2 σ ∧ x ∈ arrCell a b σ := by
    intro x hx
    exact exists_arrCell a b x fun i => by rw [← hab i]; exact hx i
  have F4 : ∀ σ, cl2 σ → ∀ (i : τ) (S S' : Set E),
      Disjoint (interior (S ∩ arrCell a b σ)) (interior (S' ∩ Q i)) := by
    intro σ hσ i S S'
    obtain ⟨j, hj⟩ := hσ i
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := arrCell_interior_gt (interior_mono inter_subset_right hx) (hne i j) hj
    have hxi : x ∈ interior (sol (a i) (b i)) := by
      rw [← hab i]; exact interior_mono inter_subset_right hx'
    have h2 := lt_of_mem_interior_sol hxi (hne i j)
    linarith
  have hdis : ∀ k, dehnSet (C k) =
      ∑ s : {σ // cl2 σ}, dehnSet (C k ∩ arrCell a b s.1) + ∑ i, dehnSet (C k ∩ Q i) := by
    intro k
    have h := dehnSet_dissection (P := C k)
      (p := Sum.elim (fun s : {σ // cl2 σ} => C k ∩ arrCell a b s.1) (fun i => C k ∩ Q i)) (hC k) ?_ ?_ ?_
    · rw [h, Fintype.sum_sum_type]; rfl
    · rintro (s | i)
      · exact (hC k).inter_sol _ _
      · exact (hC k).inter (hQ i)
    · apply Subset.antisymm
      · apply iUnion_subset
        rintro (s | i)
        · exact inter_subset_left
        · exact inter_subset_left
      · intro x hx
        by_cases hin : ∃ i, x ∈ interior (Q i)
        · obtain ⟨i, hi⟩ := hin
          exact mem_iUnion.2 ⟨Sum.inr i, hx, interior_subset hi⟩
        · push Not at hin
          obtain ⟨σ, hσ, hxσ⟩ := F2 x hin
          exact mem_iUnion.2 ⟨Sum.inl ⟨σ, hσ⟩, hx, hxσ⟩
    · intro u v huv
      rcases u with s | i <;> rcases v with s' | i'
      · show Disjoint (interior (C k ∩ arrCell a b s.1)) (interior (C k ∩ arrCell a b s'.1))
        exact arrCell_disjoint hne (fun h => huv (congrArg Sum.inl (Subtype.ext h))) _ _
      · show Disjoint (interior (C k ∩ arrCell a b s.1)) (interior (C k ∩ Q i'))
        exact F4 s.1 s.2 i' _ _
      · show Disjoint (interior (C k ∩ Q i)) (interior (C k ∩ arrCell a b s'.1))
        exact (F4 s'.1 s'.2 i _ _).symm
      · show Disjoint (interior (C k ∩ Q i)) (interior (C k ∩ Q i'))
        exact (hQd (fun h => huv (congrArg Sum.inr h))).mono (interior_mono inter_subset_right)
          (interior_mono inter_subset_right)
  have hU : (⋃ k, C k) \ ⋃ i, interior (Q i) = ⋃ u : κ × {σ // cl2 σ}, C u.1 ∩ arrCell a b u.2.1 := by
    ext x
    simp only [mem_sdiff, mem_iUnion, not_exists, mem_inter_iff]
    constructor
    · rintro ⟨⟨k, hk⟩, hno⟩
      obtain ⟨σ, hσ, hxσ⟩ := F2 x hno
      exact ⟨(k, ⟨σ, hσ⟩), hk, hxσ⟩
    · rintro ⟨⟨k, s⟩, hk, hxs⟩
      exact ⟨⟨k, hk⟩, F1 s.1 s.2 x hxs⟩
  have hdU : Pairwise fun u v : κ × {σ // cl2 σ} =>
      Disjoint (interior (C u.1 ∩ arrCell a b u.2.1)) (interior (C v.1 ∩ arrCell a b v.2.1)) := by
    intro u v huv
    by_cases hk : u.1 = v.1
    · have hs : u.2.1 ≠ v.2.1 := fun h => huv (Prod.ext hk (Subtype.ext h))
      exact arrCell_disjoint hne hs _ _
    · exact (hCd hk).mono (interior_mono inter_subset_left) (interior_mono inter_subset_left)
  rw [hU, dehnLocal_iUnion (p := fun u : κ × {σ // cl2 σ} => C u.1 ∩ arrCell a b u.2.1)
    (fun u => (hC u.1).inter_sol _ _) hdU, Fintype.sum_prod_type]
  have hsum : ∑ k, dehnSet (C k) =
      ∑ k, ∑ s : {σ // cl2 σ}, dehnSet (C k ∩ arrCell a b s.1) + ∑ k, ∑ i, dehnSet (C k ∩ Q i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hdis k
  rw [hsum, add_sub_cancel_right]

/-! ### Translates -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = 3)] in
lemma vadd_set_eq_image (t : E) (S : Set E) : t +ᵥ S = (AffineIsometryEquiv.constVAdd ℝ E t) '' S := by
  rw [AffineIsometryEquiv.coe_constVAdd]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = 3)] in
lemma isPoly_vadd {P : Set E} (hP : IsPoly P) (t : E) : IsPoly (t +ᵥ P) := by
  rw [vadd_set_eq_image]; exact hP.image _

omit [Fact (finrank ℝ E = 3)] in
lemma dehnSet_vadd (t : E) (P : Set E) : dehnSet (t +ᵥ P) = dehnSet P := by
  rw [vadd_set_eq_image]; exact dehnSet_image _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fact (finrank ℝ E = 3)] in
lemma disjoint_interior_vadd (t : E) (A B : Set E) :
    Disjoint (interior (t +ᵥ A)) (interior (t +ᵥ B)) ↔ Disjoint (interior A) (interior B) := by
  rw [interior_vadd, interior_vadd, Set.disjoint_vadd_set]

/-- **The parts reassemble the solid.** If the translates `-t i +ᵥ C k` of the cells have pairwise disjoint
interiors and cover the convex polytope `P`, the parts `C k ∩ (t i +ᵥ P)` of the translates of `P` in the cells
have total Dehn invariant `dehnSet P`. -/
theorem dehnSet_exchange {τ κ : Type} [Fintype τ] [Fintype κ] (t : τ → E) {C : κ → Set E} {P : Set E}
    (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hd : Pairwise fun u v : τ × κ => Disjoint (interior (-t u.1 +ᵥ C u.2)) (interior (-t v.1 +ᵥ C v.2)))
    (hcov : P ⊆ ⋃ u : τ × κ, -t u.1 +ᵥ C u.2) :
    ∑ k, ∑ i, dehnSet (C k ∩ (t i +ᵥ P)) = dehnSet P := by
  have e : ∀ k i, dehnSet (C k ∩ (t i +ᵥ P)) = dehnSet ((-t i +ᵥ C k) ∩ P) := by
    intro k i
    rw [← dehnSet_vadd (-t i) (C k ∩ (t i +ᵥ P)), Set.vadd_set_inter, neg_vadd_vadd]
  simp_rw [e]
  have hs : ∑ k, ∑ i, dehnSet ((-t i +ᵥ C k) ∩ P) = ∑ u : τ × κ, dehnSet ((-t u.1 +ᵥ C u.2) ∩ P) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hs]; symm
  refine dehnSet_dissection (p := fun u : τ × κ => (-t u.1 +ᵥ C u.2) ∩ P) hP
    (fun u => (isPoly_vadd (hC u.2) _).inter hP) ?_ ?_
  · rw [← iUnion_inter]; exact inter_eq_right.2 hcov
  · intro u v huv
    exact (hd huv).mono (interior_mono inter_subset_left) (interior_mono inter_subset_left)

/-- **Cells minus the translates of a solid**, cell by cell: the invariants of the cells minus that of the solid. -/
theorem dehnLocal_diff_translates {τ κ : Type} [Fintype τ] [Fintype κ] (t : τ → E) {C : κ → Set E} {P : Set E}
    (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hPd : Pairwise fun i j => Disjoint (interior (t i +ᵥ P)) (interior (t j +ᵥ P)))
    (hd : Pairwise fun u v : τ × κ => Disjoint (interior (-t u.1 +ᵥ C u.2)) (interior (-t v.1 +ᵥ C v.2)))
    (hcov : P ⊆ ⋃ u : τ × κ, -t u.1 +ᵥ C u.2) :
    ∑ k, dehnLocal (C k \ ⋃ i, interior (t i +ᵥ P)) = ∑ k, dehnSet (C k) - dehnSet P := by
  have h1 : ∀ k, dehnLocal (C k \ ⋃ i, interior (t i +ᵥ P)) =
      dehnSet (C k) - ∑ i, dehnSet (C k ∩ (t i +ᵥ P)) := by
    intro k
    have h := dehnLocal_diff (κ := Unit) (C := fun _ => C k) (Q := fun i => t i +ᵥ P) (fun _ => hC k)
      (fun i => isPoly_vadd hP _) (fun a b hab => absurd (Subsingleton.elim a b) hab) hPd
    simp only [iUnion_const, Finset.univ_unique, Finset.sum_singleton] at h
    exact h
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, dehnSet_exchange t hC hP hd hcov]

/-- **Cells minus the translates of a solid**, the cells taken together (disjoint interiors). -/
theorem dehnLocal_union_diff_translates {τ κ : Type} [Fintype τ] [Fintype κ] (t : τ → E) {C : κ → Set E}
    {P : Set E} (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hCd : Pairwise fun k k' => Disjoint (interior (C k)) (interior (C k')))
    (hPd : Pairwise fun i j => Disjoint (interior (t i +ᵥ P)) (interior (t j +ᵥ P)))
    (hd : Pairwise fun u v : τ × κ => Disjoint (interior (-t u.1 +ᵥ C u.2)) (interior (-t v.1 +ᵥ C v.2)))
    (hcov : P ⊆ ⋃ u : τ × κ, -t u.1 +ᵥ C u.2) :
    dehnLocal ((⋃ k, C k) \ ⋃ i, interior (t i +ᵥ P)) = ∑ k, dehnSet (C k) - dehnSet P := by
  rw [dehnLocal_diff hC (fun i => isPoly_vadd hP _) hCd hPd, dehnSet_exchange t hC hP hd hcov]

/-! ### The translations of a subgroup -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fact (finrank ℝ E = 3)] in
lemma norm_le_of_meet {r : ℝ} {S T : Set E} (hS : S ⊆ Metric.closedBall 0 r) (hT : T ⊆ Metric.closedBall 0 r)
    {l x : E} (h1 : x ∈ l +ᵥ S) (h2 : x ∈ T) : ‖l‖ ≤ 2 * r := by
  obtain ⟨s, hs, rfl⟩ := h1
  have h3 : ‖s‖ ≤ r := by simpa using hS hs
  have h4 : ‖l +ᵥ s‖ ≤ r := by simpa using hT h2
  rw [vadd_eq_add] at h4
  calc ‖l‖ = ‖(l + s) - s‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖l + s‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ 2 * r := by linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fact (finrank ℝ E = 3)] in
lemma pairwise_translates (L : AddSubgroup E) (F : Finset E) (hFL : ∀ l ∈ F, l ∈ L) {P : Set E}
    (hPd : ∀ l ∈ L, l ≠ 0 → Disjoint (interior P) (interior (l +ᵥ P))) :
    Pairwise fun i j : F => Disjoint (interior ((i : E) +ᵥ P)) (interior ((j : E) +ᵥ P)) := by
  intro i j hij
  have hl : (j : E) - i ∈ L := L.sub_mem (hFL _ j.2) (hFL _ i.2)
  have hne : (j : E) - i ≠ 0 := fun h => hij (Subtype.ext (sub_eq_zero.1 h).symm)
  have h := hPd _ hl hne
  rw [← disjoint_interior_vadd (i : E)] at h
  rwa [vadd_vadd, add_sub_cancel] at h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fact (finrank ℝ E = 3)] in
lemma pairwise_neg_translates (L : AddSubgroup E) (F : Finset E) (hFL : ∀ l ∈ F, l ∈ L) {κ : Type}
    {C : κ → Set E}
    (hd : ∀ l ∈ L, ∀ k k', (l ≠ 0 ∨ k ≠ k') → Disjoint (interior (C k)) (interior (l +ᵥ C k'))) :
    Pairwise fun u v : F × κ =>
      Disjoint (interior (-(u.1 : E) +ᵥ C u.2)) (interior (-(v.1 : E) +ᵥ C v.2)) := by
  intro u v huv
  have hl : (u.1 : E) - v.1 ∈ L := L.sub_mem (hFL _ u.1.2) (hFL _ v.1.2)
  have hne : (u.1 : E) - v.1 ≠ 0 ∨ u.2 ≠ v.2 := by
    by_contra hno
    push Not at hno
    exact huv (Prod.ext (Subtype.ext (sub_eq_zero.1 hno.1)) hno.2)
  have h := hd _ hl u.2 v.2 hne
  rw [← disjoint_interior_vadd (-(u.1 : E))] at h
  have e : -(u.1 : E) + ((u.1 : E) - v.1) = -(v.1 : E) := by abel
  rw [vadd_vadd, e] at h
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fact (finrank ℝ E = 3)] in
lemma cover_neg_translates (L : AddSubgroup E) (F : Finset E) {r : ℝ} (hF : ∀ l, l ∈ F ↔ l ∈ L ∧ ‖l‖ ≤ 2 * r)
    {κ : Type} {C : κ → Set E} {P : Set E} (hCr : ∀ k, C k ⊆ Metric.closedBall 0 r)
    (hPr : P ⊆ Metric.closedBall 0 r) (hcov : P ⊆ ⋃ l ∈ L, ⋃ k, l +ᵥ C k) :
    P ⊆ ⋃ u : F × κ, -(u.1 : E) +ᵥ C u.2 := by
  intro x hx
  have h := hcov hx
  simp only [mem_iUnion] at h
  obtain ⟨l, hl, k, hk⟩ := h
  have hn := norm_le_of_meet (hCr k) hPr hk hx
  have hm : -l ∈ F := (hF _).2 ⟨L.neg_mem hl, by rwa [norm_neg]⟩
  refine mem_iUnion.2 ⟨(⟨-l, hm⟩, k), ?_⟩
  show x ∈ -(-l) +ᵥ C k
  rwa [neg_neg]

/-- **Cells minus a packing.** `L` is a subgroup of translations with finitely many elements in every ball. If
the `L`-translates of the convex polytope `P` have pairwise disjoint interiors, and the `L`-translates of the
convex polytopes `C k` have pairwise disjoint interiors and cover `P`, then the cells minus the open solids have
total Dehn invariant (read from the sets) the cells' minus the solid's. -/
theorem dehnLocal_diff_subgroup (L : AddSubgroup E) (hfin : ∀ r : ℝ, {l : E | l ∈ L ∧ ‖l‖ ≤ r}.Finite)
    {κ : Type} [Fintype κ] {C : κ → Set E} {P : Set E} (hC : ∀ k, IsPoly (C k)) (hP : IsPoly P)
    (hPd : ∀ l ∈ L, l ≠ 0 → Disjoint (interior P) (interior (l +ᵥ P)))
    (hd : ∀ l ∈ L, ∀ k k', (l ≠ 0 ∨ k ≠ k') → Disjoint (interior (C k)) (interior (l +ᵥ C k')))
    (hcov : P ⊆ ⋃ l ∈ L, ⋃ k, l +ᵥ C k) :
    ∑ k, dehnLocal (C k \ ⋃ l ∈ L, interior (l +ᵥ P)) = ∑ k, dehnSet (C k) - dehnSet P := by
  classical
  have hB : Bornology.IsBounded (P ∪ ⋃ k, C k) :=
    hP.1.union ((Bornology.isBounded_iUnion).2 fun k => (hC k).1)
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : E)
  have hPr : P ⊆ Metric.closedBall 0 r := subset_union_left.trans hr
  have hCr : ∀ k, C k ⊆ Metric.closedBall 0 r :=
    fun k => (subset_iUnion C k).trans (subset_union_right.trans hr)
  let F : Finset E := (hfin (2 * r)).toFinset
  have hF : ∀ l, l ∈ F ↔ l ∈ L ∧ ‖l‖ ≤ 2 * r := fun l => by simp [F]
  have hFL : ∀ l ∈ F, l ∈ L := fun l hl => ((hF l).1 hl).1
  have hset : ∀ k, C k \ ⋃ l ∈ L, interior (l +ᵥ P) = C k \ ⋃ i : F, interior ((i : E) +ᵥ P) := by
    intro k; ext x; constructor
    · rintro ⟨hx, hno⟩
      refine ⟨hx, fun hmem => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact hno (mem_iUnion₂.2 ⟨i, hFL _ i.2, hi⟩)
    · rintro ⟨hx, hno⟩
      refine ⟨hx, fun hmem => ?_⟩
      obtain ⟨l, hl, hi⟩ := mem_iUnion₂.1 hmem
      have hn := norm_le_of_meet hPr (hCr k) (interior_subset hi) hx
      exact hno (mem_iUnion.2 ⟨⟨l, (hF l).2 ⟨hl, hn⟩⟩, hi⟩)
  simp_rw [hset]
  exact dehnLocal_diff_translates (fun i : F => (i : E)) hC hP (pairwise_translates L F hFL hPd)
    (pairwise_neg_translates L F hFL hd) (cover_neg_translates L F hF hCr hPr hcov)

/-- **Two tilings by the same translations.** If the `L`-translates of the convex polytopes `p k` have pairwise
disjoint interiors and cover the convex polytope `C`, and the `L`-translates of `C` have pairwise disjoint
interiors and cover every `p k`, then `dehnSet C = Σ k, dehnSet (p k)`. -/
theorem dehnSet_two_tilings (L : AddSubgroup E) (hfin : ∀ r : ℝ, {l : E | l ∈ L ∧ ‖l‖ ≤ r}.Finite)
    {κ : Type} [Fintype κ] {p : κ → Set E} {C : Set E} (hp : ∀ k, IsPoly (p k)) (hC : IsPoly C)
    (hpd : ∀ l ∈ L, ∀ k k', (l ≠ 0 ∨ k ≠ k') → Disjoint (interior (p k)) (interior (l +ᵥ p k')))
    (hpc : C ⊆ ⋃ l ∈ L, ⋃ k, l +ᵥ p k)
    (hCd : ∀ l ∈ L, l ≠ 0 → Disjoint (interior C) (interior (l +ᵥ C)))
    (hCc : ∀ k, p k ⊆ ⋃ l ∈ L, l +ᵥ C) :
    dehnSet C = ∑ k, dehnSet (p k) := by
  classical
  have hB : Bornology.IsBounded (C ∪ ⋃ k, p k) :=
    hC.1.union ((Bornology.isBounded_iUnion).2 fun k => (hp k).1)
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : E)
  have hCr : C ⊆ Metric.closedBall 0 r := subset_union_left.trans hr
  have hpr : ∀ k, p k ⊆ Metric.closedBall 0 r :=
    fun k => (subset_iUnion p k).trans (subset_union_right.trans hr)
  let F : Finset E := (hfin (2 * r)).toFinset
  have hF : ∀ l, l ∈ F ↔ l ∈ L ∧ ‖l‖ ≤ 2 * r := fun l => by simp [F]
  have hFL : ∀ l ∈ F, l ∈ L := fun l hl => ((hF l).1 hl).1
  have h1 := dehnSet_exchange (fun i : F => (i : E)) hp hC (pairwise_neg_translates L F hFL hpd)
    (cover_neg_translates L F hF hpr hCr hpc)
  have h2 : ∀ k, dehnSet (p k) = ∑ i : F, dehnSet (p k ∩ ((i : E) +ᵥ C)) := by
    intro k
    refine dehnSet_dissection (p := fun i : F => p k ∩ ((i : E) +ᵥ C)) (hp k)
      (fun i => (hp k).inter (isPoly_vadd hC _)) ?_ ?_
    · rw [← inter_iUnion]
      refine inter_eq_left.2 fun x hx => ?_
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hCc k hx)
      have hn := norm_le_of_meet hCr (hpr k) hxl hx
      exact mem_iUnion.2 ⟨⟨l, (hF l).2 ⟨hl, hn⟩⟩, hxl⟩
    · intro i j hij
      exact (pairwise_translates L F hFL hCd hij).mono (interior_mono inter_subset_right)
        (interior_mono inter_subset_right)
  rw [← h1]
  exact (Finset.sum_congr rfl fun k _ => (h2 k).symm)

end Diff

/-! ### Rigid motions keep the invariant read from the set -/

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ltcone_image (g : E ≃ᵃⁱ[ℝ] E) (P : Set E) (x : E) :
    ltcone (g '' P) (g x) = g.linearIsometryEquiv '' ltcone P x := by
  ext v; constructor
  · rintro ⟨⟨x', hx', hgx⟩, ε, hε, h⟩
    have hxx : x' = x := g.injective hgx
    subst hxx
    refine ⟨g.linearIsometryEquiv.symm v, ⟨hx', ε, hε, fun t ht hte => ?_⟩,
      g.linearIsometryEquiv.apply_symm_apply v⟩
    obtain ⟨y, hy, hgy⟩ := h t ht hte
    have h1 : g (x' + t • g.linearIsometryEquiv.symm v) = g y := by
      rw [motion_add, map_smul, LinearIsometryEquiv.apply_symm_apply, hgy]
    rw [g.injective h1]; exact hy
  · rintro ⟨w, ⟨hx, ε, hε, h⟩, rfl⟩
    refine ⟨mem_image_of_mem g hx, ε, hε, fun t ht hte => ?_⟩
    have h1 : g x + t • g.linearIsometryEquiv w = g (x + t • w) := by
      rw [motion_add, map_smul]
    rw [h1]; exact mem_image_of_mem g (h t ht hte)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma invSpace_image (L : E ≃ₗᵢ[ℝ] E) (T : Set E) :
    invSpace (L '' T) = (invSpace T).map (L.toLinearEquiv : E →ₗ[ℝ] E) := by
  ext d
  rw [mem_invSpace, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨L.symm d, ?_, L.apply_symm_apply d⟩
    rw [mem_invSpace]
    intro v hv s
    obtain ⟨w, hw, hwe⟩ := h (L v) (mem_image_of_mem L hv) s
    have e : w = v + s • L.symm d := L.injective (by rw [hwe, map_add, map_smul, L.apply_symm_apply])
    rw [← e]; exact hw
  · rintro ⟨d0, hd0, rfl⟩ v hv s
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w + s • d0, hd0 w hw s, ?_⟩
    rw [map_add, map_smul]; rfl

lemma thetaLoc_image (L : E ≃ₗᵢ[ℝ] E) (T : Set E) : thetaLoc (L '' T) = thetaLoc T := by
  unfold thetaLoc
  rw [invSpace_image, LinearEquiv.finrank_map_eq]
  by_cases h : finrank ℝ (invSpace T) = 1
  · rw [ite_eq_left h, ite_eq_left h, wedgeAngle_eq_in, wedgeAngle_eq_in,
      ← Submodule.map_orthogonal_equiv, wedgeAngleIn_image]
  · rw [ite_eq_right h, ite_eq_right h]

lemma edgeAngleLoc_image (g : E ≃ᵃⁱ[ℝ] E) (P : Set E) (x : E) :
    edgeAngleLoc (g '' P) (g x) = edgeAngleLoc P x := by
  unfold edgeAngleLoc
  rw [ltcone_image, thetaLoc_image]

/-- **Rigid motions keep the Dehn invariant read from the set.** -/
theorem dehnLocal_image (g : E ≃ᵃⁱ[ℝ] E) (P : Set E) : dehnLocal (g '' P) = dehnLocal P := by
  unfold dehnLocal
  apply finsum_congr; intro θ
  have h : {y | edgeAngleLoc (g '' P) y = θ} = g '' {x | edgeAngleLoc P x = θ} := by
    ext y; constructor
    · intro hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      show edgeAngleLoc P (g.symm y) = θ
      rw [← edgeAngleLoc_image g P (g.symm y), g.apply_symm_apply]; exact hy
    · rintro ⟨x, hx, rfl⟩
      show edgeAngleLoc (g '' P) (g x) = θ
      rw [edgeAngleLoc_image]; exact hx
  rw [h, g.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]

end Motion

end PacketsGen
