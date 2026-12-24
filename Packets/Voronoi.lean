/-
Lean companion of DICTO's paper "Reading the Voids", **Theorem 2, the lattice case: the room adaptor of a lattice
packing carries minus the Dehn invariant of the packed solid.**

`voronoi S p` is the Voronoi cell of the point `p` among the points of `S`. A lattice is the set of the integer
combinations of a basis of 3-space (`latticeOf b`); the room centres of a lattice packing are the points `c + l`,
`l` in the lattice.
* `voronoi_lattice`: the Voronoi cell of a lattice point set is a convex polytope with Dehn invariant zero, and
  its lattice translates cover space with pairwise disjoint interiors.
  Proof of the zero: the cell `V` of the lattice `L` and the cell `2 • V` of the lattice `2L` both tile by the
  translations of `2L` (the first with its eight translates by the sums of basis vectors), so
  `dehnSet (2 • V) = 8 • dehnSet V` (`dehnSet_two_tilings`), while `dehnSet (2 • V) = 2 • dehnSet V` (scaling).
* `roomAdaptor_dehn`: for a convex polytope `P` whose lattice translates have pairwise disjoint interiors,
  `dehnLocal (roomAdaptor b c P) = -dehnSet P`, where `roomAdaptor b c P` is the Voronoi cell of the room centre
  `c` minus the open solids (`dehnLocal_diff_subgroup`).
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.Adaptor

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

/-- **The Voronoi cell** of the point `p` among the points of `S`: the points at least as near to `p` as to every
point of `S`. -/
def voronoi (S : Set R3) (p : R3) : Set R3 := {x | ∀ q ∈ S, dist x p ≤ dist x q}

lemma dist_le_dist_iff (x p q : R3) : dist x p ≤ dist x q ↔ ⟪q - p, x⟫ ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    norm_sub_sq_real, inner_sub_left, real_inner_comm x q, real_inner_comm x p]
  constructor <;> intro h <;> linarith

lemma voronoi_subset_hsLe {S : Set R3} {p q : R3} (hq : q ∈ S) :
    voronoi S p ⊆ hsLe (q - p) ((‖q‖ ^ 2 - ‖p‖ ^ 2) / 2) :=
  fun x hx => (dist_le_dist_iff x p q).1 (hx q hq)

lemma voronoi_subset_hsGe {S : Set R3} {p q : R3} (hp : p ∈ S) :
    voronoi S q ⊆ hsGe (q - p) ((‖q‖ ^ 2 - ‖p‖ ^ 2) / 2) := by
  intro x hx
  rw [mem_hsGe]
  have h := (dist_le_dist_iff x q p).1 (hx p hp)
  rw [inner_sub_left] at h ⊢
  linarith

/-- The Voronoi cells of two different points of `S` have disjoint interiors. -/
theorem voronoi_disjoint {S : Set R3} {p q : R3} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    Disjoint (interior (voronoi S p)) (interior (voronoi S q)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have hc : q - p ≠ 0 := sub_ne_zero.2 hne.symm
  have a1 := interior_hsLe_lt hc (interior_mono (voronoi_subset_hsLe hq) h1)
  have a2 := interior_hsGe_lt hc (interior_mono (voronoi_subset_hsGe hp) h2)
  linarith

lemma voronoi_image (g : R3 ≃ₗᵢ[ℝ] R3) (S : Set R3) (p : R3) : voronoi (g '' S) (g p) = g '' voronoi S p := by
  ext x; constructor
  · intro hx
    refine ⟨g.symm x, fun q hq => ?_, g.apply_symm_apply x⟩
    have h := hx (g q) ⟨q, hq, rfl⟩
    rw [← g.dist_map (g.symm x) p, ← g.dist_map (g.symm x) q, g.apply_symm_apply]
    exact h
  · rintro ⟨y, hy, rfl⟩ q ⟨q0, hq0, rfl⟩
    rw [g.dist_map, g.dist_map]
    exact hy q0 hq0

/-- Every point lies in the Voronoi cell of a nearest point of `S`, when `S` is not empty and has finitely many
points in every ball. -/
theorem voronoi_cover_of_finite {S : Set R3} (hS : ∀ r : ℝ, {q : R3 | q ∈ S ∧ ‖q‖ ≤ r}.Finite) (hne : S.Nonempty)
    (x : R3) : ∃ q ∈ S, x ∈ voronoi S q := by
  obtain ⟨q0, hq0⟩ := hne
  have hN := hS (‖x‖ + dist x q0)
  have h0 : q0 ∈ {q : R3 | q ∈ S ∧ ‖q‖ ≤ ‖x‖ + dist x q0} := by
    refine ⟨hq0, ?_⟩
    have h := norm_sub_le x (x - q0)
    rw [sub_sub_cancel, ← dist_eq_norm] at h
    exact h
  obtain ⟨q1, hq1, hmin⟩ := Set.exists_min_image _ (fun q => dist x q) hN ⟨q0, h0⟩
  refine ⟨q1, hq1.1, fun q hq => ?_⟩
  by_cases hqN : ‖q‖ ≤ ‖x‖ + dist x q0
  · exact hmin q ⟨hq, hqN⟩
  · push Not at hqN
    have h1 : dist x q1 ≤ dist x q0 := hmin q0 h0
    have h2 : ‖q‖ ≤ ‖x‖ + dist x q := by
      have h := norm_sub_le x (x - q)
      rw [sub_sub_cancel, ← dist_eq_norm] at h
      exact h
    linarith

lemma dist_neg_add (t x p : R3) : dist (-t + x) p = dist x (t + p) := by
  rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

lemma voronoi_vadd (t : R3) (S : Set R3) (p : R3) : voronoi (t +ᵥ S) (t + p) = t +ᵥ voronoi S p := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  constructor
  · intro hx q hq
    have h := hx (t + q) (Set.vadd_mem_vadd_set hq)
    show dist (-t + x) p ≤ dist (-t + x) q
    rw [dist_neg_add, dist_neg_add]; exact h
  · intro hx q hq
    obtain ⟨s, hs, rfl⟩ := hq
    have h : dist (-t + x) p ≤ dist (-t + x) s := hx s hs
    rw [dist_neg_add, dist_neg_add] at h
    exact h

lemma vadd_orbit (L : AddSubgroup R3) (c : R3) {l : R3} (hl : l ∈ L) :
    l +ᵥ (c +ᵥ (L : Set R3)) = c +ᵥ (L : Set R3) := by
  ext x; constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨l + m, L.add_mem hl hm, ?_⟩
    show c + (l + m) = l + (c + m)
    abel
  · rintro ⟨m, hm, rfl⟩
    refine ⟨c + (m - l), ⟨m - l, L.sub_mem hm hl, rfl⟩, ?_⟩
    show l + (c + (m - l)) = c + m
    abel

lemma mem_orbit {L : AddSubgroup R3} (c : R3) {l : R3} (hl : l ∈ L) : c + l ∈ c +ᵥ (L : Set R3) :=
  ⟨l, hl, rfl⟩

lemma self_mem_orbit (L : AddSubgroup R3) (c : R3) : c ∈ c +ᵥ (L : Set R3) :=
  ⟨0, L.zero_mem, add_zero c⟩

lemma voronoi_lattice_translate (L : AddSubgroup R3) (c : R3) {l : R3} (hl : l ∈ L) :
    voronoi (c +ᵥ (L : Set R3)) (c + l) = l +ᵥ voronoi (c +ᵥ (L : Set R3)) c := by
  have h := voronoi_vadd l (c +ᵥ (L : Set R3)) c
  rw [vadd_orbit L c hl, add_comm] at h
  exact h

lemma norm_le_dist_add (c x l : R3) : ‖l‖ ≤ dist x c + dist x (c + l) := by
  have h : dist c (c + l) = ‖l‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  rw [← h, dist_comm x c]
  exact dist_triangle _ _ _

/-- What is used of a lattice: finitely many points in every ball, and a point within a fixed distance of every
point of space. -/
structure IsLat (L : AddSubgroup R3) : Prop where
  fin : ∀ r : ℝ, {l : R3 | l ∈ L ∧ ‖l‖ ≤ r}.Finite
  dense : ∃ ρ : ℝ, ∀ x : R3, ∃ l ∈ L, ‖x - l‖ ≤ ρ

/-- Every point lies in the Voronoi cell of a nearest centre. -/
theorem voronoi_cover {L : AddSubgroup R3} (hL : IsLat L) (c x : R3) :
    ∃ l ∈ L, x ∈ voronoi (c +ᵥ (L : Set R3)) (c + l) := by
  have hN : {l : R3 | l ∈ L ∧ ‖l‖ ≤ 2 * dist x c}.Finite := hL.fin _
  have h0 : (0 : R3) ∈ {l : R3 | l ∈ L ∧ ‖l‖ ≤ 2 * dist x c} :=
    ⟨L.zero_mem, by rw [norm_zero]; positivity⟩
  obtain ⟨l0, hl0, hmin⟩ := Set.exists_min_image _ (fun l => dist x (c + l)) hN ⟨0, h0⟩
  refine ⟨l0, hl0.1, ?_⟩
  rintro q ⟨m, hm, rfl⟩
  show dist x (c + l0) ≤ dist x (c + m)
  by_cases hmN : ‖m‖ ≤ 2 * dist x c
  · exact hmin m ⟨hm, hmN⟩
  · push Not at hmN
    have h1 : dist x (c + l0) ≤ dist x (c + 0) := hmin 0 h0
    rw [add_zero] at h1
    have h2 := norm_le_dist_add c x m
    linarith

lemma voronoi_subset_ball {L : AddSubgroup R3} {ρ : ℝ} (hρ : ∀ x : R3, ∃ l ∈ L, ‖x - l‖ ≤ ρ) (c : R3) :
    voronoi (c +ᵥ (L : Set R3)) c ⊆ Metric.closedBall c ρ := by
  intro x hx
  obtain ⟨l, hl, h⟩ := hρ (x - c)
  have h1 : dist x c ≤ dist x (c + l) := hx (c + l) ⟨l, hl, rfl⟩
  rw [Metric.mem_closedBall]
  have e : dist x (c + l) = ‖x - c - l‖ := by rw [dist_eq_norm]; congr 1; abel
  linarith

/-- The Voronoi cell of a lattice point set is a convex polytope. -/
theorem voronoi_isPoly {L : AddSubgroup R3} (hL : IsLat L) (c : R3) :
    IsPoly (voronoi (c +ᵥ (L : Set R3)) c) := by
  classical
  obtain ⟨ρ, hρ⟩ := hL.dense
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨l, -, h⟩ := hρ 0
    exact (norm_nonneg _).trans h
  refine ⟨(Metric.isBounded_closedBall).subset (voronoi_subset_ball hρ c), ?_⟩
  let N : Finset R3 := (hL.fin (2 * ρ + 1)).toFinset
  have hN : ∀ l, l ∈ N ↔ l ∈ L ∧ ‖l‖ ≤ 2 * ρ + 1 := fun l => by simp [N]
  let a : {l // l ∈ N} → R3 := fun l => (c + (l : R3)) - c
  let β : {l // l ∈ N} → ℝ := fun l => (‖c + (l : R3)‖ ^ 2 - ‖c‖ ^ 2) / 2
  have hmem : ∀ y : R3, y ∈ sol a β ↔ ∀ l : {l // l ∈ N}, dist y c ≤ dist y (c + (l : R3)) :=
    fun y => forall_congr' fun l => (dist_le_dist_iff y c (c + (l : R3))).symm
  refine ⟨{l // l ∈ N}, inferInstance, a, β, ?_⟩
  apply Subset.antisymm
  · intro x hx
    rw [hmem]
    intro l
    exact hx _ ⟨l, ((hN l).1 l.2).1, rfl⟩
  · intro x hx
    have key : ∀ y ∈ sol a β, dist y c ≤ ρ + 1 / 2 → dist y c ≤ ρ := by
      intro y hy hy2
      obtain ⟨l, hl, h⟩ := hρ (y - c)
      have h1 : dist y (c + l) ≤ ρ := by
        have e : dist y (c + l) = ‖y - c - l‖ := by rw [dist_eq_norm]; congr 1; abel
        rw [e]; exact h
      have h2 : ‖l‖ ≤ 2 * ρ + 1 := by
        have := norm_le_dist_add c y l
        linarith
      have h3 := (hmem y).1 hy ⟨l, (hN l).2 ⟨hl, h2⟩⟩
      exact h3.trans h1
    have hc : c ∈ sol a β := by
      rw [hmem]; intro l; rw [dist_self]; exact dist_nonneg
    have hxρ : dist x c ≤ ρ := by
      by_contra hgt
      push Not at hgt
      by_cases hle : dist x c ≤ ρ + 1 / 2
      · exact absurd (key x hx hle) (not_le.2 hgt)
      · push Not at hle
        have hd : 0 < dist x c := by linarith
        have hs0 : 0 ≤ (ρ + 1 / 2) / dist x c := by positivity
        have hs1 : (ρ + 1 / 2) / dist x c ≤ 1 := by rw [div_le_one hd]; exact hle.le
        have hy : (1 - (ρ + 1 / 2) / dist x c) • c + ((ρ + 1 / 2) / dist x c) • x ∈ sol a β :=
          convex_sol a β hc hx (by linarith) hs0 (by ring)
        have hyd : dist ((1 - (ρ + 1 / 2) / dist x c) • c + ((ρ + 1 / 2) / dist x c) • x) c = ρ + 1 / 2 := by
          have e : (1 - (ρ + 1 / 2) / dist x c) • c + ((ρ + 1 / 2) / dist x c) • x - c =
              ((ρ + 1 / 2) / dist x c) • (x - c) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm]
          exact div_mul_cancel₀ _ hd.ne'
        have h := key _ hy hyd.le
        linarith
    rintro q ⟨l, hl, rfl⟩
    show dist x c ≤ dist x (c + l)
    by_cases hln : ‖l‖ ≤ 2 * ρ + 1
    · exact (hmem x).1 hx ⟨l, (hN l).2 ⟨hl, hln⟩⟩
    · push Not at hln
      have := norm_le_dist_add c x l
      linarith

/-! ### The doubled lattice -/

/-- The lattice `2L`. -/
def dbl (L : AddSubgroup R3) : AddSubgroup R3 where
  carrier := {x | ∃ l ∈ L, x = (2 : ℝ) • l}
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨l + m, L.add_mem hl hm, by rw [smul_add]⟩
  neg_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨-l, L.neg_mem hl, by rw [smul_neg]⟩

lemma dbl_le {L : AddSubgroup R3} {x : R3} (hx : x ∈ dbl L) : x ∈ L := by
  obtain ⟨l, hl, rfl⟩ := hx
  rw [two_smul]; exact L.add_mem hl hl

lemma IsLat.dbl {L : AddSubgroup R3} (hL : IsLat L) : IsLat (dbl L) := by
  refine ⟨fun r => (hL.fin r).subset fun l hl => ⟨dbl_le hl.1, hl.2⟩, ?_⟩
  obtain ⟨ρ, hρ⟩ := hL.dense
  refine ⟨2 * ρ, fun x => ?_⟩
  obtain ⟨l, hl, h⟩ := hρ ((1 / 2 : ℝ) • x)
  refine ⟨(2 : ℝ) • l, ⟨l, hl, rfl⟩, ?_⟩
  have e : x - (2 : ℝ) • l = (2 : ℝ) • ((1 / 2 : ℝ) • x - l) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [e, norm_smul, Real.norm_ofNat]
  linarith

lemma dist_two (x y : R3) : dist x ((2 : ℝ) • y) = 2 * dist ((2 : ℝ)⁻¹ • x) y := by
  have e : x = (2 : ℝ) • ((2 : ℝ)⁻¹ • x) := by rw [smul_smul]; norm_num
  conv_lhs => rw [e]
  rw [dist_smul₀, Real.norm_ofNat]

lemma voronoi_dbl (L : AddSubgroup R3) (c : R3) :
    voronoi (((2 : ℝ) • c) +ᵥ (dbl L : Set R3)) ((2 : ℝ) • c) = (2 : ℝ) • voronoi (c +ᵥ (L : Set R3)) c := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
  constructor
  · intro hx q hq
    obtain ⟨l, hl, rfl⟩ := hq
    have h : dist x ((2 : ℝ) • c) ≤ dist x ((2 : ℝ) • c + (2 : ℝ) • l) :=
      hx _ ⟨(2 : ℝ) • l, ⟨l, hl, rfl⟩, rfl⟩
    show dist ((2 : ℝ)⁻¹ • x) c ≤ dist ((2 : ℝ)⁻¹ • x) (c + l)
    rw [← smul_add, dist_two, dist_two] at h
    linarith
  · intro hx q hq
    obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := hq
    have h : dist ((2 : ℝ)⁻¹ • x) c ≤ dist ((2 : ℝ)⁻¹ • x) (c + l) := hx (c + l) ⟨l, hl, rfl⟩
    show dist x ((2 : ℝ) • c) ≤ dist x ((2 : ℝ) • c + (2 : ℝ) • l)
    rw [← smul_add, dist_two, dist_two]
    linarith

/-! ### The lattice of a basis -/

/-- **The lattice** of the basis `b` of 3-space: the integer combinations of the three basis vectors. -/
def latticeOf (b : Basis (Fin 3) ℝ R3) : AddSubgroup R3 := (Submodule.span ℤ (Set.range b)).toAddSubgroup

lemma mem_latticeOf {b : Basis (Fin 3) ℝ R3} {x : R3} :
    x ∈ latticeOf b ↔ x ∈ Submodule.span ℤ (Set.range b) := Iff.rfl

theorem isLat_latticeOf (b : Basis (Fin 3) ℝ R3) : IsLat (latticeOf b) := by
  constructor
  · intro r
    have hd : DiscreteTopology (Submodule.span ℤ (Set.range b)) := inferInstance
    have hd' : DiscreteTopology (latticeOf b) := hd
    have hcl : IsClosed ((latticeOf b : AddSubgroup R3) : Set R3) := AddSubgroup.isClosed_of_discreteTopology
    have h := Metric.finite_isBounded_inter_isClosed (s := ((latticeOf b : AddSubgroup R3) : Set R3))
      DiscreteTopology.isDiscrete (Metric.isBounded_closedBall (x := (0 : R3)) (r := r)) hcl
    refine h.subset fun l hl => ⟨?_, hl.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hl.2
  · refine ⟨∑ i, ‖b i‖, fun x => ⟨(ZSpan.floor b x : R3), (ZSpan.floor b x).2, ?_⟩⟩
    have h := ZSpan.norm_fract_le b x
    rwa [ZSpan.fract_apply] at h

/-- The sum of the basis vectors `b i` with `ε i = 1`. -/
noncomputable def cornerOf (b : Basis (Fin 3) ℝ R3) (ε : Fin 3 → Fin 2) : R3 := ∑ i, (((ε i : ℕ) : ℝ)) • b i

lemma int_smul_mem (b : Basis (Fin 3) ℝ R3) (n : Fin 3 → ℤ) : ∑ i, ((n i : ℝ)) • b i ∈ latticeOf b := by
  rw [mem_latticeOf]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma cornerOf_mem (b : Basis (Fin 3) ℝ R3) (ε : Fin 3 → Fin 2) : cornerOf b ε ∈ latticeOf b := by
  have h := int_smul_mem b (fun i => ((ε i : ℕ) : ℤ))
  simpa [cornerOf] using h

lemma repr_int {b : Basis (Fin 3) ℝ R3} {l : R3} (hl : l ∈ latticeOf b) (i : Fin 3) :
    ∃ n : ℤ, b.repr l i = n := by
  obtain ⟨n, hn⟩ := (b.mem_span_iff_repr_mem ℤ l).1 hl i
  exact ⟨n, by rw [← hn]; simp⟩

lemma repr_cornerOf (b : Basis (Fin 3) ℝ R3) (ε : Fin 3 → Fin 2) (i : Fin 3) :
    b.repr (cornerOf b ε) i = ((ε i : ℕ) : ℝ) := by
  unfold cornerOf
  rw [b.repr_sum_self]

/-- Every lattice vector is twice a lattice vector plus a sum of basis vectors. -/
lemma lattice_decomp {b : Basis (Fin 3) ℝ R3} {l : R3} (hl : l ∈ latticeOf b) :
    ∃ m ∈ latticeOf b, ∃ ε : Fin 3 → Fin 2, l = (2 : ℝ) • m + cornerOf b ε := by
  choose n hn using repr_int hl
  have hr : ∀ i, 0 ≤ n i % 2 ∧ n i % 2 < 2 := fun i => ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨∑ i, ((n i / 2 : ℤ) : ℝ) • b i, int_smul_mem b _, fun i => ⟨(n i % 2).toNat, by have := hr i; omega⟩, ?_⟩
  have hl' : l = ∑ i, (n i : ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr l]
    exact Finset.sum_congr rfl fun i _ => by rw [hn i]
  rw [hl', cornerOf, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  have h1 : (((n i % 2).toNat : ℕ) : ℤ) = n i % 2 := Int.toNat_of_nonneg (hr i).1
  have h2 : n i = 2 * (n i / 2) + n i % 2 := (Int.mul_ediv_add_emod (n i) 2).symm
  have h3 : ((n i : ℤ) : ℝ) = 2 * ((n i / 2 : ℤ) : ℝ) + (((n i % 2).toNat : ℕ) : ℝ) := by
    have : (((n i % 2).toNat : ℕ) : ℝ) = ((n i % 2 : ℤ) : ℝ) := by exact_mod_cast h1
    rw [this]; exact_mod_cast h2
  exact h3

/-- The decomposition is unique. -/
lemma lattice_decomp_unique {b : Basis (Fin 3) ℝ R3} {m m' : R3} (hm : m ∈ latticeOf b) (hm' : m' ∈ latticeOf b)
    {ε ε' : Fin 3 → Fin 2} (h : (2 : ℝ) • m + cornerOf b ε = (2 : ℝ) • m' + cornerOf b ε') :
    m = m' ∧ ε = ε' := by
  choose n hn using repr_int hm
  choose n' hn' using repr_int hm'
  have hi : ∀ i, n i = n' i ∧ ε i = ε' i := by
    intro i
    have h1 := congrArg (fun v => b.repr v i) h
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, repr_cornerOf, hn, hn'] at h1
    have h2 : 2 * n i + ((ε i : ℕ) : ℤ) = 2 * n' i + ((ε' i : ℕ) : ℤ) := by exact_mod_cast h1
    have h3 := (ε i).2
    have h4 := (ε' i).2
    constructor
    · omega
    · apply Fin.ext; omega
  refine ⟨b.repr.injective (Finsupp.ext fun i => by rw [hn, hn', (hi i).1]), funext fun i => (hi i).2⟩

/-- **The Voronoi cell of a lattice has Dehn invariant zero.** -/
theorem voronoi_dehn_zero (b : Basis (Fin 3) ℝ R3) (c : R3) :
    dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) = 0 := by
  classical
  have hL := isLat_latticeOf b
  have hL2 := hL.dbl
  have hV := voronoi_isPoly hL c
  have hp : ∀ ε : Fin 3 → Fin 2, voronoi (c +ᵥ (latticeOf b : Set R3)) (c + cornerOf b ε) =
      cornerOf b ε +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c :=
    fun ε => voronoi_lattice_translate _ c (cornerOf_mem b ε)
  have hC : voronoi (((2 : ℝ) • c) +ᵥ (dbl (latticeOf b) : Set R3)) ((2 : ℝ) • c) =
      (2 : ℝ) • voronoi (c +ᵥ (latticeOf b : Set R3)) c := voronoi_dbl _ c
  have hmain := dehnSet_two_tilings (dbl (latticeOf b)) hL2.fin
    (p := fun ε : Fin 3 → Fin 2 => voronoi (c +ᵥ (latticeOf b : Set R3)) (c + cornerOf b ε))
    (C := voronoi (((2 : ℝ) • c) +ᵥ (dbl (latticeOf b) : Set R3)) ((2 : ℝ) • c))
    (fun ε => by rw [hp ε]; exact isPoly_vadd hV _) (voronoi_isPoly hL2 _) ?_ ?_ ?_ ?_
  · rw [hC, dehnSet_smul_set two_pos] at hmain
    simp only [hp, dehnSet_vadd, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const] at hmain
    have h8 : (2 : ℝ) • dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) =
        (8 : ℝ) • dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) := by
      rw [hmain, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
    have h6 : (6 : ℝ) • dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) = 0 := by
      have e : (6 : ℝ) = 8 - 2 := by norm_num
      rw [e, sub_smul, ← h8, sub_self]
    rcases smul_eq_zero.1 h6 with h | h
    · norm_num at h
    · exact h
  · -- the translates of the eight cells have disjoint interiors
    rintro l' hl' ε ε' hne
    obtain ⟨m, hm, rfl⟩ := hl'
    have hl : (2 : ℝ) • m ∈ latticeOf b := dbl_le ⟨m, hm, rfl⟩
    have e1 : (2 : ℝ) • m +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) (c + cornerOf b ε') =
        voronoi (c +ᵥ (latticeOf b : Set R3)) (c + (cornerOf b ε' + (2 : ℝ) • m)) := by
      rw [hp, vadd_vadd, ← voronoi_lattice_translate _ c
        ((latticeOf b).add_mem hl (cornerOf_mem b ε')), add_comm ((2 : ℝ) • m)]
    rw [e1]
    apply voronoi_disjoint (mem_orbit c (cornerOf_mem b ε))
      (mem_orbit c ((latticeOf b).add_mem (cornerOf_mem b ε') hl))
    intro heq
    have h2 : (2 : ℝ) • (0 : R3) + cornerOf b ε = (2 : ℝ) • m + cornerOf b ε' := by
      rw [smul_zero, zero_add, add_comm]; exact add_left_cancel heq
    obtain ⟨h3, h4⟩ := lattice_decomp_unique (latticeOf b).zero_mem hm h2
    rcases hne with h | h
    · exact h (by rw [← h3, smul_zero])
    · exact h h4
  · -- they cover
    intro x _
    obtain ⟨l, hl, hx⟩ := voronoi_cover hL c x
    obtain ⟨m, hm, ε, rfl⟩ := lattice_decomp hl
    refine mem_iUnion₂.2 ⟨(2 : ℝ) • m, ⟨m, hm, rfl⟩, mem_iUnion.2 ⟨ε, ?_⟩⟩
    have hl2 : (2 : ℝ) • m ∈ latticeOf b := dbl_le ⟨m, hm, rfl⟩
    rw [hp, vadd_vadd, ← voronoi_lattice_translate _ c ((latticeOf b).add_mem hl2 (cornerOf_mem b ε))]
    exact hx
  · -- the translates of the doubled cell have disjoint interiors
    intro l' hl' hne
    rw [← voronoi_lattice_translate _ _ hl']
    apply voronoi_disjoint (self_mem_orbit _ _) (mem_orbit _ hl')
    intro heq
    exact hne (by simpa using heq.symm)
  · -- and cover
    intro ε x _
    obtain ⟨l', hl', hx⟩ := voronoi_cover hL2 ((2 : ℝ) • c) x
    refine mem_iUnion₂.2 ⟨l', hl', ?_⟩
    rw [← voronoi_lattice_translate _ _ hl']
    exact hx

/-- **The room adaptor** of the packing of the solid `P` on the lattice of `b`, at the room centre `c`: the
Voronoi cell of `c` among the room centres `c + l` minus the open solids `l +ᵥ P`, `l` in the lattice. -/
def roomAdaptor (b : Basis (Fin 3) ℝ R3) (c : R3) (P : Set R3) : Set R3 :=
  voronoi (c +ᵥ (latticeOf b : Set R3)) c \ ⋃ l ∈ latticeOf b, interior (l +ᵥ P)

/-- **The Voronoi cell of a lattice**: a convex polytope with Dehn invariant zero whose lattice translates cover
space and have pairwise disjoint interiors. -/
theorem voronoi_lattice (b : Basis (Fin 3) ℝ R3) (c : R3) :
    IsPoly (voronoi (c +ᵥ (latticeOf b : Set R3)) c) ∧
    dehnSet (voronoi (c +ᵥ (latticeOf b : Set R3)) c) = 0 ∧
    (⋃ l ∈ latticeOf b, l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c) = univ ∧
    ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior (voronoi (c +ᵥ (latticeOf b : Set R3)) c))
      (interior (l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c)) := by
  have hL := isLat_latticeOf b
  refine ⟨voronoi_isPoly hL c, voronoi_dehn_zero b c, ?_, ?_⟩
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨l, hl, hx⟩ := voronoi_cover hL c x
    refine mem_iUnion₂.2 ⟨l, hl, ?_⟩
    rw [← voronoi_lattice_translate _ _ hl]
    exact hx
  · intro l hl hne
    rw [← voronoi_lattice_translate _ _ hl]
    apply voronoi_disjoint (self_mem_orbit _ _) (mem_orbit _ hl)
    intro heq
    exact hne (by simpa using heq.symm)

/-- **Theorem 2, the lattice case.** If the translates of the convex polytope `P` by the lattice of `b` have
pairwise disjoint interiors (a lattice packing of `P`), the room adaptor at any room centre `c` has Dehn
invariant, read from the set, minus that of `P`. -/
theorem roomAdaptor_dehn (b : Basis (Fin 3) ℝ R3) (c : R3) {P : Set R3} (hP : IsPoly P)
    (hpack : ∀ l ∈ latticeOf b, l ≠ 0 → Disjoint (interior P) (interior (l +ᵥ P))) :
    dehnLocal (roomAdaptor b c P) = -dehnSet P := by
  obtain ⟨hV, h0, hcov, hd⟩ := voronoi_lattice b c
  have h := dehnLocal_diff_subgroup (latticeOf b) (isLat_latticeOf b).fin (κ := Unit)
    (C := fun _ => voronoi (c +ᵥ (latticeOf b : Set R3)) c) (fun _ => hV) hP hpack ?_ ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton, h0, zero_sub] at h
    exact h
  · intro l hl k k' hne
    rcases hne with h1 | h1
    · exact hd l hl h1
    · exact absurd (Subsingleton.elim k k') h1
  · intro x _
    have hx : x ∈ ⋃ l ∈ latticeOf b, l +ᵥ voronoi (c +ᵥ (latticeOf b : Set R3)) c := by
      rw [hcov]; exact mem_univ x
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨(), hxl⟩⟩

end PacketsGen
