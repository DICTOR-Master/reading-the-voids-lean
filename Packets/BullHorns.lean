/-
Lean companion of DICTO's paper "Reading the Voids", **Theorem 2, DICTO's Bull-horns OG adaptor.**

The body-centred double network (paper #36), at the scale of `ogSet` (the paper's lengths times 342): the OGs sit at
the sites `bullH · (i, j, k)`, `i`, `j`, `k` whole numbers all even or all odd, `bullH = 76 + 76√5` (342 times the
paper's `a/2 = 4φ/9`); the holes are the other points `bullH · (i, j, k)`. The Bull-horns OG adaptor `bullHorns` is
the Voronoi cell of the hole `(bullH, 0, 0)` among all holes, minus the open OGs.
* `bullHorns_dehn`: `dehnLocal bullHorns = -(1/3) • dehnSet ogSet`, and it is not zero.
Proof. The OGs at the sites have pairwise disjoint interiors (`og_bcc_packing`: an OG lies in `|x i| ≤ 228 < bullH`
and in `±x 0 ± x 1 ± x 2 ≤ (3/2) bullH`, bounds read from its faces by checked certificates). The Voronoi cells of
the holes cover space with disjoint interiors; the cell of `(bullH, 0, 0)` is the solid `|x 1|, |x 2| ≤ bullH/2`,
`|x 0 - bullH| + |x 1| ≤ bullH`, `|x 0 - bullH| + |x 2| ≤ bullH` (`cell0_eq`), whose face normals are among those of
the cube and the rhombic dodecahedron, so its Dehn invariant is zero (the Canon's
`dehnSet_sol_eq_zero_of_rational`). The holes are the translates by the sites of three holes, `(bullH, 0, 0)`,
`(0, bullH, 0)`, `(0, 0, bullH)`; by `dehnLocal_diff_subgroup` the three adaptors together carry `-dehnSet ogSet`.
The rotation `rot3 : (x, y, z) ↦ (z, x, y)` keeps the OG (`rot3_og`, checked on the face codes), the sites and the
holes, and carries each of the three adaptors to the next; rigid motions keep `dehnLocal` (`dehnLocal_image`).
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.Voronoi
public import Packets.OGDehn

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

set_option maxRecDepth 20000

/-! ### Bounds of the OG read from its faces -/

lemma ogSet_eq : ogSet = sol ogSol.n ogSol.b := by
  unfold ogSet; rw [ogN_eq, ogB_eq]

/-- The check of a bound `⟪u, x⟫ ≤ β` on the OG: a certificate `c` and `λ β ≥ Σ μ b`. -/
def bndOK (u : V3) (c : BCert 80) (β : Zd) : Bool :=
  ogSol.bOK u c && znn 5 (zsub (zmul 5 c.lam β)
    (zadd (zadd (zmul 5 c.μ1 (ogSol.B c.c1)) (zmul 5 c.μ2 (ogSol.B c.c2))) (zmul 5 c.μ3 (ogSol.B c.c3))))

lemma og_le_of_bnd {u : V3} {c : BCert 80} {β : Zd} (h : bndOK u c β = true) {x : R3} (hx : x ∈ ogSet) :
    ⟪evv 5 u, x⟫ ≤ ev 5 β := by
  simp only [bndOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [ogSet_eq] at hx
  have hb := ogSol.le_of_bcert (by norm_num) h1 hx
  have hl : 0 < ev 5 c.lam := by
    simp only [Solid.bOK, Bool.and_eq_true] at h1
    exact zpos_spec (by norm_num) h1.1.2
  have h3 := znn_spec (d := 5) (by norm_num) h2
  simp only [ev_sub, ev_add, ev_mul] at h3
  refine hb.trans ?_
  rw [div_le_iff₀ hl]
  simp only [Solid.b]
  linarith

lemma og_axis_ok : ∀ t, bndOK (Solid.axis t) (ogBd t) (228, 0) = true := by decide +kernel

/-- The OG lies in the cube `|x i| ≤ 228`. -/
lemma og_coord {x : R3} (hx : x ∈ ogSet) (i : Fin 3) : |x i| ≤ 228 := by
  have hb : ∀ t, ⟪evv 5 (Solid.axis t), x⟫ ≤ 228 := fun t => by
    have h := og_le_of_bnd (og_axis_ok t) hx
    simpa [ev] using h
  have e0 : ⟪evv 5 (Solid.axis 0), x⟫ = x 0 := by simp [Solid.axis, evv, ev, inner3]
  have e1 : ⟪evv 5 (Solid.axis 1), x⟫ = -x 0 := by simp [Solid.axis, evv, ev, inner3]
  have e2 : ⟪evv 5 (Solid.axis 2), x⟫ = x 1 := by simp [Solid.axis, evv, ev, inner3]
  have e3 : ⟪evv 5 (Solid.axis 3), x⟫ = -x 1 := by simp [Solid.axis, evv, ev, inner3]
  have e4 : ⟪evv 5 (Solid.axis 4), x⟫ = x 2 := by simp [Solid.axis, evv, ev, inner3]
  have e5 : ⟪evv 5 (Solid.axis 5), x⟫ = -x 2 := by simp [Solid.axis, evv, ev, inner3]
  have a0 := hb 0; have a1 := hb 1; have a2 := hb 2; have a3 := hb 3; have a4 := hb 4; have a5 := hb 5
  rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5
  rw [abs_le]
  rcases fin3_cases i with rfl | rfl | rfl <;> constructor <;> linarith

/-- The direction `(±1, ±1, ±1)`. -/
def diagU (s : Fin 3 → Bool) : V3 := fun t => (if s t then 1 else -1, 0)

lemma og_diag_ok : ∀ s : Fin 3 → Bool,
    ∃ k : Fin 80, bndOK (diagU s) ⟨k, k, k, (1, 0), (0, 0), (0, 0), (3, -1)⟩ (114, 114) = true := by
  decide +kernel

lemma og_diag {x : R3} (hx : x ∈ interior ogSet) (s : Fin 3 → Bool) :
    (if s 0 then (1 : ℝ) else -1) * x 0 + (if s 1 then (1 : ℝ) else -1) * x 1 +
      (if s 2 then (1 : ℝ) else -1) * x 2 < 114 + 114 * √5 := by
  obtain ⟨k, hk⟩ := og_diag_ok s
  have hsub : ogSet ⊆ hsLe (evv 5 (diagU s)) (ev 5 (114, 114)) := fun y hy => og_le_of_bnd hk hy
  have hne : evv 5 (diagU s) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : R3 => v 0) h0
    simp only [evv, ev, diagU] at h1
    cases h : s 0 <;> simp [h] at h1
  have h := interior_hsLe_lt hne (interior_mono hsub hx)
  have e : ⟪evv 5 (diagU s), x⟫ = (if s 0 then (1 : ℝ) else -1) * x 0 +
      (if s 1 then (1 : ℝ) else -1) * x 1 + (if s 2 then (1 : ℝ) else -1) * x 2 := by
    rw [evv, inner3]
    simp only [ev, diagU]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> simp
  rw [e] at h
  simpa [ev] using h

/-- Inside the OG, `±x 0 ± x 1 ± x 2 < 114 + 114√5`. -/
lemma og_diag_lt {x : R3} (hx : x ∈ interior ogSet) {e0 e1 e2 : ℝ} (h0 : e0 = 1 ∨ e0 = -1)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1) :
    e0 * x 0 + e1 * x 1 + e2 * x 2 < 114 + 114 * √5 := by
  have h := og_diag hx ![decide (e0 = 1), decide (e1 = 1), decide (e2 = 1)]
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    norm_num at h ⊢ <;> linarith

/-! ### The rotation `(x, y, z) ↦ (z, x, y)` -/

/-- The rotation `(x, y, z) ↦ (z, x, y)` of 3-space. -/
noncomputable def rot3 : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := !₂[x 2, x 0, x 1]
  map_add' x y := by ext t; fin_cases t <;> simp
  map_smul' c x := by ext t; fin_cases t <;> simp
  invFun x := !₂[x 1, x 2, x 0]
  left_inv x := by ext t; fin_cases t <;> simp
  right_inv x := by ext t; fin_cases t <;> simp
  norm_map' x := by
    show ‖(!₂[x 2, x 0, x 1] : R3)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]
    ring

lemma rot3_apply (x : R3) : rot3 x = !₂[x 2, x 0, x 1] := rfl

lemma rot3_cube (x : R3) : rot3 (rot3 (rot3 x)) = x := by
  ext t; fin_cases t <;> simp [rot3_apply]

lemma rot3_evv (v : V3) : rot3 (evv 5 v) = evv 5 ![v 2, v 0, v 1] := by
  ext t; fin_cases t <;> simp [rot3_apply, evv]

lemma evv_zmul (c : Zd) (v : V3) : evv 5 (fun t => zmul 5 c (v t)) = ev 5 c • evv 5 v := by
  ext t; fin_cases t <;> simp [evv, ev_mul]

/-- Every face of the OG is the rotated image of a face: the same plane, the normals being positive multiples
(`b' · rot n = b · n'` with `b, b' > 0`). -/
lemma og_rot_ok : ∀ k' : Fin 80, ∃ k : Fin 80,
    (veq (fun t => zmul 5 (ogSol.B k') (![ogSol.N k 2, ogSol.N k 0, ogSol.N k 1] t))
      (fun t => zmul 5 (ogSol.B k) (ogSol.N k' t)) && zpos 5 (ogSol.B k) && zpos 5 (ogSol.B k')) = true := by
  decide +kernel

/-- The rotation keeps the OG. -/
theorem rot3_og : rot3 '' ogSet = ogSet := by
  have hmap : ∀ x ∈ ogSet, rot3 x ∈ ogSet := by
    intro x hx
    rw [ogSet_eq] at hx ⊢
    intro k'
    obtain ⟨k, hk⟩ := og_rot_ok k'
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨hv, hb⟩, hb'⟩ := hk
    have hbp := zpos_spec (d := 5) (by norm_num) hb
    have hbp' := zpos_spec (d := 5) (by norm_num) hb'
    have e1 := congrArg (evv 5) (veq_spec hv)
    rw [evv_zmul, evv_zmul, ← rot3_evv] at e1
    have e2 : ogSol.b k' * ⟪ogSol.n k, x⟫ = ogSol.b k * ⟪ogSol.n k', rot3 x⟫ := by
      rw [← rot3.inner_map_map (ogSol.n k) x, ← real_inner_smul_left, ← real_inner_smul_left]
      exact congrArg (fun v => ⟪v, rot3 x⟫) e1
    have h1 := mul_le_mul_of_nonneg_left (hx k) hbp'.le
    have h2 : ogSol.b k * ⟪ogSol.n k', rot3 x⟫ ≤ ogSol.b k * ogSol.b k' := by
      rw [← e2, mul_comm (ogSol.b k)]; exact h1
    exact le_of_mul_le_mul_left h2 hbp
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hmap x hx
  · intro x hx
    exact ⟨rot3 (rot3 x), hmap _ (hmap x hx), rot3_cube x⟩

/-! ### The body-centred double network -/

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


lemma bullH_gt : (228 : ℝ) < bullH := by
  unfold bullH; linarith [sqrt5_bounds.1]

lemma bullH_pos : 0 < bullH := by linarith [bullH_gt]

/-- The grid point `bullH · (i, j, k)`. -/
noncomputable def P3 (i j k : ℤ) : R3 := !₂[bullH * i, bullH * j, bullH * k]

lemma P3_0 (i j k : ℤ) : P3 i j k 0 = bullH * i := by simp [P3]
lemma P3_1 (i j k : ℤ) : P3 i j k 1 = bullH * j := by simp [P3]
lemma P3_2 (i j k : ℤ) : P3 i j k 2 = bullH * k := by simp [P3]

lemma P3_add (i j k i' j' k' : ℤ) : P3 i j k + P3 i' j' k' = P3 (i + i') (j + j') (k + k') := by
  ext t; fin_cases t <;> simp [P3] <;> ring

lemma P3_neg (i j k : ℤ) : -P3 i j k = P3 (-i) (-j) (-k) := by
  ext t; fin_cases t <;> simp [P3]

lemma P3_zero : P3 0 0 0 = 0 := by
  ext t; fin_cases t <;> simp [P3]

lemma P3_inj {i j k i' j' k' : ℤ} (h : P3 i j k = P3 i' j' k') : i = i' ∧ j = j' ∧ k = k' := by
  have h0 := congrArg (fun v : R3 => v 0) h
  have h1 := congrArg (fun v : R3 => v 1) h
  have h2 := congrArg (fun v : R3 => v 2) h
  simp only [P3_0, P3_1, P3_2] at h0 h1 h2
  have hp := bullH_pos.ne'
  exact ⟨by exact_mod_cast mul_left_cancel₀ hp h0, by exact_mod_cast mul_left_cancel₀ hp h1,
    by exact_mod_cast mul_left_cancel₀ hp h2⟩

/-- The sites as a group of translations. -/
def bccL : AddSubgroup R3 where
  carrier := bccSites
  zero_mem' := ⟨0, 0, 0, ⟨rfl, rfl⟩, P3_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨i, j, k, hp, rfl⟩ ⟨i', j', k', hp', rfl⟩
    exact ⟨i + i', j + j', k + k', by omega, P3_add i j k i' j' k'⟩
  neg_mem' := by
    rintro _ ⟨i, j, k, hp, rfl⟩
    exact ⟨-i, -j, -k, by omega, P3_neg i j k⟩

lemma mem_bccL {l : R3} : l ∈ bccL ↔ l ∈ bccSites := Iff.rfl

lemma grid_finite (r : ℝ) : {q : R3 | (∃ i j k : ℤ, q = P3 i j k) ∧ ‖q‖ ≤ r}.Finite := by
  have hfin := ((Set.finite_Icc (-⌈r / bullH⌉) ⌈r / bullH⌉).prod ((Set.finite_Icc (-⌈r / bullH⌉) ⌈r / bullH⌉).prod
    (Set.finite_Icc (-⌈r / bullH⌉) ⌈r / bullH⌉))).image (fun t : ℤ × ℤ × ℤ => P3 t.1 t.2.1 t.2.2)
  refine hfin.subset ?_
  rintro q ⟨⟨i, j, k, rfl⟩, hr⟩
  have hc : ∀ (n : ℤ) (t : Fin 3), P3 i j k t = bullH * n → -⌈r / bullH⌉ ≤ n ∧ n ≤ ⌈r / bullH⌉ := by
    intro n t ht
    have h1 : ‖P3 i j k t‖ ≤ r := (PiLp.norm_apply_le (P3 i j k) t).trans hr
    rw [ht, Real.norm_eq_abs, abs_mul, abs_of_pos bullH_pos] at h1
    have h2 : |(n : ℝ)| ≤ r / bullH := by
      rw [le_div_iff₀ bullH_pos]; linarith
    have h3 := abs_le.1 h2
    have h4 : (n : ℝ) ≤ ⌈r / bullH⌉ := h3.2.trans (Int.le_ceil _)
    have h5 : -(⌈r / bullH⌉ : ℝ) ≤ n := by linarith [Int.le_ceil (r / bullH)]
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h4⟩
  exact ⟨(i, j, k), ⟨hc i 0 (P3_0 i j k), hc j 1 (P3_1 i j k), hc k 2 (P3_2 i j k)⟩, rfl⟩

lemma sites_finite (r : ℝ) : {l : R3 | l ∈ bccL ∧ ‖l‖ ≤ r}.Finite := by
  refine (grid_finite r).subset ?_
  rintro l ⟨⟨i, j, k, -, rfl⟩, h⟩
  exact ⟨⟨i, j, k, rfl⟩, h⟩

lemma holes_finite (r : ℝ) : {l : R3 | l ∈ bccHoles ∧ ‖l‖ ≤ r}.Finite := by
  refine (grid_finite r).subset ?_
  rintro l ⟨⟨i, j, k, -, rfl⟩, h⟩
  exact ⟨⟨i, j, k, rfl⟩, h⟩

/-- **The OGs at the sites do not overlap.** -/
theorem og_bcc_packing : ∀ l ∈ bccL, l ≠ 0 → Disjoint (interior ogSet) (interior (l +ᵥ ogSet)) := by
  rintro l ⟨i, j, k, hp, rfl⟩ hne
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem] at hx'
  have hy : (-(!₂[bullH * i, bullH * j, bullH * k] : R3) +ᵥ x) = !₂[x 0 - bullH * i, x 1 - bullH * j, x 2 - bullH * k] := by
    ext t; fin_cases t <;> simp [vadd_eq_add] <;> ring
  rw [hy] at hx'
  have hg := bullH_gt
  have bx := og_coord (interior_subset hx)
  have bz := og_coord (interior_subset hx')
  have b0 := abs_le.1 (bx 0); have b1 := abs_le.1 (bx 1); have b2 := abs_le.1 (bx 2)
  have c0 := abs_le.1 (bz 0); have c1 := abs_le.1 (bz 1); have c2 := abs_le.1 (bz 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2
  have hint : ∀ (n : ℤ) (y : ℝ), -228 ≤ y → y ≤ 228 → -228 ≤ y - bullH * n → y - bullH * n ≤ 228 →
      -1 ≤ n ∧ n ≤ 1 := by
    intro n y h1 h2 h3 h4
    have a1 : (n : ℝ) < 2 := by nlinarith
    have a2 : (-2 : ℝ) < n := by nlinarith
    have a3 : n < 2 := by exact_mod_cast a1
    have a4 : -2 < n := by exact_mod_cast a2
    omega
  have hi := hint i (x 0) b0.1 b0.2 c0.1 c0.2
  have hj := hint j (x 1) b1.1 b1.2 c1.1 c1.2
  have hk := hint k (x 2) b2.1 b2.2 c2.1 c2.2
  have h000 : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hne P3_zero
  have hodd : (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧ (k = 1 ∨ k = -1) := by omega
  obtain ⟨hi1, hj1, hk1⟩ := hodd
  have ci : ∀ n : ℤ, (n = 1 ∨ n = -1) → ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by
    rintro n (rfl | rfl) <;> simp
  have cn : ∀ n : ℤ, (n = 1 ∨ n = -1) → (-(n : ℝ) = 1 ∨ -(n : ℝ) = -1) := by
    rintro n (rfl | rfl) <;> simp
  have dx := og_diag_lt hx (ci i hi1) (ci j hj1) (ci k hk1)
  have dz := og_diag_lt hx' (cn i hi1) (cn j hj1) (cn k hk1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at dz
  unfold bullH at dz
  rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> rcases hk1 with rfl | rfl <;>
    norm_num at dx dz <;> linarith

/-! ### The cell of the hole `(bullH, 0, 0)` -/

lemma dist_le_dist_coord (x p q : R3) : dist x p ≤ dist x q ↔
    (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 + (x 2 - p 2) ^ 2 ≤ (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 + (x 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sqrt_le_sqrt_iff (by positivity)]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma hole_mem (i j k : ℤ) (h : ¬ (i % 2 = j % 2 ∧ j % 2 = k % 2)) : P3 i j k ∈ bccHoles := ⟨i, j, k, h, rfl⟩

/-- The cell in coordinates. -/
def inCell0 (x : R3) : Prop :=
  |x 1| ≤ bullH / 2 ∧ |x 2| ≤ bullH / 2 ∧ |x 0 - bullH| + |x 1| ≤ bullH ∧ |x 0 - bullH| + |x 2| ≤ bullH

lemma voronoi_sub_cell0 {x : R3} (hx : x ∈ voronoi bccHoles (P3 1 0 0)) : inCell0 x := by
  have key : ∀ i j k : ℤ, ¬ (i % 2 = j % 2 ∧ j % 2 = k % 2) →
      (x 0 - bullH) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤
        (x 0 - bullH * i) ^ 2 + (x 1 - bullH * j) ^ 2 + (x 2 - bullH * k) ^ 2 := by
    intro i j k h
    have h1 := (dist_le_dist_coord x (P3 1 0 0) (P3 i j k)).1 (hx _ (hole_mem i j k h))
    simpa [P3_0, P3_1, P3_2] using h1
  have hp := bullH_pos
  have a1 := key 1 1 0 (by decide); have a2 := key 1 (-1) 0 (by decide)
  have a3 := key 1 0 1 (by decide); have a4 := key 1 0 (-1) (by decide)
  have b1 := key 0 1 0 (by decide); have b2 := key 0 (-1) 0 (by decide)
  have b3 := key 0 0 1 (by decide); have b4 := key 0 0 (-1) (by decide)
  have c1 := key 2 1 0 (by decide); have c2 := key 2 (-1) 0 (by decide)
  have c3 := key 2 0 1 (by decide); have c4 := key 2 0 (-1) (by decide)
  norm_num at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · rcases abs_cases (x 0 - bullH) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (x 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;> nlinarith
  · rcases abs_cases (x 0 - bullH) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (x 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;> nlinarith

lemma two_term {h u v A B : ℝ} (hh : 0 < h) (_hu : 0 ≤ u) (hv : 0 ≤ v) (hv2 : v ≤ h / 2) (huv : u + v ≤ h)
    (hA : A = 0 ∨ 1 ≤ A) (hB : 1 ≤ B) : 2 * u * A + 2 * v * B ≤ h * (A ^ 2 + B ^ 2) := by
  rcases hA with rfl | hA
  · nlinarith [mul_nonneg hh.le (mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : (0 : ℝ) ≤ B - 1)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ h / 2 - v) (by linarith : (0 : ℝ) ≤ B)]
  · rcases le_total A B with hAB | hAB
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h - v - u) (by linarith : (0 : ℝ) ≤ A),
        mul_nonneg (by linarith : (0 : ℝ) ≤ h / 2 - v) (sub_nonneg.2 hAB),
        mul_nonneg hh.le (mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ A - 1)),
        mul_nonneg hh.le (mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : (0 : ℝ) ≤ B - 1))]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h - v - u) (by linarith : (0 : ℝ) ≤ A),
        mul_nonneg hv (sub_nonneg.2 hAB), mul_nonneg hh.le (sq_nonneg (A - 1)),
        mul_nonneg hh.le (mul_nonneg (by linarith : (0 : ℝ) ≤ B - 1) (by linarith : (0 : ℝ) ≤ B + 1))]

lemma abs_int_cases (m : ℤ) : |(m : ℝ)| = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  · right; exact_mod_cast Int.one_le_abs hm

lemma int_term {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ h / 2) (m : ℤ) : 2 * x * m ≤ h * (m : ℝ) ^ 2 := by
  have h1 : x * m ≤ |x| * |(m : ℝ)| := (le_abs_self _).trans (abs_mul x m).le
  have h2 : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases abs_int_cases m with h0 | h0
    · rw [h0]; norm_num
    · nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (m : ℝ)), mul_nonneg hh.le (sub_nonneg.2 h2)]

lemma cell0_sub_voronoi {x : R3} (hx : inCell0 x) : x ∈ voronoi bccHoles (P3 1 0 0) := by
  rintro q ⟨i, j, k, hpar, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hp := bullH_pos
  rw [show (!₂[bullH * (i : ℝ), bullH * j, bullH * k] : R3) = P3 i j k from rfl, dist_le_dist_coord]
  simp only [P3_0, P3_1, P3_2]
  have hwd : (x 0 - bullH) * ((i - 1 : ℤ) : ℝ) ≤ |x 0 - bullH| * |((i - 1 : ℤ) : ℝ)| :=
    (le_abs_self _).trans (abs_mul _ _).le
  have hw0 := abs_nonneg (x 0 - bullH)
  have T1 := int_term hp h1 j
  have T2 := int_term hp h2 k
  have fin : 2 * (x 0 - bullH) * ((i - 1 : ℤ) : ℝ) + 2 * x 1 * j + 2 * x 2 * k ≤
      bullH * (((i - 1 : ℤ) : ℝ) ^ 2 + (j : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · subst hj; subst hk
        have hd2 : i - 1 = 0 ∨ 2 ≤ i - 1 ∨ i - 1 ≤ -2 := by
          have : i % 2 ≠ 0 := fun h0 => hpar ⟨by simpa using h0, rfl⟩
          omega
        have hA : |((i - 1 : ℤ) : ℝ)| = 0 ∨ 2 ≤ |((i - 1 : ℤ) : ℝ)| := by
          rcases hd2 with h | h | h
          · left; rw [h]; simp
          · right
            have h' : (2 : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by exact_mod_cast h
            exact h'.trans (le_abs_self _)
          · right
            have h' : ((i - 1 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h
            have := neg_abs_le ((i - 1 : ℤ) : ℝ)
            linarith
        have hwh : |x 0 - bullH| ≤ bullH := by linarith [abs_nonneg (x 1)]
        have hsq := sq_abs ((i - 1 : ℤ) : ℝ)
        simp only [Int.cast_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rcases hA with h0 | h0
        · have hz : ((i - 1 : ℤ) : ℝ) = 0 := abs_eq_zero.1 h0
          rw [hz]; simp
        · nlinarith [mul_le_mul_of_nonneg_right hwh (abs_nonneg ((i - 1 : ℤ) : ℝ)),
            mul_nonneg hp.le (mul_nonneg (abs_nonneg ((i - 1 : ℤ) : ℝ)) (sub_nonneg.2 h0))]
      · have hB : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have tt := two_term hp hw0 (abs_nonneg (x 2)) h2 h4 (abs_int_cases (i - 1)) hB
        rw [sq_abs, sq_abs] at tt
        have hxk : x 2 * k ≤ |x 2| * |(k : ℝ)| := (le_abs_self _).trans (abs_mul _ _).le
        nlinarith
    · have hB : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have tt := two_term hp hw0 (abs_nonneg (x 1)) h1 h3 (abs_int_cases (i - 1)) hB
      rw [sq_abs, sq_abs] at tt
      have hxj : x 1 * j ≤ |x 1| * |(j : ℝ)| := (le_abs_self _).trans (abs_mul _ _).le
      nlinarith
  have hfin := mul_nonneg hp.le (sub_nonneg.2 fin)
  push_cast at hfin ⊢
  nlinarith

/-- The offsets of the cell of `(bullH, 0, 0)` on the 18 normals of the cube and the rhombic dodecahedron. -/
noncomputable def cellB : Fin 18 → ℝ :=
  ![2 * bullH, 0, bullH / 2, bullH / 2, bullH / 2, bullH / 2, 2 * bullH, 2 * bullH, 0, 0,
    2 * bullH, 2 * bullH, 0, 0, bullH, bullH, bullH, bullH]

lemma inCell0_iff_sol (x : R3) : inCell0 x ↔ x ∈ sol crN cellB := by
  have e : ∀ i : Fin 18, ⟪crN i, x⟫ = crZ i 0 * x 0 + crZ i 1 * x 1 + crZ i 2 * x 2 := fun i => by
    unfold crN; rw [inner3]
  have hp := bullH_pos
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ i
    rw [e]
    have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
    have a3 := le_abs_self (x 0 - bullH); have a4 := neg_abs_le (x 0 - bullH)
    have a5 := le_abs_self (x 1); have a6 := neg_abs_le (x 1)
    have a7 := le_abs_self (x 2); have a8 := neg_abs_le (x 2)
    fin_cases i <;> simp [crZ, cellB] <;> linarith
  · intro hx
    have H : ∀ i : Fin 18, (crZ i 0 : ℝ) * x 0 + crZ i 1 * x 1 + crZ i 2 * x 2 ≤ cellB i := fun i => by
      rw [← e]; exact hx i
    have r2 := H 2; have r3 := H 3; have r4 := H 4; have r5 := H 5
    have r6 := H 6; have r7 := H 7; have r8 := H 8; have r9 := H 9
    have r10 := H 10; have r11 := H 11; have r12 := H 12; have r13 := H 13
    simp [crZ, cellB] at r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rcases abs_cases (x 0 - bullH) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (x 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> linarith
    · rcases abs_cases (x 0 - bullH) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (x 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> linarith

/-- **The cell of the hole `(bullH, 0, 0)`** among all holes is the solid `|x 1|, |x 2| ≤ bullH/2`,
`|x 0 - bullH| + |x 1| ≤ bullH`, `|x 0 - bullH| + |x 2| ≤ bullH`. -/
theorem cell0_eq : voronoi bccHoles (P3 1 0 0) = sol crN cellB := by
  ext x
  rw [← inCell0_iff_sol]
  exact ⟨voronoi_sub_cell0, cell0_sub_voronoi⟩

theorem cell0_isPoly : IsPoly (voronoi bccHoles (P3 1 0 0)) := by
  rw [cell0_eq]
  refine ⟨bounded_of_coords (2 * bullH) (fun x hx i => ?_), Fin 18, inferInstance, crN, _, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := (inCell0_iff_sol x).2 hx
  have hp := bullH_pos
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
  have a3 := le_abs_self (x 0 - bullH); have a4 := neg_abs_le (x 0 - bullH)
  have a5 := abs_nonneg (x 1)
  rw [abs_le]
  rcases fin3_cases i with rfl | rfl | rfl <;> constructor <;> linarith

theorem cell0_dehn : dehnSet (voronoi bccHoles (P3 1 0 0)) = 0 := by
  rw [cell0_eq]; exact dehnSet_sol_eq_zero_of_rational crN cellB crN_ne_zero crN_angle

/-! ### The rotation on the network -/

lemma rot3_P3 (i j k : ℤ) : rot3 (P3 i j k) = P3 k i j := by
  ext t; fin_cases t <;> simp [rot3_apply, P3]

lemma rot3_holes : rot3 '' bccHoles = bccHoles := by
  have hmap : ∀ x ∈ bccHoles, rot3 x ∈ bccHoles := by
    rintro _ ⟨i, j, k, hp, rfl⟩
    exact ⟨k, i, j, by omega, rot3_P3 i j k⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hmap x hx
  · intro x hx; exact ⟨rot3 (rot3 x), hmap _ (hmap x hx), rot3_cube x⟩

lemma rot3_sites {x : R3} (hx : x ∈ bccSites) : rot3 x ∈ bccSites := by
  obtain ⟨i, j, k, hp, rfl⟩ := hx
  exact ⟨k, i, j, by omega, rot3_P3 i j k⟩

/-- The open OGs of the network. -/
def bccOGs : Set R3 := ⋃ s ∈ bccSites, interior (s +ᵥ ogSet)

lemma rot3_interior_og {y : R3} (hy : y ∈ interior ogSet) : rot3 y ∈ interior ogSet := by
  have h := rot3.toHomeomorph.image_interior ogSet
  have h2 : rot3 y ∈ rot3 '' interior ogSet := mem_image_of_mem _ hy
  have h3 : (rot3.toHomeomorph : R3 → R3) = rot3 := rfl
  rw [h3] at h
  rw [h, rot3_og] at h2
  exact h2

lemma rot3_OGs : rot3 '' bccOGs = bccOGs := by
  have hmap : ∀ x ∈ bccOGs, rot3 x ∈ bccOGs := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    rw [interior_vadd] at hxs
    obtain ⟨y, hy, rfl⟩ := hxs
    refine mem_iUnion₂.2 ⟨rot3 s, rot3_sites hs, ?_⟩
    rw [interior_vadd]
    exact ⟨rot3 y, rot3_interior_og hy, by simp [vadd_eq_add]⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hmap x hx
  · intro x hx; exact ⟨rot3 (rot3 x), hmap _ (hmap x hx), rot3_cube x⟩

/-- The three holes whose translates by the sites are all the holes. -/
noncomputable def holeC : Fin 3 → R3 := ![P3 1 0 0, P3 0 1 0, P3 0 0 1]

lemma rot3_cell (p : R3) : rot3 '' voronoi bccHoles p = voronoi bccHoles (rot3 p) := by
  rw [← voronoi_image, rot3_holes]

lemma cell_isPoly (k : Fin 3) : IsPoly (voronoi bccHoles (holeC k)) := by
  have h1 : IsPoly (voronoi bccHoles (P3 0 1 0)) := by
    rw [← rot3_P3 1 0 0, ← rot3_cell]
    exact cell0_isPoly.image rot3.toAffineIsometryEquiv
  rcases fin3_cases k with rfl | rfl | rfl
  · exact cell0_isPoly
  · exact h1
  · show IsPoly (voronoi bccHoles (P3 0 0 1))
    rw [← rot3_P3 0 1 0, ← rot3_cell]
    exact h1.image rot3.toAffineIsometryEquiv

lemma cell_dehn (k : Fin 3) : dehnSet (voronoi bccHoles (holeC k)) = 0 := by
  have h1 : dehnSet (voronoi bccHoles (P3 0 1 0)) = 0 := by
    rw [← rot3_P3 1 0 0, ← rot3_cell]
    exact (dehnSet_image rot3.toAffineIsometryEquiv _).trans cell0_dehn
  rcases fin3_cases k with rfl | rfl | rfl
  · exact cell0_dehn
  · exact h1
  · show dehnSet (voronoi bccHoles (P3 0 0 1)) = 0
    rw [← rot3_P3 0 1 0, ← rot3_cell]
    exact (dehnSet_image rot3.toAffineIsometryEquiv _).trans h1

/-- The adaptor at each of the three holes. -/
def adaptorAt (k : Fin 3) : Set R3 := voronoi bccHoles (holeC k) \ bccOGs

lemma rot3_adaptor (p : R3) :
    rot3 '' (voronoi bccHoles p \ bccOGs) = voronoi bccHoles (rot3 p) \ bccOGs := by
  rw [image_sdiff rot3.injective, rot3_cell, rot3_OGs]

lemma adaptor_dehn (k : Fin 3) : dehnLocal (adaptorAt k) = dehnLocal (adaptorAt 0) := by
  have h1 : dehnLocal (voronoi bccHoles (P3 0 1 0) \ bccOGs) = dehnLocal (voronoi bccHoles (P3 1 0 0) \ bccOGs) := by
    rw [← rot3_P3 1 0 0, ← rot3_adaptor]
    exact dehnLocal_image rot3.toAffineIsometryEquiv _
  rcases fin3_cases k with rfl | rfl | rfl
  · rfl
  · exact h1
  · show dehnLocal (voronoi bccHoles (P3 0 0 1) \ bccOGs) = dehnLocal (voronoi bccHoles (P3 1 0 0) \ bccOGs)
    rw [← rot3_P3 0 1 0, ← rot3_adaptor]
    exact (dehnLocal_image rot3.toAffineIsometryEquiv _).trans h1

/-! ### The holes are the translates of three holes by the sites -/

lemma vadd_holes {l : R3} (hl : l ∈ bccL) : l +ᵥ bccHoles = bccHoles := by
  have hmap : ∀ m ∈ bccL, ∀ x ∈ bccHoles, m + x ∈ bccHoles := by
    rintro _ ⟨i, j, k, hp, rfl⟩ _ ⟨i', j', k', hp', rfl⟩
    exact ⟨i + i', j + j', k + k', by omega, P3_add i j k i' j' k'⟩
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hmap l hl y hy
  · intro hx
    exact ⟨-l + x, hmap _ (bccL.neg_mem hl) x hx, by simp [vadd_eq_add]⟩

lemma vadd_cell {l : R3} (hl : l ∈ bccL) (p : R3) : l +ᵥ voronoi bccHoles p = voronoi bccHoles (l + p) := by
  rw [← voronoi_vadd, vadd_holes hl]

lemma holeC_mem (k : Fin 3) : holeC k ∈ bccHoles := by
  rcases fin3_cases k with rfl | rfl | rfl
  · exact hole_mem 1 0 0 (by decide)
  · exact hole_mem 0 1 0 (by decide)
  · exact hole_mem 0 0 1 (by decide)

lemma site_add_hole {l : R3} (hl : l ∈ bccL) (k : Fin 3) : l + holeC k ∈ bccHoles := by
  have h := vadd_holes hl
  rw [← h]; exact Set.vadd_mem_vadd_set (holeC_mem k)

lemma holeC_ne {l : R3} (hl : l ∈ bccL) (k k' : Fin 3) (h : l ≠ 0 ∨ k ≠ k') : holeC k ≠ l + holeC k' := by
  obtain ⟨i, j, m, hp, rfl⟩ := hl
  intro heq
  have hl0 : (i = 0 ∧ j = 0 ∧ m = 0) → (!₂[bullH * (i : ℝ), bullH * j, bullH * m] : R3) = 0 := by
    rintro ⟨rfl, rfl, rfl⟩; exact P3_zero
  rw [show (!₂[bullH * (i : ℝ), bullH * j, bullH * m] : R3) = P3 i j m from rfl] at heq
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases k' with rfl | rfl | rfl <;>
    simp only [holeC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, P3_add] at heq <;>
    obtain ⟨e1, e2, e3⟩ := P3_inj heq <;>
    first
      | omega
      | (rcases h with h | h
         · exact h (hl0 ⟨by omega, by omega, by omega⟩)
         · exact h rfl)

lemma hole_decomp {q : R3} (hq : q ∈ bccHoles) : ∃ l ∈ bccL, ∃ k, q = l + holeC k := by
  obtain ⟨i, j, m, hp, rfl⟩ := hq
  rw [show (!₂[bullH * (i : ℝ), bullH * j, bullH * m] : R3) = P3 i j m from rfl]
  by_cases h1 : j % 2 = m % 2
  · exact ⟨P3 (i - 1) j m, ⟨i - 1, j, m, by omega, rfl⟩, 0, by
      show P3 i j m = P3 (i - 1) j m + P3 1 0 0
      rw [P3_add]; simp⟩
  · by_cases h2 : i % 2 = m % 2
    · exact ⟨P3 i (j - 1) m, ⟨i, j - 1, m, by omega, rfl⟩, 1, by
        show P3 i j m = P3 i (j - 1) m + P3 0 1 0
        rw [P3_add]; simp⟩
    · exact ⟨P3 i j (m - 1), ⟨i, j, m - 1, by omega, rfl⟩, 2, by
        show P3 i j m = P3 i j (m - 1) + P3 0 0 1
        rw [P3_add]; simp⟩

/-- **The three adaptors together carry minus the Dehn invariant of the OG.** -/
theorem adaptors_sum : ∑ k, dehnLocal (adaptorAt k) = -dehnSet ogSet := by
  have h := dehnLocal_diff_subgroup bccL sites_finite (C := fun k => voronoi bccHoles (holeC k)) (P := ogSet)
    cell_isPoly isPoly_og og_bcc_packing
    (fun l hl k k' hne => by
      rw [vadd_cell hl]
      exact voronoi_disjoint (holeC_mem k) (site_add_hole hl k') (holeC_ne hl k k' hne))
    (fun x _ => by
      obtain ⟨q, hq, hx⟩ := voronoi_cover_of_finite holes_finite ⟨_, holeC_mem 0⟩ x
      obtain ⟨l, hl, k, rfl⟩ := hole_decomp hq
      refine mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨k, ?_⟩⟩
      rw [vadd_cell hl]; exact hx)
  simp only [cell_dehn, Finset.sum_const_zero, zero_sub] at h
  exact h

lemma bullHorns_three : (3 : ℕ) • dehnLocal bullHorns = -dehnSet ogSet := by
  have hp : (!₂[bullH, 0, 0] : R3) = P3 1 0 0 := by
    ext t; fin_cases t <;> simp [P3]
  have h0 : bullHorns = adaptorAt 0 := by
    unfold bullHorns adaptorAt bccOGs
    rw [hp]; rfl
  rw [← adaptors_sum, Fin.sum_univ_three, adaptor_dehn 1, adaptor_dehn 2, h0]
  abel

/-- **Theorem 2, DICTO's Bull-horns OG adaptor.** Its Dehn invariant, read from the set, is minus a third of the
Dehn invariant of the OG, and it is not zero. -/
theorem bullHorns_dehn :
    dehnLocal bullHorns = -((1 / 3 : ℚ) • dehnSet ogSet) ∧ dehnLocal bullHorns ≠ 0 := by
  have h3 := bullHorns_three
  have hne : dehnLocal bullHorns ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at h3
    exact og_dehn_ne_zero (neg_eq_zero.1 h3.symm)
  refine ⟨?_, hne⟩
  have h4 : dehnSet ogSet = -((3 : ℚ) • dehnLocal bullHorns) := by
    rw [← neg_eq_iff_eq_neg, ← h3]
    exact (Nat.cast_smul_eq_nsmul ℚ 3 _).symm
  rw [h4, smul_neg, neg_neg, smul_smul]
  norm_num

end PacketsGen
