/-
Lean companion of DICTO's paper "Reading the Voids": **the exact volumes** of the OG and of DICTO's Bull-horns OG
adaptor, as Lebesgue measures of the sets of this entry.

* `og_volume`: `ogSet` has volume `32230080√5 − 25992000`; at the paper's scale (`ogSet` over 342) the OG has volume
  `(1240√5 − 1000)/1539` ≈ 1.151868.
* `bcc_cell_volume`: the Voronoi cell of the hole `(bullH, 0, 0)` among all holes has volume `(4/3) bullH³`, a third
  of the volume `4 bullH³` of the network per OG.
* `bullHorns_volume`: the adaptor has volume `(4 bullH³ − vol OG)/3`; at the paper's scale
  `(18728 − 6296√5)/41553` ≈ 0.111898.

Proof. The volumes of the OG and of the cell come from face-fan certificates checked by the kernel
(`Packets/VolCert.lean`, `Packets/GenVol.lean`). For the adaptor: the cells of the holes are the translates by the
sites of three cells; they cover space and two of them meet in a set of volume zero (convex sets with disjoint
interiors meet in their boundaries, Mathlib's `Convex.addHaar_frontier`). So the volume of the open OG is the sum over
all cells of the volume of its part in the cell (`tiling_sum`); moving each part back by its site, this is the sum
over the three cells of the volume of the open OGs of the network in the cell (`sum_inter_OGs`; the OGs do not
overlap, `og_bcc_packing`). The rotation `(x, y, z) ↦ (z, x, y)` keeps the network and volumes and carries each of
the three cells to the next (`vol_cellOG`), so the open OGs fill a volume `vol OG / 3` of each cell.
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.BullHorns
public import Packets.GenVol

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

set_option maxRecDepth 20000

/-! ### The volume of the OG -/

lemma volume_smul_R3 {c : ℝ} (hc : 0 ≤ c) (S : Set R3) :
    volume (c • S) = ENNReal.ofReal (c ^ 3) * volume S := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hc 3)]

lemma og_volume_frame : volume ogSet = ENNReal.ofReal (32230080 * √5 - 25992000) := by
  have h := volume_sol_of_zfan og_zfan _ og_total
  have e : ogSet = sol (fun j => evv 5 (ogSol.N j)) (fun j => ev 5 (ogSol.B j)) := ogSet_eq
  rw [e, h]
  congr 1
  simp only [ev]; push_cast; ring

lemma og_vol_nonneg : (0 : ℝ) ≤ 32230080 * √5 - 25992000 := by
  linarith [sqrt5_bounds.1]

/-- **The volume of the OG.** The set `ogSet` has volume `32230080√5 − 25992000`; at the paper's scale (`ogSet` over
342) the OG has volume `(1240√5 − 1000)/1539` ≈ 1.151868. -/
theorem og_volume : volume ogSet = ENNReal.ofReal (32230080 * √5 - 25992000) ∧
    volume ((342 : ℝ)⁻¹ • ogSet) = ENNReal.ofReal ((1240 * √5 - 1000) / 1539) := by
  refine ⟨og_volume_frame, ?_⟩
  rw [volume_smul_R3 (by norm_num), og_volume_frame, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The volume of the cell -/

lemma vol_vadd (l : R3) (S : Set R3) : volume (l +ᵥ S) = volume S := measure_vadd volume l S

/-- The centred cell in coordinates. -/
def inCellC (y : R3) : Prop :=
  |y 1| ≤ bullH / 2 ∧ |y 2| ≤ bullH / 2 ∧ |y 0| + |y 1| ≤ bullH ∧ |y 0| + |y 2| ≤ bullH

lemma cellC_iff (y : R3) : y ∈ sol (fun j => evv 5 (cellNc j)) (fun j => ev 5 (cellBc j)) ↔ inCellC y := by
  have e : ∀ j : Fin 12, ⟪evv 5 (cellNc j), y⟫ =
      ev 5 (cellNc j 0) * y 0 + ev 5 (cellNc j 1) * y 1 + ev 5 (cellNc j 2) * y 2 := fun j => by
    rw [evv, inner3]
  unfold inCellC bullH
  constructor
  · intro hy
    have H : ∀ j : Fin 12, ev 5 (cellNc j 0) * y 0 + ev 5 (cellNc j 1) * y 1 + ev 5 (cellNc j 2) * y 2 ≤
        ev 5 (cellBc j) := fun j => by rw [← e]; exact hy j
    have r0 := H 0; have r1 := H 1; have r2 := H 2; have r3 := H 3
    have r4 := H 4; have r5 := H 5; have r6 := H 6; have r7 := H 7
    have r8 := H 8; have r9 := H 9; have r10 := H 10; have r11 := H 11
    simp [cellNc, cellBc, ev] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rcases abs_cases (y 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (y 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> linarith
    · rcases abs_cases (y 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (y 2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩ j
    show ⟪evv 5 (cellNc j), y⟫ ≤ ev 5 (cellBc j)
    rw [e]
    have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
    have a3 := le_abs_self (y 0); have a4 := neg_abs_le (y 0)
    have a5 := le_abs_self (y 1); have a6 := neg_abs_le (y 1)
    have a7 := le_abs_self (y 2); have a8 := neg_abs_le (y 2)
    fin_cases j <;> simp [cellNc, cellBc, ev] <;> linarith

/-- The cell of the hole `(bullH, 0, 0)` is the centred cell moved to the hole. -/
lemma cell0_eq_vadd : voronoi bccHoles (P3 1 0 0) =
    P3 1 0 0 +ᵥ sol (fun j => evv 5 (cellNc j)) (fun j => ev 5 (cellBc j)) := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, cellC_iff]
  have e0 : (-P3 1 0 0 +ᵥ x) 0 = x 0 - bullH := by simp [P3, vadd_eq_add]; ring
  have e1 : (-P3 1 0 0 +ᵥ x) 1 = x 1 := by simp [P3, vadd_eq_add]
  have e2 : (-P3 1 0 0 +ᵥ x) 2 = x 2 := by simp [P3, vadd_eq_add]
  unfold inCellC
  rw [e0, e1, e2]
  exact ⟨voronoi_sub_cell0, cell0_sub_voronoi⟩

lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma cell0_volume : volume (voronoi bccHoles (P3 1 0 0)) = ENNReal.ofReal (4 / 3 * bullH ^ 3) := by
  rw [cell0_eq_vadd, vol_vadd, volume_sol_of_zfan cell_zfan _ cell_total]
  congr 1
  unfold bullH
  simp only [ev]; push_cast
  linear_combination (-(4 / 3 * 76 ^ 3 * (3 + √5))) * sqrt5_sq

lemma P3_100 : (!₂[bullH, 0, 0] : R3) = P3 1 0 0 := by
  ext t; fin_cases t <;> simp [P3]

/-- **The volume of the cell.** The Voronoi cell of the hole `(bullH, 0, 0)` among all holes of the body-centred
double network has volume `(4/3) bullH³`: three cells per OG, in a network of volume `4 bullH³` per OG. -/
theorem bcc_cell_volume : volume (voronoi bccHoles !₂[bullH, 0, 0]) = ENNReal.ofReal (4 / 3 * bullH ^ 3) := by
  rw [P3_100]; exact cell0_volume

/-! ### The cells of the holes tile space -/

lemma voronoi_isClosed (S : Set R3) (p : R3) : IsClosed (voronoi S p) := by
  have e : voronoi S p = ⋂ q ∈ S, {x : R3 | dist x p ≤ dist x q} := by
    ext x; simp [voronoi]
  rw [e]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)

lemma null_inter_of_disjoint_interior {A B : Set R3} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (h : Disjoint (interior A) (interior B)) : volume (A ∩ B) = 0 := by
  have hsub : A ∩ B ⊆ frontier A ∪ frontier B := by
    rintro x ⟨ha, hb⟩
    by_cases hx : x ∈ interior A
    · exact Or.inr ⟨subset_closure hb, fun hb' => Set.disjoint_left.1 h hx hb'⟩
    · exact Or.inl ⟨subset_closure ha, hx⟩
  exact measure_mono_null hsub (measure_union_null (hA.addHaar_frontier volume) (hB.addHaar_frontier volume))

lemma bccSites_countable : bccSites.Countable := by
  refine (Set.countable_range (fun t : ℤ × ℤ × ℤ => P3 t.1 t.2.1 t.2.2)).mono ?_
  rintro _ ⟨i, j, k, -, rfl⟩
  exact ⟨(i, j, k), rfl⟩

instance : Countable bccL := bccSites_countable.to_subtype

/-- The cells of the holes: the cell of the hole `holeC k`, moved by the site `l`. -/
def tile (i : bccL × Fin 3) : Set R3 := (i.1 : R3) +ᵥ voronoi bccHoles (holeC i.2)

lemma tile_eq (i : bccL × Fin 3) : tile i = voronoi bccHoles ((i.1 : R3) + holeC i.2) :=
  vadd_cell i.1.2 _

lemma tile_cover (x : R3) : ∃ i, x ∈ tile i := by
  obtain ⟨q, hq, hx⟩ := voronoi_cover_of_finite holes_finite ⟨_, holeC_mem 0⟩ x
  obtain ⟨l, hl, k, rfl⟩ := hole_decomp hq
  exact ⟨(⟨l, hl⟩, k), by rw [tile_eq]; exact hx⟩

lemma tile_ne {i i' : bccL × Fin 3} (h : i ≠ i') : (i.1 : R3) + holeC i.2 ≠ (i'.1 : R3) + holeC i'.2 := by
  intro heq
  have h1 : holeC i.2 = ((i'.1 : R3) - i.1) + holeC i'.2 := by
    rw [sub_add_eq_add_sub, ← heq, add_sub_cancel_left]
  refine holeC_ne (bccL.sub_mem i'.1.2 i.1.2) i.2 i'.2 ?_ h1
  by_contra hcon
  obtain ⟨h0, hk⟩ := not_or.1 hcon
  exact h (Prod.ext (Subtype.ext (sub_eq_zero.1 (not_not.1 h0)).symm) (not_not.1 hk))

lemma tile_isClosed (i : bccL × Fin 3) : IsClosed (tile i) := by
  rw [tile_eq]; exact voronoi_isClosed _ _

lemma tile_null {i i' : bccL × Fin 3} (h : i ≠ i') : volume (tile i ∩ tile i') = 0 := by
  refine null_inter_of_disjoint_interior ((cell_isPoly i.2).convex.vadd _) ((cell_isPoly i'.2).convex.vadd _) ?_
  rw [tile_eq, tile_eq]
  exact voronoi_disjoint (site_add_hole i.1.2 i.2) (site_add_hole i'.1.2 i'.2) (tile_ne h)

/-- **A measurable set is the sum of its parts in the cells.** -/
lemma tiling_sum {S : Set R3} (hS : MeasurableSet S) :
    volume S = ∑' i : bccL × Fin 3, volume (S ∩ tile i) := by
  have hU : S = ⋃ i : bccL × Fin 3, S ∩ tile i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := tile_cover x
      exact mem_iUnion.2 ⟨i, hx, hi⟩
    · intro hx
      obtain ⟨i, hx', -⟩ := mem_iUnion.1 hx
      exact hx'
  calc volume S = volume (⋃ i : bccL × Fin 3, S ∩ tile i) := congrArg _ hU
    _ = ∑' i : bccL × Fin 3, volume (S ∩ tile i) :=
      measure_iUnion₀
        (fun i i' h => measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right) (tile_null h))
        (fun i => (hS.inter (tile_isClosed i).measurableSet).nullMeasurableSet)

/-! ### The open OGs in a cell -/

lemma bccOGs_isOpen : IsOpen bccOGs := isOpen_biUnion fun _ _ => isOpen_interior

lemma inter_OGs (C : Set R3) : C ∩ bccOGs = ⋃ l : bccL, C ∩ ((l : R3) +ᵥ interior ogSet) := by
  ext x
  constructor
  · rintro ⟨hc, hx⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    rw [interior_vadd] at hxs
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hc, hxs⟩
  · intro hx
    obtain ⟨l, hc, hxl⟩ := mem_iUnion.1 hx
    refine ⟨hc, mem_iUnion₂.2 ⟨l, l.2, ?_⟩⟩
    rw [interior_vadd]; exact hxl

lemma og_translates_disjoint {l l' : bccL} (h : l ≠ l') :
    Disjoint ((l : R3) +ᵥ interior ogSet) ((l' : R3) +ᵥ interior ogSet) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx hx'
  have hne : (l' : R3) - l ≠ 0 := fun h0 => h (Subtype.ext (sub_eq_zero.1 h0).symm)
  have hd := og_bcc_packing _ (bccL.sub_mem l'.2 l.2) hne
  rw [interior_vadd] at hd
  refine Set.disjoint_left.1 hd hx ?_
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  have e : -((l' : R3) - l) +ᵥ (-(l : R3) +ᵥ x) = -(l' : R3) +ᵥ x := by
    simp only [vadd_eq_add]; abel
  rw [e]; exact hx'

/-- The open OGs in the cell of `holeC k`: the sum over the sites `l` of the part of the open OG at the origin in
the cell moved by `l`. -/
lemma vol_inter_OGs (k : Fin 3) : volume (voronoi bccHoles (holeC k) ∩ bccOGs) =
    ∑' l : bccL, volume (interior ogSet ∩ tile (l, k)) := by
  have hpart : ∀ l : bccL, volume (voronoi bccHoles (holeC k) ∩ ((l : R3) +ᵥ interior ogSet)) =
      volume (interior ogSet ∩ tile (-l, k)) := by
    intro l
    have e : (l : R3) +ᵥ (interior ogSet ∩ tile (-l, k)) =
        voronoi bccHoles (holeC k) ∩ ((l : R3) +ᵥ interior ogSet) := by
      rw [Set.vadd_set_inter, inter_comm]
      congr 1
      show (l : R3) +ᵥ (((-l : bccL) : R3) +ᵥ voronoi bccHoles (holeC k)) = _
      rw [AddSubgroup.coe_neg, vadd_vadd, add_neg_cancel, zero_vadd]
    rw [← e, vol_vadd]
  rw [inter_OGs, measure_iUnion
    (fun l l' h => (og_translates_disjoint h).mono inter_subset_right inter_subset_right)
    (fun l => (voronoi_isClosed _ _).measurableSet.inter (isOpen_interior.vadd _).measurableSet)]
  calc ∑' l : bccL, volume (voronoi bccHoles (holeC k) ∩ ((l : R3) +ᵥ interior ogSet))
      = ∑' l : bccL, volume (interior ogSet ∩ tile ((Equiv.neg bccL) l, k)) := tsum_congr hpart
    _ = ∑' l : bccL, volume (interior ogSet ∩ tile (l, k)) :=
      (Equiv.neg bccL).tsum_eq fun l => volume (interior ogSet ∩ tile (l, k))

lemma vol_interior_og : volume (interior ogSet) = volume ogSet := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have hsub : ogSet ⊆ interior ogSet ∪ frontier ogSet := fun x hx => by
    by_cases h : x ∈ interior ogSet
    · exact Or.inl h
    · exact Or.inr ⟨subset_closure hx, h⟩
  calc volume ogSet ≤ volume (interior ogSet ∪ frontier ogSet) := measure_mono hsub
    _ ≤ volume (interior ogSet) + volume (frontier ogSet) := measure_union_le _ _
    _ = volume (interior ogSet) := by rw [isPoly_og.convex.addHaar_frontier volume, add_zero]

/-- **The open OGs in the three cells together have the volume of one OG.** -/
theorem sum_inter_OGs : ∑ k : Fin 3, volume (voronoi bccHoles (holeC k) ∩ bccOGs) = volume ogSet := by
  simp_rw [vol_inter_OGs]
  rw [← vol_interior_og, tiling_sum isOpen_interior.measurableSet, ENNReal.tsum_prod', ENNReal.tsum_comm,
    tsum_fintype]

/-! ### The rotation carries each cell to the next -/

lemma vol_rot3 {S : Set R3} (hS : MeasurableSet S) : volume (rot3 '' S) = volume S := by
  have e : rot3 '' S = (fun x => rot3.symm x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨rot3.symm x, hx, by simp⟩
  rw [e]
  exact (LinearIsometryEquiv.measurePreserving rot3.symm).measure_preimage hS.nullMeasurableSet

lemma rot3_inter (p : R3) : rot3 '' (voronoi bccHoles p ∩ bccOGs) = voronoi bccHoles (rot3 p) ∩ bccOGs := by
  rw [image_inter rot3.injective, rot3_cell, rot3_OGs]

lemma vol_cellOG (k : Fin 3) : volume (voronoi bccHoles (holeC k) ∩ bccOGs) =
    volume (voronoi bccHoles (P3 1 0 0) ∩ bccOGs) := by
  have hr : ∀ p, volume (voronoi bccHoles (rot3 p) ∩ bccOGs) = volume (voronoi bccHoles p ∩ bccOGs) := fun p => by
    rw [← rot3_inter, vol_rot3 ((voronoi_isClosed _ p).measurableSet.inter bccOGs_isOpen.measurableSet)]
  rcases fin3_cases k with rfl | rfl | rfl
  · rfl
  · show volume (voronoi bccHoles (P3 0 1 0) ∩ bccOGs) = volume (voronoi bccHoles (P3 1 0 0) ∩ bccOGs)
    rw [← rot3_P3 1 0 0]; exact hr _
  · show volume (voronoi bccHoles (P3 0 0 1) ∩ bccOGs) = volume (voronoi bccHoles (P3 1 0 0) ∩ bccOGs)
    rw [← rot3_P3 0 1 0, hr, ← rot3_P3 1 0 0]; exact hr _

/-- The open OGs fill a third of the volume of an OG in each cell. -/
lemma vol_cell0_OGs : volume (voronoi bccHoles (P3 1 0 0) ∩ bccOGs) =
    ENNReal.ofReal ((32230080 * √5 - 25992000) / 3) := by
  have h3 : 3 * volume (voronoi bccHoles (P3 1 0 0) ∩ bccOGs) =
      ENNReal.ofReal (3 * ((32230080 * √5 - 25992000) / 3)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← og_volume_frame, ← sum_inter_OGs, Fin.sum_univ_three,
      vol_cellOG 0, vol_cellOG 1, vol_cellOG 2]
    ring
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h3
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h3

lemma bullHorns_eq : bullHorns = voronoi bccHoles (P3 1 0 0) \ bccOGs := by
  unfold bullHorns bccOGs
  rw [P3_100]

lemma bullHorns_volume_frame :
    volume bullHorns = ENNReal.ofReal ((4 * bullH ^ 3 - (32230080 * √5 - 25992000)) / 3) := by
  have hs := measure_inter_add_sdiff (μ := volume) (voronoi bccHoles (P3 1 0 0)) bccOGs_isOpen.measurableSet
  rw [cell0_volume, vol_cell0_OGs, add_comm] at hs
  rw [bullHorns_eq, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hs,
    ← ENNReal.ofReal_sub _ (div_nonneg og_vol_nonneg (by norm_num))]
  congr 1
  ring

/-- **The volume of DICTO's Bull-horns OG adaptor.** A third of the volume `4 bullH³` of the network per OG less
the volume of the OG; at the paper's scale (the set over 342) `(18728 − 6296√5)/41553` ≈ 0.111898. -/
theorem bullHorns_volume :
    volume bullHorns = ENNReal.ofReal ((4 * bullH ^ 3 - (32230080 * √5 - 25992000)) / 3) ∧
    volume ((342 : ℝ)⁻¹ • bullHorns) = ENNReal.ofReal ((18728 - 6296 * √5) / 41553) := by
  refine ⟨bullHorns_volume_frame, ?_⟩
  rw [volume_smul_R3 (by norm_num), bullHorns_volume_frame, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold bullH
  linear_combination ((342 : ℝ)⁻¹ ^ 3 * 4 * 76 ^ 3 * (3 + √5) / 3) * sqrt5_sq

end PacketsGen
