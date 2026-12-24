module

public import Packets.Vol.VolCorner

@[expose] public section

/-!
# The volume of a tetrahedron from a determinant

* `volume_stdT`: the standard tetrahedron `{m ≥ 0, m₀ + m₁ + m₂ ≤ 1}` has volume `1/6` (half of the canon's corner simplex
  `{u ≥ 0, u₀ + u₁ + u₂ < 2}` of volume `4/3`, study 9 `vol_corner`, scaled by `1/2`; the plane `m₀ + m₁ + m₂ = 1` has
  volume zero).
* `volume_tetP`: the tetrahedron with corners `0, p, q, r` has volume `|det(p, q, r)| / 6` (`trip` is the determinant),
  in `Fin 3 → ℝ` (the image of the standard tetrahedron under the linear map with columns `p, q, r`; Mathlib
  `addHaar_image_linearMap`).

Credits: Mathlib `Measure.addHaar_image_linearMap`, `Measure.addHaar_smul`, `Measure.addHaar_submodule`,
`LinearMap.det_toLin'`, `Matrix.det_fin_three`; canon study 9 `vol_corner`, `vol_eq_of_sub_null`
(`DictoNesting.VolCorner`).

Copied from the Lean development of DICTO's paper *The DICTO Hecatogdoecontahedron* (paper #34a), the proofs
unchanged. With Claude (Anthropic).
-/

namespace DictoNesting

open MeasureTheory Set DictoNesting.VolCorner
open scoped Pointwise

/-- The standard tetrahedron of `Fin 3 → ℝ`. -/
def stdT : Set (Fin 3 → ℝ) := {m | 0 ≤ m 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 ∧ m 0 + m 1 + m 2 ≤ 1}

/-- The coordinate sum, as a linear form. -/
def sumF : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u 0 + u 1 + u 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma sumF_ker_ne_top : LinearMap.ker sumF ≠ ⊤ := by
  intro h
  have : (Pi.single 0 1 : Fin 3 → ℝ) ∈ LinearMap.ker sumF := h ▸ Submodule.mem_top
  simp [sumF] at this

lemma sumPlane_null (c : ℝ) : volume {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = c} = 0 := by
  have e : {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = c} =
      (fun h => (-(c • Pi.single 0 1 : Fin 3 → ℝ)) + h) ⁻¹' (LinearMap.ker sumF : Set (Fin 3 → ℝ)) := by
    ext u; simp [sumF]; constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ sumF_ker_ne_top

lemma volume_stdT : volume stdT = ENNReal.ofReal (1 / 6) := by
  set C := {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 < 2}
  have hC : volume ((1 / 2 : ℝ) • C) = ENNReal.ofReal (1 / 6) := by
    rw [Measure.addHaar_smul, vol_corner, Module.finrank_fin_fun, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have hmem : ∀ m, m ∈ (1 / 2 : ℝ) • C ↔ 0 ≤ m 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 ∧ m 0 + m 1 + m 2 < 1 := by
    intro m
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    simp only [C, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at a b c d ⊢ <;> linarith
    · rintro ⟨a, b, c, d⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  rw [← hC]
  symm
  refine vol_eq_of_sub_null (z := {u : Fin 3 → ℝ | u 0 + u 1 + u 2 = 1}) (fun m hm => ?_) (fun m hm => ?_)
    (sumPlane_null 1)
  · obtain ⟨a, b, c, d⟩ := (hmem m).1 hm; exact ⟨a, b, c, d.le⟩
  · obtain ⟨a, b, c, d⟩ := hm
    rcases d.lt_or_eq with h | h
    · exact Or.inl ((hmem m).2 ⟨a, b, c, h⟩)
    · exact Or.inr h

lemma stdT_compact : IsCompact stdT := by
  have hc : IsClosed stdT := by
    simp only [stdT, Set.ofPred_and]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter ((isClosed_le continuous_const
      (continuous_apply 1)).inter ((isClosed_le continuous_const (continuous_apply 2)).inter
      (isClosed_le (by fun_prop) continuous_const)))
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  rintro m ⟨h0, h1, h2, hs⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

/-- The determinant of the columns `p, q, r`. -/
def trip (p q r : Fin 3 → ℝ) : ℝ :=
  p 0 * (q 1 * r 2 - q 2 * r 1) - p 1 * (q 0 * r 2 - q 2 * r 0) + p 2 * (q 0 * r 1 - q 1 * r 0)

/-- The matrix with columns `p, q, r`. -/
def linM (p q r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![p, q, r] j i

lemma det_linM (p q r : Fin 3 → ℝ) : (linM p q r).det = trip p q r := by
  simp [Matrix.det_fin_three, linM, trip]; ring

/-- The tetrahedron with corners `0, p, q, r`. -/
def tetP (p q r : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ x = a • p + b • q + c • r}

lemma tetP_eq (p q r : Fin 3 → ℝ) : tetP p q r = Matrix.toLin' (linM p q r) '' stdT := by
  ext x; constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨![a, b, c], ⟨by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hs⟩, ?_⟩
    funext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, linM]; ring
  · rintro ⟨m, ⟨h0, h1, h2, hs⟩, rfl⟩
    refine ⟨m 0, m 1, m 2, h0, h1, h2, hs, ?_⟩
    funext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, linM]; ring

/-- **The tetrahedron `0, p, q, r` has volume `|det(p, q, r)| / 6`.** -/
theorem volume_tetP (p q r : Fin 3 → ℝ) : volume (tetP p q r) = ENNReal.ofReal (|trip p q r| / 6) := by
  rw [tetP_eq, Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_linM, volume_stdT,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

lemma tetP_compact (p q r : Fin 3 → ℝ) : IsCompact (tetP p q r) := by
  rw [tetP_eq]; exact stdT_compact.image (LinearMap.continuous_of_finiteDimensional _)

/-! Control: the corner tetrahedron `0, e₀, e₁, e₂` has volume `1/6`. -/
example : trip ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = 1 := by simp [trip]

end DictoNesting
