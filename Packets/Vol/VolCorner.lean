module

public import Mathlib

@[expose] public section

/-!
# The corner simplex has volume 4/3

`vol_corner`: the simplex `{u ≥ 0, u₀ + u₁ + u₂ < 2}` of `Fin 3 → ℝ` has volume `4/3`. Copied unchanged from DICTO's
shape-language canon, Lean study 9 (volumes; `DehnCanon.Dehn9Vol`, 19 Nov 2026), with only the lemmas this proof uses,
so the volume certificates need nothing else of the canon. Method: Mathlib gives the volume of the ball of the sum norm
(`MeasureTheory.volume_sum_rpow_lt`, from the Gamma function), `(4/3) r³`; reflecting one coordinate keeps volume
(`measurePreserving_pi`, `Measure.measurePreserving_neg`) and a coordinate plane has volume zero
(`Measure.pi_hyperplane`), so three halvings give the corner simplex.

As in the Lean development of DICTO's paper *The DICTO Hecatogdoecontahedron* (paper #34a). With Claude (Anthropic).
-/

open Set MeasureTheory Measure

namespace DictoNesting.VolCorner

lemma vol_eq_of_sub_null {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t z : Set X}
    (h1 : s ⊆ t) (h2 : t ⊆ s ∪ z) (hz : μ z = 0) : μ s = μ t :=
  le_antisymm (measure_mono h1)
    ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hz, add_zero])))

/-- The sum norm |y₀| + |y₁| + |y₂|. -/
def l1 (y : Fin 3 → ℝ) : ℝ := |y 0| + |y 1| + |y 2|

lemma continuous_l1 : Continuous l1 := by unfold l1; fun_prop

lemma plane_null (i : Fin 3) (c : ℝ) : volume {y : Fin 3 → ℝ | y i = c} = 0 := by
  rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

lemma l1_rpow (y : Fin 3 → ℝ) : (∑ i, |y i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = l1 y := by
  simp [Real.rpow_one, Fin.sum_univ_three, l1]

lemma gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- The closed ball of the sum norm: (4/3) r³ (Mathlib's ℓᵖ ball with p = 1). -/
lemma vol_l1_le {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 3 → ℝ | l1 y ≤ r} = ENNReal.ofReal (4 / 3 * r ^ 3) := by
  have h := MeasureTheory.volume_sum_rpow_le (Fin 3) (p := 1) le_rfl r
  simp only [l1_rpow, Fintype.card_fin] at h
  rw [h, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [Real.Gamma_two, gamma_four]
  ring

/-- The open ball of the sum norm: (4/3) r³. -/
lemma vol_l1_lt {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 3 → ℝ | l1 y < r} = ENNReal.ofReal (4 / 3 * r ^ 3) := by
  have h := MeasureTheory.volume_sum_rpow_lt (Fin 3) (p := 1) le_rfl r
  simp only [l1_rpow, Fintype.card_fin] at h
  rw [h, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [Real.Gamma_two, gamma_four]
  ring

/-- Reflection in the coordinate plane `y i = 0`. -/
def refl (i : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => if j = i then -y j else y j

lemma mp_refl (i : Fin 3) : MeasurePreserving (refl i) := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => volume)
    (f := fun j => if j = i then (Neg.neg : ℝ → ℝ) else id)
    (fun j => by
      split_ifs
      · exact Measure.measurePreserving_neg _
      · exact MeasurePreserving.id _)
  have he : refl i = fun a j => (if j = i then (Neg.neg : ℝ → ℝ) else id) (a j) := by
    funext y j; unfold refl; split_ifs <;> rfl
  rw [he, volume_pi]; exact h

/-- **Half by symmetry.** A measurable set symmetric in the coordinate `i` has half its volume where
`y i > 0`. -/
lemma vol_half (i : Fin 3) {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S)
    (hinv : ∀ y, refl i y ∈ S ↔ y ∈ S) :
    2 * volume (S ∩ {y | 0 < y i}) = volume S := by
  have hm : MeasurableSet {y : Fin 3 → ℝ | 0 < y i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have h1 := measure_inter_add_sdiff (μ := volume) S hm
  have hneg : refl i ⁻¹' (S ∩ {y | 0 < y i}) = S ∩ {y | y i < 0} := by
    ext y; simp [refl, hinv]
  have h2 : volume (S ∩ {y | y i < 0}) = volume (S ∩ {y | 0 < y i}) := by
    rw [← hneg]; exact (mp_refl i).measure_preimage (hS.inter hm).nullMeasurableSet
  have h3 : volume (S ∩ {y | y i < 0}) = volume (S \ {y | 0 < y i}) := by
    apply vol_eq_of_sub_null (z := {y | y i = 0})
    · intro y hy
      simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq] at hy ⊢
      exact ⟨hy.1, fun h => lt_asymm hy.2 h⟩
    · intro y hy
      simp only [mem_sdiff, mem_ofPred_eq, not_lt] at hy
      rcases lt_or_eq_of_le hy.2 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr h
    · exact plane_null i 0
  rw [← h1, ← h3, h2, two_mul]

lemma l1_refl (i : Fin 3) (y : Fin 3 → ℝ) : l1 (refl i y) = l1 y := by
  fin_cases i <;> simp [l1, refl]

lemma refl_apply_ne {i j : Fin 3} (h : j ≠ i) (y : Fin 3 → ℝ) : refl i y j = y j := by
  simp [refl, h]

lemma refl_apply_self (i : Fin 3) (y : Fin 3 → ℝ) : refl i y i = -y i := by
  simp [refl]

lemma ennreal_half {x : ENNReal} {c : ℝ} (_hc : 0 ≤ c) (h : 2 * x = ENNReal.ofReal (2 * c)) :
    x = ENNReal.ofReal c := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h

/-- Half a closed ball: {y i > 0, l1 y ≤ r} has volume (2/3) r³. -/
lemma vol_halfBall (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    volume ({y : Fin 3 → ℝ | l1 y ≤ r} ∩ {y | 0 < y i}) = ENNReal.ofReal (2 / 3 * r ^ 3) := by
  apply ennreal_half (by positivity)
  rw [vol_half i (measurableSet_le continuous_l1.measurable measurable_const)
    (fun y => by simp [l1_refl]), vol_l1_le hr]
  ring_nf

/-- **The corner simplex** {u ≥ 0, u₀ + u₁ + u₂ < 2} has volume 4/3. -/
lemma vol_corner :
    volume {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 < 2} =
      ENNReal.ofReal (4 / 3) := by
  set S0 := {y : Fin 3 → ℝ | l1 y < 2}
  set S1 := S0 ∩ {y | 0 < y 0}
  set S2 := S1 ∩ {y | 0 < y 1}
  set S3 := S2 ∩ {y | 0 < y 2}
  have m0 : MeasurableSet S0 := measurableSet_lt continuous_l1.measurable measurable_const
  have mi : ∀ i : Fin 3, MeasurableSet {y : Fin 3 → ℝ | 0 < y i} := fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have m1 : MeasurableSet S1 := m0.inter (mi 0)
  have m2 : MeasurableSet S2 := m1.inter (mi 1)
  have e1 := vol_half 0 m0 (fun y => by simp [S0, l1_refl])
  have e2 := vol_half 1 m1 (fun y => by
    simp only [S1, S0, mem_inter_iff, mem_ofPred_eq, l1_refl, refl_apply_ne (by decide : (0 : Fin 3) ≠ 1)])
  have e3 := vol_half 2 m2 (fun y => by
    simp only [S2, S1, S0, mem_inter_iff, mem_ofPred_eq, l1_refl,
      refl_apply_ne (by decide : (0 : Fin 3) ≠ 2), refl_apply_ne (by decide : (1 : Fin 3) ≠ 2)])
  have hS0 : volume S0 = ENNReal.ofReal (32 / 3) := by
    rw [vol_l1_lt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h3 : volume S3 = ENNReal.ofReal (4 / 3) := by
    rw [hS0] at e1
    have v1 := ennreal_half (by norm_num) (show 2 * volume S1 = ENNReal.ofReal (2 * (16 / 3)) by
      rw [e1]; norm_num)
    rw [v1] at e2
    have v2 := ennreal_half (by norm_num) (show 2 * volume S2 = ENNReal.ofReal (2 * (8 / 3)) by
      rw [e2]; norm_num)
    rw [v2] at e3
    exact ennreal_half (by norm_num) (show 2 * volume S3 = ENNReal.ofReal (2 * (4 / 3)) by
      rw [e3]; norm_num)
  rw [← h3]
  symm
  apply vol_eq_of_sub_null (z := {y | y 0 = 0} ∪ {y | y 1 = 0} ∪ {y | y 2 = 0})
  · rintro y ⟨⟨⟨h0, ha⟩, hb⟩, hc⟩
    simp only [S0, l1, mem_ofPred_eq] at h0 ha hb hc
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc] at h0
    exact ⟨ha.le, hb.le, hc.le, h0⟩
  · rintro y ⟨ha, hb, hc, hs⟩
    by_cases h0 : y 0 = 0
    · exact Or.inr (Or.inl (Or.inl h0))
    by_cases h1 : y 1 = 0
    · exact Or.inr (Or.inl (Or.inr h1))
    by_cases h2 : y 2 = 0
    · exact Or.inr (Or.inr h2)
    have ha' := lt_of_le_of_ne ha (Ne.symm h0)
    have hb' := lt_of_le_of_ne hb (Ne.symm h1)
    have hc' := lt_of_le_of_ne hc (Ne.symm h2)
    refine Or.inl ⟨⟨⟨?_, ha'⟩, hb'⟩, hc'⟩
    simp only [S0, l1, mem_ofPred_eq]
    rw [abs_of_pos ha', abs_of_pos hb', abs_of_pos hc']; exact hs
  · exact measure_union_null (measure_union_null (plane_null 0 0) (plane_null 1 0)) (plane_null 2 0)

end DictoNesting.VolCorner
