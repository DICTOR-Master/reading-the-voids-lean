/-
Lean companion of DICTO's paper "Reading the Voids", Theorem 1: the angles that are not rational multiples of π.

`two_mul_rat_of_integral`: if `y = p + q √5` (`p, q` rational, `q ≠ 0`) is an algebraic integer, then `2p` is an
integer (the minimal polynomial of `y` over ℚ is `X² - 2p X + (p² - 5q²)`, and it has integer coefficients since ℤ
is integrally closed). With Mathlib's `Real.isIntegral_two_mul_cos_rat_mul_pi` (Niven): if `θ = rπ`, then
`2 cos 2θ` is an algebraic integer. Hence `arccos (-c) ∉ ℚπ` when `c² = A + B √5`, `B ≠ 0` and `8A - 4 ∉ ℤ`
(`arccos_neg_not_ratPi`). Applied to the three dihedral angles of the OG and the cut OG.
No `sorry`.
-/
module

public import Packets.OGBase
public import Mathlib.NumberTheory.Niven
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section

open Polynomial

namespace PacketsGen

open DehnCanon.Library

lemma irrational_sqrt_five : Irrational (√(5 : ℝ)) := by
  simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)

lemma rat_add_mul_sqrt5_eq_zero {a b : ℚ} (h : (a : ℝ) + b * √5 = 0) : b = 0 := by
  by_contra hb
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply irrational_sqrt_five
  refine ⟨-a / b, ?_⟩
  push_cast
  rw [div_eq_iff hb']
  linarith

/-- **An algebraic integer `p + q √5` with `q ≠ 0` has `2p ∈ ℤ`.** -/
theorem two_mul_rat_of_integral {y : ℝ} {p q : ℚ} (hy : y = p + q * √5) (hq : q ≠ 0)
    (hint : IsIntegral ℤ y) : ∃ z : ℤ, (z : ℚ) = 2 * p := by
  set P : ℚ[X] := X ^ 2 - C (2 * p) * X + C (p ^ 2 - 5 * q ^ 2) with hP
  have hdeg : P.natDegree = 2 := by rw [hP]; compute_degree!
  have hmon : P.Monic := by rw [hP]; monicity!
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot : aeval y P = 0 := by
    simp only [hP, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, eq_ratCast]
    rw [hy]; push_cast
    linear_combination (q : ℝ) ^ 2 * h5
  have hintQ : IsIntegral ℚ y := hint.tower_top
  have hnot : y ∉ (algebraMap ℚ ℝ).range := by
    rintro ⟨r, hr⟩
    have : ((p - r : ℚ) : ℝ) + q * √5 = 0 := by
      push_cast; rw [eq_ratCast] at hr; linarith
    exact hq (rat_add_mul_sqrt5_eq_zero this)
  have h2 : 2 ≤ (minpoly ℚ y).natDegree := (minpoly.two_le_natDegree_iff hintQ).2 hnot
  have hdvd : minpoly ℚ y ∣ P := minpoly.dvd ℚ y hroot
  have hle : (minpoly ℚ y).natDegree ≤ 2 := hdeg ▸ natDegree_le_of_dvd hdvd hmon.ne_zero
  have heq : P = minpoly ℚ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintQ) hmon hdvd (by omega)
  have hZ := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hc := congrArg (fun r => coeff r 1) (heq.trans hZ)
  simp only [hP, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C, coeff_map] at hc
  refine ⟨-(minpoly ℤ y).coeff 1, ?_⟩
  push_cast
  norm_num at hc
  linarith

/-- If `2 cos 2θ = p + q √5` with `q ≠ 0` and `2p ∉ ℤ`, then `θ` is not a rational multiple of π. -/
theorem not_ratPi_of_two_cos {θ : ℝ} {p q : ℚ} (h : 2 * Real.cos (2 * θ) = p + q * √5) (hq : q ≠ 0)
    (hp : ∀ z : ℤ, (z : ℚ) ≠ 2 * p) : θ ∉ ratPi := by
  intro hθ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hθ
  have e : 2 * θ = ((2 * r : ℚ) : ℝ) * Real.pi := by rw [← hr, Rat.smul_def]; push_cast; ring
  have hint := Real.isIntegral_two_mul_cos_rat_mul_pi (2 * r)
  rw [← e, h] at hint
  obtain ⟨z, hz⟩ := two_mul_rat_of_integral rfl hq hint
  exact hp z hz

/-- **`arccos (-c)` is not a rational multiple of π** when `0 ≤ c ≤ 1`, `c² = A + B √5`, `B ≠ 0`, `8A - 4 ∉ ℤ`. -/
theorem arccos_neg_not_ratPi {c : ℝ} {A B : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : c ^ 2 = A + B * √5)
    (hB : B ≠ 0) (hA : ∀ z : ℤ, (z : ℚ) ≠ 8 * A - 4) : Real.arccos (-c) ∉ ratPi := by
  have hcos : Real.cos (Real.arccos (-c)) = -c := Real.cos_arccos (by linarith) (by linarith)
  refine not_ratPi_of_two_cos (p := 4 * A - 2) (q := 4 * B) ?_ (by simpa using hB) ?_
  · rw [Real.cos_two_mul, hcos]; push_cast; linear_combination 4 * hc
  · intro z hz; exact hA z (by rw [hz]; ring)

/-! ### The three angle classes of Theorem 1 -/

/-- Cosine of the outer-normal angle at a hexagon-rim edge (OG and cut OG): `c² = (51 + 18√5)/109`. -/
noncomputable def cHex : ℝ := √((51 + 18 * √5) / 109)
/-- At a triangle–pentagon edge of the cut OG: `c² = (445 + 16√5)/545`. -/
noncomputable def cTP : ℝ := √((445 + 16 * √5) / 545)
/-- At a kite–kite edge of the OG: `c = (80 + 9√5)/109`. -/
noncomputable def cKK : ℝ := (80 + 9 * √5) / 109

lemma sqrt5_bounds : (2.236 : ℝ) < √5 ∧ √5 < 2.237 := by
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg _
  constructor <;> nlinarith

lemma sqrt_le_one_of {x : ℝ} (h : x ≤ 1) : √x ≤ 1 := Real.sqrt_le_one.mpr h

theorem hex_not_ratPi : Real.arccos (-cHex) ∉ ratPi := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  refine arccos_neg_not_ratPi (A := 51 / 109) (B := 18 / 109) (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)) ?_ (by norm_num) ?_
  · rw [cHex, Real.sq_sqrt (by positivity)]; push_cast; ring
  · intro z hz
    have : (z : ℚ) * 109 = -28 := by rw [hz]; norm_num
    have : z * 109 = -28 := by exact_mod_cast this
    omega

theorem tp_not_ratPi : Real.arccos (-cTP) ∉ ratPi := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  refine arccos_neg_not_ratPi (A := 89 / 109) (B := 16 / 545) (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)) ?_ (by norm_num) ?_
  · rw [cTP, Real.sq_sqrt (by positivity)]; push_cast; ring
  · intro z hz
    have : (z : ℚ) * 109 = 276 := by rw [hz]; norm_num
    have : z * 109 = 276 := by exact_mod_cast this
    omega

theorem kk_not_ratPi : Real.arccos (-cKK) ∉ ratPi := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine arccos_neg_not_ratPi (A := 6805 / 11881) (B := 1440 / 11881) (by unfold cKK; positivity)
    (by unfold cKK; rw [div_le_one (by norm_num)]; linarith) ?_ (by norm_num) ?_
  · unfold cKK; push_cast; linear_combination (81 / 11881 : ℝ) * h5
  · intro z hz
    have : (z : ℚ) * 11881 = 6916 := by rw [hz]; norm_num
    have : z * 11881 = 6916 := by exact_mod_cast this
    omega

/-! ### Two edge classes -/

open scoped RealInnerProductSpace TensorProduct

/-- The angle class at an edge from the Gram values of its two outward normals: if `⟪u, v⟫ > 0` and
`⟪u, v⟫² = ⟪u, u⟫ ⟪v, v⟫ c²` with `c ≥ 0`, the class is `arccos (-c)` (interior dihedral `π - arccos c`). -/
lemma theta_of_gram_sq {ι : Type} (a : ι → R3) (i j : ι) {c : ℝ} (hc : 0 ≤ c) (hX : 0 < ⟪a i, a i⟫)
    (hY : 0 < ⟪a j, a j⟫) (hg : 0 < ⟪a i, a j⟫)
    (hsq : ⟪a i, a j⟫ ^ 2 = ⟪a i, a i⟫ * ⟪a j, a j⟫ * c ^ 2)
    (hne : ⟪a i, a i⟫ * ⟪a j, a j⟫ ≠ ⟪a i, a j⟫ ^ 2) :
    theta (cone a ({i, j} : Set ι)) = (Submodule.Quotient.mk (Real.arccos (-c)) : Angle) := by
  rw [theta_pair_of_gram a rfl hX rfl rfl (d := -⟪a i, a j⟫) (by ring) (by rwa [neg_sq])]
  congr 2
  have hXY : 0 < ⟪a i, a i⟫ * ⟪a j, a j⟫ := mul_pos hX hY
  have hs : √(⟪a i, a i⟫ * ⟪a j, a j⟫) * c = ⟪a i, a j⟫ := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul hXY.le, ← hsq, Real.sqrt_sq hg.le]
  have hpos : 0 < √(⟪a i, a i⟫ * ⟪a j, a j⟫) := Real.sqrt_pos.2 hXY
  rw [neg_div, ← hs, mul_div_cancel_left₀ _ hpos.ne']

/-- **Two edge classes**: `a ⊗ θ + b ⊗ φ ≠ 0` when `b` is not a rational multiple of `a` and `φ ∉ ℚπ`. -/
theorem two_terms_ne_zero {a b θ φ : ℝ} (hab : b ∉ Submodule.span ℚ {a}) (hφ : φ ∉ ratPi) :
    edgeTerm a θ + edgeTerm b φ ≠ 0 := by
  intro h
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hab inferInstance
  have hfa : f a = 0 := by
    have : f a ∈ (Submodule.span ℚ {a}).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rw [hf0] at this; exact (Submodule.mem_bot ℚ).1 this
  have hx : (Submodule.Quotient.mk φ : Angle) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]; exact hφ
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℚ Angle, g (Submodule.Quotient.mk φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 hc)
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ f g)) h
  simp only [edgeTerm, map_add, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    map_zero, hfa] at h2
  rw [LinearMap.zero_apply, zero_add] at h2
  exact mul_ne_zero hf hg h2

/-- Lengths with `a² = A₁ + B₁ √5`, `b² = A₂ + B₂ √5` (rational) and `A₂ B₁ ≠ A₁ B₂`: `b ∉ ℚ a`. -/
theorem not_mem_span_of_sq {a b : ℝ} {A₁ B₁ A₂ B₂ : ℚ} (ha : a ^ 2 = A₁ + B₁ * √5) (hb : b ^ 2 = A₂ + B₂ * √5)
    (hdet : A₂ * B₁ ≠ A₁ * B₂) : b ∉ Submodule.span ℚ {a} := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  rw [Rat.smul_def] at hr
  have e : ((A₂ - r ^ 2 * A₁ : ℚ) : ℝ) + ((B₂ - r ^ 2 * B₁ : ℚ) : ℝ) * √5 = 0 := by
    push_cast; linear_combination (-1 : ℝ) * hb + (r : ℝ) ^ 2 * ha - (r * a + b) * hr
  have hB := rat_add_mul_sqrt5_eq_zero e
  have hA : ((A₂ - r ^ 2 * A₁ : ℚ) : ℝ) = 0 := by rw [hB] at e; simpa using e
  have hA' : A₂ - r ^ 2 * A₁ = 0 := by exact_mod_cast hA
  apply hdet
  linear_combination B₁ * hA' - A₁ * hB

end PacketsGen
