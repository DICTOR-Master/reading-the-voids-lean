/-
Lean companion of DICTO's paper "Reading the Voids": **the two angles of the OG are independent of π and of the
angles of the tetrahedron, the dodecahedron and the golden pieces.**

`og_angles_independent`: if a rational combination
`a · arccos(-cKK) + b · arccos(-cHex) + c · arccos(1/3) + d · arccos(1/√5) + e · arccos((3 - √5)/√(3(10 - 2√5)))
+ f · arccos((τ + 1)/(√3 √(τ + 2)))`, `τ = (1 + √5)/2`, is a rational multiple of π, then `a = 0` and `b = 0`.
(`arccos(1/3)` is the dihedral angle of the regular tetrahedron; `arccos(1/√5)` is π minus that of the
dodecahedron; the last two angles are the paper's δ, whose cosine equals `(τ - 1)/(√3 √(τ + 2))`, and β, the angles
of the golden pieces.) So no solids whose Dehn invariants lie in the span of these four angles can cancel a term of
the Dehn invariant of the OG. `cutOG_pentagon_angle_independent`: the same for the pentagon-edge angle
`arccos(-cTP)` of the cut OG, since `2 · arccos(-cTP) + arccos(1/√5) + arccos(-cKK)` is an odd multiple of π
(`tp_relation`).

Proof, with `E θ = exp(iθ)`. After clearing denominators the relation is
`E(N1)^m1 · E(2 N2)^m2 · E(T)^m3 · E(A)^m4 · E(2B)^m5 · E(2β)^m6 = 1` with whole exponents. The six numbers are
exact: `E(N1)`, `E(A)`, `E(2B)`, `E(2β)` lie in ℚ(√5)(i), `E(2 N2)` in ℚ(√5)(√3 i), `E(T)` in ℚ(√2 i).
1. Since √2, √3, √6 are not in ℚ(√5), comparing real and imaginary parts gives `E(2 N2)^m2 = ±1` (`core`), so
   `m2 = 0`: the angle `N2` is not a rational multiple of π (`hex_not_ratPi`). Then `E(T)^m3 = ±1` and
   `E(N1)^(2 m1) · E(A)^(2 m4) · E(2B)^(2 m5) · E(2β)^(2 m6) = 1`.
2. `(17 - 6√5) · E(N1) = (-10 + 3√5) + (-12 + 6√5) i`, and `17 - 6√5` divides 109. Under the ring map from
   ℤ[√5][i] to the integers modulo 109 with `√5 ↦ 21`, `i ↦ 76`, the number `17 - 6√5` goes to 0, while
   `(-10 + 3√5) + (-12 + 6√5) i`, `5 E(A)^{±1}`, `15 E(2B)^{±1}` and `15 E(2β)^{±1}` go to nonzero classes. A relation with
   `m1 ≠ 0` would make a product of nonzero classes zero (`no_rel`).
The method (multiplicative independence of numbers on the unit circle read at a prime) is that of J. H. Conway,
C. Radin and L. Sadun (Discrete Comput. Geom. 22, 1999), here at a prime of ℚ(√5) above 109.
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.OGAngles
public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open scoped Real ComplexConjugate

namespace PacketsGen

open DehnCanon.Library

/-! ### The field ℚ(√5) inside ℝ -/

/-- The real numbers `r + s √5` with `r`, `s` rational. -/
def Q5 (x : ℝ) : Prop := ∃ r s : ℚ, x = r + s * √5

lemma s5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma q5_ofRat (r : ℚ) : Q5 r := ⟨r, 0, by simp⟩

lemma q5_mk (r s : ℚ) : Q5 (r + s * √5) := ⟨r, s, rfl⟩

lemma Q5.add {x y : ℝ} (hx : Q5 x) (hy : Q5 y) : Q5 (x + y) := by
  obtain ⟨r, s, rfl⟩ := hx
  obtain ⟨r', s', rfl⟩ := hy
  exact ⟨r + r', s + s', by push_cast; ring⟩

lemma Q5.neg {x : ℝ} (hx : Q5 x) : Q5 (-x) := by
  obtain ⟨r, s, rfl⟩ := hx
  exact ⟨-r, -s, by push_cast; ring⟩

lemma Q5.sub {x y : ℝ} (hx : Q5 x) (hy : Q5 y) : Q5 (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Q5.mul {x y : ℝ} (hx : Q5 x) (hy : Q5 y) : Q5 (x * y) := by
  obtain ⟨r, s, rfl⟩ := hx
  obtain ⟨r', s', rfl⟩ := hy
  exact ⟨r * r' + 5 * s * s', r * s' + s * r', by push_cast; linear_combination ((s : ℝ) * s') * s5⟩

lemma q5_zero {r s : ℚ} (h : (r : ℝ) + s * √5 = 0) : r = 0 ∧ s = 0 := by
  have hs := rat_add_mul_sqrt5_eq_zero h
  subst hs
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

lemma Q5.div {x y : ℝ} (hx : Q5 x) (hy : Q5 y) (hy0 : y ≠ 0) : Q5 (x / y) := by
  obtain ⟨r, s, rfl⟩ := hy
  have hprod : ((r : ℝ) + s * √5) * (r - s * √5) = (r : ℝ) ^ 2 - 5 * (s : ℝ) ^ 2 := by
    linear_combination (-(s : ℝ) ^ 2) * s5
  have hn : (r : ℝ) ^ 2 - 5 * (s : ℝ) ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hprod
    rcases mul_eq_zero.1 hprod with h2 | h2
    · exact hy0 h2
    · have h3 : ((r : ℚ) : ℝ) + ((-s : ℚ) : ℝ) * √5 = 0 := by push_cast; linarith
      obtain ⟨hr, hs⟩ := q5_zero h3
      apply hy0
      rw [hr, neg_eq_zero.1 hs]; simp
  have hc : Q5 ((r : ℝ) - s * √5) := ⟨r, -s, by push_cast; ring⟩
  have hi : Q5 (((r ^ 2 - 5 * s ^ 2 : ℚ)⁻¹ : ℚ) : ℝ) := q5_ofRat _
  have e : x / (r + s * √5) = x * (r - s * √5) * (((r ^ 2 - 5 * s ^ 2 : ℚ)⁻¹ : ℚ) : ℝ) := by
    push_cast
    rw [div_eq_iff hy0]
    have h2 : x * (↑r - ↑s * √5) * ((r : ℝ) ^ 2 - 5 * (s : ℝ) ^ 2)⁻¹ * (↑r + ↑s * √5) =
        x * ((↑r + ↑s * √5) * (↑r - ↑s * √5)) * ((r : ℝ) ^ 2 - 5 * (s : ℝ) ^ 2)⁻¹ := by ring
    rw [h2, hprod, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [e]
  exact (hx.mul hc).mul hi

/-- If `x` and `x w` lie in ℚ(√5) and `w` does not, then `x = 0`. -/
lemma q5_mul_irr {x w : ℝ} (hw : ¬ Q5 w) (hx : Q5 x) (hxw : Q5 (x * w)) : x = 0 := by
  by_contra h0
  apply hw
  have h := hxw.div hx h0
  rwa [mul_div_cancel_left₀ w h0] at h

lemma sqrt_not_q5 (n : ℕ) (h1 : Irrational √(n : ℝ)) (h2 : Irrational √((5 * n : ℕ) : ℝ)) :
    ¬ Q5 √(n : ℝ) := by
  rintro ⟨r, s, h⟩
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h0 : (((r ^ 2 + 5 * s ^ 2 - n : ℚ)) : ℝ) + ((2 * r * s : ℚ) : ℝ) * √5 = 0 := by
    push_cast
    rw [h] at hsq
    linear_combination hsq - (s : ℝ) ^ 2 * s5
  obtain ⟨-, hrs⟩ := q5_zero h0
  have hrs' : r = 0 ∨ s = 0 := by
    rcases mul_eq_zero.1 hrs with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · norm_num at h4
      · exact Or.inl h4
    · exact Or.inr h3
  rcases hrs' with rfl | rfl
  · apply h2
    have h3 : √(n : ℝ) = s * √5 := by rw [h]; push_cast; ring
    refine ⟨5 * s, ?_⟩
    push_cast
    rw [Real.sqrt_mul (by norm_num) (n : ℝ), h3]
    linear_combination (-(s : ℝ)) * s5
  · apply h1
    exact ⟨r, by rw [h]; simp⟩

lemma irr_sqrt (n : ℕ) (h : ¬ IsSquare n) : Irrational √(n : ℝ) := irrational_sqrt_natCast_iff.2 h

lemma not_sq {n : ℕ} (hn : n ≤ 35) (h : ∀ k : ℕ, k ≤ 5 → k * k ≠ n) : ¬ IsSquare n := by
  rintro ⟨k, hk⟩
  have hk5 : k ≤ 5 := by nlinarith
  exact h k hk5 hk.symm

lemma not_q5_sqrt2 : ¬ Q5 √2 := by
  have h := sqrt_not_q5 2 (irr_sqrt 2 (not_sq (by norm_num) (by decide))) (irr_sqrt _ (not_sq (by norm_num) (by decide)))
  simpa using h

lemma not_q5_sqrt3 : ¬ Q5 √3 := by
  have h := sqrt_not_q5 3 (irr_sqrt 3 (not_sq (by norm_num) (by decide))) (irr_sqrt _ (not_sq (by norm_num) (by decide)))
  simpa using h

lemma not_q5_sqrt6 : ¬ Q5 (√3 * √2) := by
  have h := sqrt_not_q5 6 (irr_sqrt 6 (not_sq (by norm_num) (by decide))) (irr_sqrt _ (not_sq (by norm_num) (by decide)))
  have e : √3 * √2 = √((6 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [e]; exact h

/-! ### Complex numbers `p + q w i` with `p`, `q` in ℚ(√5) -/

/-- The complex numbers `p + q w i` with `p`, `q` in ℚ(√5). -/
def InS (w : ℝ) (z : ℂ) : Prop := Q5 z.re ∧ ∃ q : ℝ, Q5 q ∧ z.im = q * w

lemma InS.mul {w : ℝ} (hw : Q5 (w * w)) {z z' : ℂ} (h : InS w z) (h' : InS w z') : InS w (z * z') := by
  obtain ⟨hp, q, hq, e⟩ := h
  obtain ⟨hp', q', hq', e'⟩ := h'
  refine ⟨?_, z.re * q' + q * z'.re, (hp.mul hq').add (hq.mul hp'), ?_⟩
  · rw [Complex.mul_re, e, e']
    have h1 : z.re * z'.re - q * w * (q' * w) = z.re * z'.re - q * q' * (w * w) := by ring
    rw [h1]; exact (hp.mul hp').sub ((hq.mul hq').mul hw)
  · rw [Complex.mul_im, e, e']; ring

lemma InS.one (w : ℝ) : InS w 1 :=
  ⟨by simpa using q5_ofRat 1, 0, by simpa using q5_ofRat 0, by simp⟩

lemma InS.conj {w : ℝ} {z : ℂ} (h : InS w z) : InS w (conj z) := by
  obtain ⟨hp, q, hq, e⟩ := h
  exact ⟨by simpa using hp, -q, hq.neg, by simp [e]⟩

lemma InS.pow {w : ℝ} (hw : Q5 (w * w)) {z : ℂ} (h : InS w z) (n : ℕ) : InS w (z ^ n) := by
  induction n with
  | zero => simpa using InS.one w
  | succ k ih => rw [pow_succ]; exact ih.mul hw h

lemma InS.zpow {w : ℝ} (hw : Q5 (w * w)) {z : ℂ} (h : InS w z) (hz : ‖z‖ = 1) (n : ℤ) : InS w (z ^ n) := by
  cases n with
  | ofNat k => simpa using h.pow hw k
  | negSucc k =>
    rw [zpow_negSucc, Complex.inv_eq_conj (by rw [norm_pow, hz, one_pow])]
    exact (h.pow hw (k + 1)).conj

lemma inv_of_mul_eq_one {X W : ℂ} (nX : ‖X‖ = 1) (h : X * W = 1) : W = conj X := by
  rw [← Complex.inv_eq_conj nX]
  exact eq_inv_of_mul_eq_one_right h

/-- The comparison of real and imaginary parts. -/
lemma core {X Y Z : ℂ} (hX : InS 1 X) (hY : InS √3 Y) (hZ : InS √2 Z) (nX : ‖X‖ = 1) (nZ : ‖Z‖ = 1)
    (h : X * Y * Z = 1) : Y.im = 0 ∧ (Y = 1 → Z.im = 0) := by
  have hYZ : InS 1 (Y * Z) := by
    have e : Y * Z = conj X := inv_of_mul_eq_one nX (by rw [← h]; ring)
    rw [e]; exact hX.conj
  obtain ⟨hr, s, hs, eY⟩ := hY
  obtain ⟨ht, u, hu, eZ⟩ := hZ
  refine ⟨?_, ?_⟩
  · obtain ⟨hre, q, hq, him⟩ := hYZ
    rw [Complex.mul_re, eY, eZ] at hre
    rw [Complex.mul_im, eY, eZ, mul_one] at him
    have h1 : Q5 (s * u * (√3 * √2)) := by
      have e : s * u * (√3 * √2) = Y.re * Z.re - (Y.re * Z.re - s * √3 * (u * √2)) := by ring
      rw [e]; exact (hr.mul ht).sub hre
    have hsu := q5_mul_irr not_q5_sqrt6 (hs.mul hu) h1
    rcases mul_eq_zero.1 hsu with h0 | h0
    · rw [eY, h0, zero_mul]
    · -- `Z` is real, so it is not zero and `s t √3` lies in ℚ(√5)
      have hZim : Z.im = 0 := by rw [eZ, h0, zero_mul]
      have hZre : Z.re ≠ 0 := by
        intro h2
        have : Z = 0 := Complex.ext h2 hZim
        rw [this, norm_zero] at nZ
        exact zero_ne_one nZ
      have h3 : Q5 (s * Z.re * √3) := by
        have e : s * Z.re * √3 = q := by rw [← him, h0]; ring
        rw [e]; exact hq
      have hst := q5_mul_irr not_q5_sqrt3 (hs.mul ht) h3
      rcases mul_eq_zero.1 hst with h4 | h4
      · rw [eY, h4, zero_mul]
      · exact absurd h4 hZre
  · intro hY1
    have e : Z = conj X := inv_of_mul_eq_one nX (by rw [← h, hY1]; ring)
    have hZ1 : InS 1 Z := by rw [e]; exact hX.conj
    obtain ⟨-, q, hq, him⟩ := hZ1
    rw [mul_one] at him
    have h1 : Q5 (u * √2) := by rw [← eZ, him]; exact hq
    rw [eZ, q5_mul_irr not_q5_sqrt2 hu h1, zero_mul]

lemma real_unit_sq {Y : ℂ} (h0 : Y.im = 0) (hn : ‖Y‖ = 1) : Y ^ 2 = 1 := by
  have h1 : Y.re * Y.re + Y.im * Y.im = 1 := by
    have h2 := Complex.sq_norm Y
    rw [hn, Complex.normSq_apply] at h2
    linarith
  rw [h0] at h1
  apply Complex.ext
  · rw [sq, Complex.mul_re, h0]; simp; linarith
  · rw [sq, Complex.mul_im, h0]; simp

/-! ### The numbers `E θ = exp(iθ)` -/

/-- `E θ = exp(iθ)`. -/
noncomputable def E (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma E_eq (θ : ℝ) : E θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [E, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma E_norm (θ : ℝ) : ‖E θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  rw [E, E, E, ← Complex.exp_add]; congr 1; push_cast; ring

lemma E_int (n : ℤ) (θ : ℝ) : E ((n : ℝ) * θ) = E θ ^ n := by
  rw [E, E, ← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma E_inv (θ : ℝ) : (E θ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have h := E_eq (-θ)
  rw [Real.cos_neg, Real.sin_neg] at h
  have h2 : E (-θ) = (E θ)⁻¹ := by
    rw [E, E, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [← h2, h]; push_cast; ring

lemma E_re (θ : ℝ) : (E θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

lemma E_im (θ : ℝ) : (E θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

lemma inS_E {w θ q : ℝ} (hc : Q5 (Real.cos θ)) (hq : Q5 q) (hs : Real.sin θ = q * w) : InS w (E θ) :=
  ⟨by rw [E_re]; exact hc, q, hq, by rw [E_im]; exact hs⟩

/-- A power of `E θ` is 1 only for the power 0, when `θ` is not a rational multiple of π. -/
lemma E_zpow_eq_one {θ : ℝ} (hθ : θ ∉ ratPi) {n : ℤ} (h : E θ ^ n = 1) : n = 0 := by
  by_contra hn
  apply hθ
  rw [← E_int, E, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2 : (n : ℝ) * θ = k * (2 * π) := by
    have h3 := congrArg Complex.im hk
    simpa using h3
  rw [ratPi, Submodule.mem_span_singleton]
  refine ⟨2 * k / n, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Rat.smul_def]
  push_cast
  field_simp
  linarith

/-! ### The five angles, exactly -/

/-- The kite–kite angle of the OG. -/
noncomputable def aN1 : ℝ := Real.arccos (-cKK)
/-- The hexagon-rim angle of the OG. -/
noncomputable def aN2 : ℝ := Real.arccos (-cHex)
/-- The dihedral angle of the regular tetrahedron. -/
noncomputable def aT : ℝ := Real.arccos (1 / 3)
/-- π minus the dihedral angle of the dodecahedron. -/
noncomputable def aA : ℝ := Real.arccos (1 / √5)
/-- The third basis angle. -/
noncomputable def aB : ℝ := Real.arccos ((3 - √5) / √(3 * (10 - 2 * √5)))

lemma sqrt_of_sq {y t : ℝ} (ht : 0 ≤ t) (h : y = t ^ 2) : √y = t := by rw [h, Real.sqrt_sq ht]

lemma cos_N1 : Real.cos aN1 = -cKK := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold aN1
  apply Real.cos_arccos <;> unfold cKK
  · rw [neg_le_neg_iff, div_le_one (by norm_num)]; linarith
  · have : (0 : ℝ) ≤ (80 + 9 * √5) / 109 := by positivity
    linarith

lemma sin_N1 : Real.sin aN1 = 6 * (5 * √5 - 4) / 109 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold aN1
  rw [Real.sin_arccos]
  apply sqrt_of_sq (by apply div_nonneg _ (by norm_num); nlinarith)
  unfold cKK
  linear_combination (-(981 / 11881 : ℝ)) * s5

lemma hex_sq : cHex ^ 2 = (51 + 18 * √5) / 109 := by
  rw [cHex, Real.sq_sqrt (by positivity)]

lemma cos_N2 : Real.cos aN2 = -cHex := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold aN2
  apply Real.cos_arccos
  · rw [neg_le_neg_iff]; unfold cHex
    exact Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)
  · have : (0 : ℝ) ≤ cHex := Real.sqrt_nonneg _
    linarith

lemma cos_2N2 : Real.cos (2 * aN2) = (-7 + 36 * √5) / 109 := by
  rw [Real.cos_two_mul, cos_N2, neg_sq, hex_sq]; ring

lemma sin_2N2 : Real.sin (2 * aN2) = (-(42 + 2 * √5) / 109) * √3 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sin aN2 = √(1 - cHex ^ 2) := by
    unfold aN2; rw [Real.sin_arccos, neg_sq]
  have hprod : cHex * √(1 - cHex ^ 2) = √3 * ((21 + √5) / 109) := by
    have hc0 : 0 ≤ cHex := Real.sqrt_nonneg _
    have h1 : cHex * √(1 - cHex ^ 2) = √(cHex ^ 2 * (1 - cHex ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]
    rw [h1, hex_sq]
    have h2 : (51 + 18 * √5) / 109 * (1 - (51 + 18 * √5) / 109) = 3 * ((21 + √5) / 109) ^ 2 := by
      linear_combination (-(327 / 11881 : ℝ)) * s5
    rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  rw [Real.sin_two_mul, hs, cos_N2]
  linear_combination (-2 : ℝ) * hprod

lemma cos_T : Real.cos aT = 1 / 3 := by
  unfold aT; apply Real.cos_arccos <;> norm_num

lemma sin_T : Real.sin aT = (2 / 3) * √2 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  unfold aT
  rw [Real.sin_arccos]
  apply sqrt_of_sq (by positivity)
  linear_combination (-(4 / 9 : ℝ)) * h2

lemma inv_sqrt5 : 1 / √5 = √5 / 5 := by
  have h0 : (0 : ℝ) < √5 := by positivity
  rw [div_eq_div_iff h0.ne' (by norm_num)]
  linear_combination (-1 : ℝ) * s5

lemma cos_A : Real.cos aA = √5 / 5 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold aA
  rw [inv_sqrt5]
  apply Real.cos_arccos <;> linarith

lemma sin_A : Real.sin aA = 2 * √5 / 5 := by
  unfold aA
  rw [Real.sin_arccos, inv_sqrt5]
  apply sqrt_of_sq (by positivity)
  linear_combination (-(1 / 5 : ℝ)) * s5

/-- The cosine of the third basis angle. -/
noncomputable def cB : ℝ := (3 - √5) / √(3 * (10 - 2 * √5))

lemma cB_nonneg : 0 ≤ cB := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold cB
  exact div_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma cB_sq : cB ^ 2 = (5 - 2 * √5) / 15 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hpos : (0 : ℝ) < 3 * (10 - 2 * √5) := by linarith
  unfold cB
  rw [div_pow, Real.sq_sqrt hpos.le, div_eq_div_iff hpos.ne' (by norm_num)]
  linear_combination (3 : ℝ) * s5

lemma cB_le_one : cB ≤ 1 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have h := cB_sq
  have h0 := cB_nonneg
  nlinarith

/-- The third basis angle is the paper's δ: its cosine is `(τ - 1)/(√3 √(τ + 2))`, `τ = (1 + √5)/2`. -/
lemma cB_eq_delta : cB = ((1 + √5) / 2 - 1) / (√3 * √((1 + √5) / 2 + 2)) := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hpos : (0 : ℝ) < (1 + √5) / 2 + 2 := by linarith
  have h1 : 0 ≤ ((1 + √5) / 2 - 1) / (√3 * √((1 + √5) / 2 + 2)) :=
    div_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← sq_eq_sq₀ cB_nonneg h1, cB_sq, div_pow, mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (by norm_num),
    eq_comm, div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (27 / 4 : ℝ) * s5

lemma cos_B : Real.cos aB = cB := by
  have h0 := cB_nonneg
  show Real.cos (Real.arccos cB) = cB
  exact Real.cos_arccos (by linarith) cB_le_one

lemma cos_2B : Real.cos (2 * aB) = (-5 - 4 * √5) / 15 := by
  rw [Real.cos_two_mul, cos_B, cB_sq]; ring

lemma sin_2B : Real.sin (2 * aB) = 2 * (5 - √5) / 15 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hs : Real.sin aB = √(1 - cB ^ 2) := Real.sin_arccos _
  have hprod : cB * √(1 - cB ^ 2) = (5 - √5) / 15 := by
    have h1 : cB * √(1 - cB ^ 2) = √(cB ^ 2 * (1 - cB ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq cB_nonneg]
    rw [h1, cB_sq]
    apply sqrt_of_sq (by apply div_nonneg _ (by norm_num); linarith)
    linear_combination (-(1 / 45 : ℝ)) * s5
  rw [Real.sin_two_mul, hs, cos_B]
  linear_combination (2 : ℝ) * hprod

/-- The cosine of the golden angle β = arccos((τ + 1)/(√3 √(τ + 2))), τ = (1 + √5)/2. -/
noncomputable def cBe : ℝ := ((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2))

/-- The golden angle β. -/
noncomputable def aBe : ℝ := Real.arccos (((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2)))

lemma cBe_nonneg : 0 ≤ cBe := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  unfold cBe
  exact div_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma cBe_sq : cBe ^ 2 = (5 + 2 * √5) / 15 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hpos : (0 : ℝ) < (1 + √5) / 2 + 2 := by linarith
  unfold cBe
  rw [div_pow, mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (by norm_num), div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (3 / 4 : ℝ) * s5

lemma cBe_le_one : cBe ≤ 1 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have h := cBe_sq
  have h0 := cBe_nonneg
  nlinarith

lemma cos_Be : Real.cos aBe = cBe := by
  have h0 := cBe_nonneg
  show Real.cos (Real.arccos cBe) = cBe
  exact Real.cos_arccos (by linarith) cBe_le_one

lemma cos_2Be : Real.cos (2 * aBe) = (-5 + 4 * √5) / 15 := by
  rw [Real.cos_two_mul, cos_Be, cBe_sq]; ring

lemma sin_2Be : Real.sin (2 * aBe) = 2 * (5 + √5) / 15 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hs : Real.sin aBe = √(1 - cBe ^ 2) := Real.sin_arccos _
  have hprod : cBe * √(1 - cBe ^ 2) = (5 + √5) / 15 := by
    have h1 : cBe * √(1 - cBe ^ 2) = √(cBe ^ 2 * (1 - cBe ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq cBe_nonneg]
    rw [h1, cBe_sq]
    apply sqrt_of_sq (by positivity)
    linear_combination (-(1 / 45 : ℝ)) * s5
  rw [Real.sin_two_mul, hs, cos_Be]
  linear_combination (2 : ℝ) * hprod

lemma q5_one_sq : Q5 ((1 : ℝ) * 1) := by simpa using q5_ofRat 1

lemma q5_three : Q5 (√3 * √3) := by
  rw [Real.mul_self_sqrt (by norm_num)]; simpa using q5_ofRat 3

lemma q5_two : Q5 (√2 * √2) := by
  rw [Real.mul_self_sqrt (by norm_num)]; simpa using q5_ofRat 2

lemma inS_N1 : InS 1 (E aN1) := by
  refine inS_E (q := 6 * (5 * √5 - 4) / 109) ?_ ?_ (by rw [sin_N1, mul_one])
  · rw [cos_N1, cKK]; exact ⟨-80 / 109, -9 / 109, by push_cast; ring⟩
  · exact ⟨-24 / 109, 30 / 109, by push_cast; ring⟩

lemma inS_N2 : InS √3 (E (2 * aN2)) := by
  refine inS_E (q := -(42 + 2 * √5) / 109) ?_ ?_ sin_2N2
  · rw [cos_2N2]; exact ⟨-7 / 109, 36 / 109, by push_cast; ring⟩
  · exact ⟨-42 / 109, -2 / 109, by push_cast; ring⟩

lemma inS_T : InS √2 (E aT) := by
  refine inS_E (q := 2 / 3) ?_ ?_ sin_T
  · rw [cos_T]; exact ⟨1 / 3, 0, by push_cast; ring⟩
  · exact ⟨2 / 3, 0, by push_cast; ring⟩

lemma inS_A : InS 1 (E aA) := by
  refine inS_E (q := 2 * √5 / 5) ?_ ?_ (by rw [sin_A, mul_one])
  · rw [cos_A]; exact ⟨0, 1 / 5, by push_cast; ring⟩
  · exact ⟨0, 2 / 5, by push_cast; ring⟩

lemma inS_B : InS 1 (E (2 * aB)) := by
  refine inS_E (q := 2 * (5 - √5) / 15) ?_ ?_ (by rw [sin_2B, mul_one])
  · rw [cos_2B]; exact ⟨-5 / 15, -4 / 15, by push_cast; ring⟩
  · exact ⟨10 / 15, -2 / 15, by push_cast; ring⟩

lemma inS_Be : InS 1 (E (2 * aBe)) := by
  refine inS_E (q := 2 * (5 + √5) / 15) ?_ ?_ (by rw [sin_2Be, mul_one])
  · rw [cos_2Be]; exact ⟨-5 / 15, 4 / 15, by push_cast; ring⟩
  · exact ⟨10 / 15, 2 / 15, by push_cast; ring⟩

/-! ### The ring map to the integers modulo 109 -/

/-- The real number of an element of ℤ[√5]. -/
noncomputable def toR : ℤ√5 →+* ℝ := Zsqrtd.toReal (d := 5) (by norm_num)

lemma toR_mk (a b : ℤ) : toR ⟨a, b⟩ = a + b * √5 := by
  show ((a : ℝ) + b * √((5 : ℤ) : ℝ)) = _
  norm_num

lemma toR_inj : Function.Injective toR := by
  apply Zsqrtd.toReal_injective
  intro n h
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The ring map ℤ[√5] → ℤ/109 with `√5 ↦ 21`. -/
def phi109 : ℤ√5 →+* ZMod 109 := Zsqrtd.lift ⟨21, by decide⟩

lemma phi_mk (a b : ℤ) : phi109 ⟨a, b⟩ = a + b * 21 := rfl

/-- `z` is a number `u + v i` with `u`, `v` in ℤ[√5], and `x` is its class modulo 109 under `√5 ↦ 21`, `i ↦ 76`. -/
def IsG (z : ℂ) (x : ZMod 109) : Prop :=
  ∃ u v : ℤ√5, z = (toR u : ℂ) + (toR v : ℂ) * Complex.I ∧ x = phi109 u + 76 * phi109 v

lemma IsG.unique {z : ℂ} {x y : ZMod 109} (h : IsG z x) (h' : IsG z y) : x = y := by
  obtain ⟨u, v, e, rfl⟩ := h
  obtain ⟨u', v', e', rfl⟩ := h'
  have hre : toR u = toR u' := by
    have h1 := congrArg Complex.re (e.symm.trans e')
    simpa using h1
  have him : toR v = toR v' := by
    have h1 := congrArg Complex.im (e.symm.trans e')
    simpa using h1
  rw [toR_inj hre, toR_inj him]

lemma IsG.mul {z z' : ℂ} {x x' : ZMod 109} (h : IsG z x) (h' : IsG z' x') : IsG (z * z') (x * x') := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  obtain ⟨u', v', rfl, rfl⟩ := h'
  refine ⟨u * u' - v * v', u * v' + v * u', ?_, ?_⟩
  · simp only [map_sub, map_add, map_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination ((toR v : ℂ) * toR v') * Complex.I_mul_I
  · have h76 : (76 : ZMod 109) * 76 = -1 := by decide
    simp only [map_sub, map_add, map_mul]
    linear_combination (phi109 v * phi109 v') * h76

lemma IsG.one : IsG 1 1 := ⟨1, 0, by simp, by simp⟩

lemma IsG.pow {z : ℂ} {x : ZMod 109} (h : IsG z x) (n : ℕ) : IsG (z ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using IsG.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma IsG.natCast (N : ℕ) : IsG (N : ℂ) (N : ZMod 109) := ⟨N, 0, by simp, by simp⟩

lemma isG_mk (a b c d : ℤ) :
    IsG ((((a : ℝ) + b * √5 : ℝ) : ℂ) + (((c : ℝ) + d * √5 : ℝ) : ℂ) * Complex.I)
      (((a : ZMod 109) + b * 21) + 76 * ((c : ZMod 109) + d * 21)) :=
  ⟨⟨a, b⟩, ⟨c, d⟩, by rw [toR_mk, toR_mk], by rw [phi_mk, phi_mk]⟩

instance fact109 : Fact (Nat.Prime 109) := ⟨by norm_num⟩

lemma s5c : ((√5 : ℝ) : ℂ) * ((√5 : ℝ) : ℂ) = 5 := by exact_mod_cast s5

/-- `(17 - 6√5) E(N1) = (-10 + 3√5) + (-12 + 6√5) i`, of class `-3`. -/
lemma g_N1 : IsG (((17 - 6 * √5 : ℝ) : ℂ) * E aN1) (-3) := by
  have e : ((17 - 6 * √5 : ℝ) : ℂ) * E aN1 =
      ((((-10 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((-12 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_eq, cos_N1, sin_N1, cKK]
    push_cast
    linear_combination (54 / 109 - 180 / 109 * Complex.I) * s5c
  rw [e]
  have h := isG_mk (-10) 3 (-12) 6
  have hx : ((((-10 : ℤ) : ZMod 109) + ((3 : ℤ) : ZMod 109) * 21) + 76 * (((-12 : ℤ) : ZMod 109) + ((6 : ℤ) : ZMod 109) * 21)) = -3 := by
    decide
  rw [hx] at h; exact h

lemma g_pi : IsG ((17 - 6 * √5 : ℝ) : ℂ) 0 := by
  have e : ((17 - 6 * √5 : ℝ) : ℂ) =
      ((((17 : ℤ) : ℝ) + ((-6 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e]
  have h := isG_mk 17 (-6) 0 0
  have hx : ((((17 : ℤ) : ZMod 109) + ((-6 : ℤ) : ZMod 109) * 21) + 76 * (((0 : ℤ) : ZMod 109) + ((0 : ℤ) : ZMod 109) * 21)) = 0 := by
    decide
  rw [hx] at h; exact h

lemma g_A : IsG (((5 : ℕ) : ℂ) * E aA) 52 := by
  have e : ((5 : ℕ) : ℂ) * E aA =
      ((((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((0 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_eq, cos_A, sin_A]; push_cast; ring
  rw [e]
  have h := isG_mk 0 1 0 2
  have hx : ((((0 : ℤ) : ZMod 109) + ((1 : ℤ) : ZMod 109) * 21) + 76 * (((0 : ℤ) : ZMod 109) + ((2 : ℤ) : ZMod 109) * 21)) = 52 := by
    decide
  rw [hx] at h; exact h

lemma g_A' : IsG (((5 : ℕ) : ℂ) * (E aA)⁻¹) 99 := by
  have e : ((5 : ℕ) : ℂ) * (E aA)⁻¹ =
      ((((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((0 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_inv, cos_A, sin_A]; push_cast; ring
  rw [e]
  have h := isG_mk 0 1 0 (-2)
  have hx : ((((0 : ℤ) : ZMod 109) + ((1 : ℤ) : ZMod 109) * 21) + 76 * (((0 : ℤ) : ZMod 109) + ((-2 : ℤ) : ZMod 109) * 21)) = 99 := by
    decide
  rw [hx] at h; exact h

lemma g_B : IsG (((15 : ℕ) : ℂ) * E (2 * aB)) 95 := by
  have e : ((15 : ℕ) : ℂ) * E (2 * aB) =
      ((((-5 : ℤ) : ℝ) + ((-4 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((10 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_eq, cos_2B, sin_2B]; push_cast; ring
  rw [e]
  have h := isG_mk (-5) (-4) 10 (-2)
  have hx : ((((-5 : ℤ) : ZMod 109) + ((-4 : ℤ) : ZMod 109) * 21) + 76 * (((10 : ℤ) : ZMod 109) + ((-2 : ℤ) : ZMod 109) * 21)) = 95 := by
    decide
  rw [hx] at h; exact h

lemma g_B' : IsG (((15 : ℕ) : ℂ) * (E (2 * aB))⁻¹) 54 := by
  have e : ((15 : ℕ) : ℂ) * (E (2 * aB))⁻¹ =
      ((((-5 : ℤ) : ℝ) + ((-4 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((-10 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_inv, cos_2B, sin_2B]; push_cast; ring
  rw [e]
  have h := isG_mk (-5) (-4) (-10) 2
  have hx : ((((-5 : ℤ) : ZMod 109) + ((-4 : ℤ) : ZMod 109) * 21) + 76 * (((-10 : ℤ) : ZMod 109) + ((2 : ℤ) : ZMod 109) * 21)) = 54 := by
    decide
  rw [hx] at h; exact h

lemma g_Be : IsG (((15 : ℕ) : ℂ) * E (2 * aBe)) 107 := by
  have e : ((15 : ℕ) : ℂ) * E (2 * aBe) =
      ((((-5 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((10 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_eq, cos_2Be, sin_2Be]; push_cast; ring
  rw [e]
  have h := isG_mk (-5) 4 10 2
  have hx : ((((-5 : ℤ) : ZMod 109) + ((4 : ℤ) : ZMod 109) * 21) + 76 * (((10 : ℤ) : ZMod 109) + ((2 : ℤ) : ZMod 109) * 21)) = 107 := by
    decide
  rw [hx] at h; exact h

lemma g_Be' : IsG (((15 : ℕ) : ℂ) * (E (2 * aBe))⁻¹) 51 := by
  have e : ((15 : ℕ) : ℂ) * (E (2 * aBe))⁻¹ =
      ((((-5 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * √5 : ℝ) : ℂ) + ((((-10 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * √5 : ℝ) : ℂ) * Complex.I := by
    rw [E_inv, cos_2Be, sin_2Be]; push_cast; ring
  rw [e]
  have h := isG_mk (-5) 4 (-10) (-2)
  have hx : ((((-5 : ℤ) : ZMod 109) + ((4 : ℤ) : ZMod 109) * 21) + 76 * (((-10 : ℤ) : ZMod 109) + ((-2 : ℤ) : ZMod 109) * 21)) = 51 := by
    decide
  rw [hx] at h; exact h

lemma isG_zpow {z : ℂ} {N : ℕ} {x y : ZMod 109} (h1 : IsG ((N : ℂ) * z) x) (h2 : IsG ((N : ℂ) * z⁻¹) y)
    (hx : x ≠ 0) (hy : y ≠ 0) (n : ℤ) :
    ∃ w : ZMod 109, w ≠ 0 ∧ IsG ((N : ℂ) ^ n.natAbs * z ^ n) w := by
  cases n with
  | ofNat k =>
    refine ⟨x ^ k, pow_ne_zero k hx, ?_⟩
    have h := h1.pow k
    rw [mul_pow] at h
    simpa using h
  | negSucc k =>
    refine ⟨y ^ (k + 1), pow_ne_zero _ hy, ?_⟩
    have h := h2.pow (k + 1)
    rw [mul_pow, inv_pow] at h
    rw [zpow_negSucc, Int.natAbs_negSucc]
    exact h

/-- No relation with a positive power of `E(N1)`. -/
lemma no_rel_pos (k : ℕ) (n4 n5 n6 : ℤ) :
    E aN1 ^ (k + 1) * E aA ^ n4 * E (2 * aB) ^ n5 * E (2 * aBe) ^ n6 ≠ 1 := by
  intro h
  obtain ⟨w4, hw4, g4⟩ := isG_zpow g_A g_A' (by decide) (by decide) n4
  obtain ⟨w5, hw5, g5⟩ := isG_zpow g_B g_B' (by decide) (by decide) n5
  obtain ⟨w6, hw6, g6⟩ := isG_zpow g_Be g_Be' (by decide) (by decide) n6
  have gl := (((g_N1.pow (k + 1)).mul g4).mul g5).mul g6
  have gr := (((g_pi.pow (k + 1)).mul (IsG.natCast (5 ^ n4.natAbs))).mul (IsG.natCast (15 ^ n5.natAbs))).mul
    (IsG.natCast (15 ^ n6.natAbs))
  have e : (((17 - 6 * √5 : ℝ) : ℂ) * E aN1) ^ (k + 1) * (((5 : ℕ) : ℂ) ^ n4.natAbs * E aA ^ n4) *
      (((15 : ℕ) : ℂ) ^ n5.natAbs * E (2 * aB) ^ n5) * (((15 : ℕ) : ℂ) ^ n6.natAbs * E (2 * aBe) ^ n6) =
      ((17 - 6 * √5 : ℝ) : ℂ) ^ (k + 1) * ((5 ^ n4.natAbs : ℕ) : ℂ) * ((15 ^ n5.natAbs : ℕ) : ℂ) *
        ((15 ^ n6.natAbs : ℕ) : ℂ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, mul_pow]
    linear_combination (((17 - 6 * √5 : ℝ) : ℂ) ^ (k + 1) * ((5 : ℕ) : ℂ) ^ n4.natAbs *
      ((15 : ℕ) : ℂ) ^ n5.natAbs * ((15 : ℕ) : ℂ) ^ n6.natAbs) * h
  rw [e] at gl
  have h0 := gl.unique gr
  rw [zero_pow (Nat.succ_ne_zero k), zero_mul, zero_mul, zero_mul] at h0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hw4) hw5) hw6 h0

/-- A relation between `E(N1)`, `E(A)`, `E(2B)` and `E(2β)` has power 0 on `E(N1)`. -/
lemma no_rel {n1 n4 n5 n6 : ℤ} (h : E aN1 ^ n1 * E aA ^ n4 * E (2 * aB) ^ n5 * E (2 * aBe) ^ n6 = 1) :
    n1 = 0 := by
  rcases lt_trichotomy n1 0 with hlt | h0 | hgt
  · exfalso
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n1 - 1 by omega)
    have hk' : -n1 = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    have h' : E aN1 ^ (-n1) * E aA ^ (-n4) * E (2 * aB) ^ (-n5) * E (2 * aBe) ^ (-n6) = 1 := by
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_neg, ← mul_inv, ← mul_inv, ← mul_inv, h, inv_one]
    rw [hk', zpow_natCast] at h'
    exact no_rel_pos k _ _ _ h'
  · exact h0
  · exfalso
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n1 - 1 by omega)
    have hk' : n1 = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hk', zpow_natCast] at h
    exact no_rel_pos k _ _ _ h

/-! ### The theorem -/

lemma int_of_den (x : ℚ) (M : ℕ) (h : x.den ∣ M) : ∃ m : ℤ, (M : ℚ) * x = m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * x.num, ?_⟩
  push_cast
  rw [mul_comm (x.den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]

lemma zpow_sq' (z : ℂ) (m : ℤ) : (z ^ m) ^ 2 = z ^ (m * 2) := by
  rw [zpow_mul]; exact (zpow_ofNat _ 2).symm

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
  rw [ratPi, Submodule.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  rw [Rat.smul_def] at hq
  change (q : ℝ) * π = (a : ℝ) * aN1 + b * aN2 + c * aT + d * aA + e * aB + f * aBe at hq
  set D : ℕ := a.den * b.den * c.den * d.den * e.den * f.den * q.den with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  obtain ⟨ma, ha⟩ := int_of_den a D ⟨b.den * c.den * d.den * e.den * f.den * q.den, by rw [hD]; ring⟩
  obtain ⟨mb, hb⟩ := int_of_den b D ⟨a.den * c.den * d.den * e.den * f.den * q.den, by rw [hD]; ring⟩
  obtain ⟨mc, hc⟩ := int_of_den c D ⟨a.den * b.den * d.den * e.den * f.den * q.den, by rw [hD]; ring⟩
  obtain ⟨md, hd⟩ := int_of_den d D ⟨a.den * b.den * c.den * e.den * f.den * q.den, by rw [hD]; ring⟩
  obtain ⟨me, he⟩ := int_of_den e D ⟨a.den * b.den * c.den * d.den * f.den * q.den, by rw [hD]; ring⟩
  obtain ⟨mf, hf⟩ := int_of_den f D ⟨a.den * b.den * c.den * d.den * e.den * q.den, by rw [hD]; ring⟩
  obtain ⟨mq, hmq⟩ := int_of_den q D ⟨a.den * b.den * c.den * d.den * e.den * f.den, by rw [hD]; ring⟩
  have ha' : (D : ℝ) * a = ma := by exact_mod_cast ha
  have hb' : (D : ℝ) * b = mb := by exact_mod_cast hb
  have hc' : (D : ℝ) * c = mc := by exact_mod_cast hc
  have hd' : (D : ℝ) * d = md := by exact_mod_cast hd
  have he' : (D : ℝ) * e = me := by exact_mod_cast he
  have hf' : (D : ℝ) * f = mf := by exact_mod_cast hf
  have hq' : (D : ℝ) * q = mq := by exact_mod_cast hmq
  have rel : ((2 * ma : ℤ) : ℝ) * aN1 + ((mb : ℤ) : ℝ) * (2 * aN2) + ((2 * mc : ℤ) : ℝ) * aT +
      ((2 * md : ℤ) : ℝ) * aA + ((me : ℤ) : ℝ) * (2 * aB) + ((mf : ℤ) : ℝ) * (2 * aBe) =
      ((mq : ℤ) : ℝ) * (2 * π) := by
    push_cast
    rw [← ha', ← hb', ← hc', ← hd', ← he', ← hf', ← hq']
    linear_combination (-(2 * (D : ℝ))) * hq
  have hexp : E aN1 ^ (2 * ma) * E (2 * aN2) ^ mb * E aT ^ (2 * mc) * E aA ^ (2 * md) * E (2 * aB) ^ me *
      E (2 * aBe) ^ mf = 1 := by
    have h1 : E (((mq : ℤ) : ℝ) * (2 * π)) = 1 := by
      rw [E, Complex.exp_eq_one_iff]; exact ⟨mq, by push_cast; ring⟩
    rw [← rel, E_add, E_add, E_add, E_add, E_add, E_int, E_int, E_int, E_int, E_int, E_int] at h1
    exact h1
  have hXYZ : (E aN1 ^ (2 * ma) * E aA ^ (2 * md) * E (2 * aB) ^ me * E (2 * aBe) ^ mf) * E (2 * aN2) ^ mb *
      E aT ^ (2 * mc) = 1 := by
    rw [← hexp]; ring
  have nE : ∀ (θ : ℝ) (n : ℤ), ‖E θ ^ n‖ = 1 := fun θ n => by rw [norm_zpow, E_norm, one_zpow]
  have hX : InS 1 (E aN1 ^ (2 * ma) * E aA ^ (2 * md) * E (2 * aB) ^ me * E (2 * aBe) ^ mf) :=
    (((inS_N1.zpow q5_one_sq (E_norm _) _).mul q5_one_sq (inS_A.zpow q5_one_sq (E_norm _) _)).mul q5_one_sq
      (inS_B.zpow q5_one_sq (E_norm _) _)).mul q5_one_sq (inS_Be.zpow q5_one_sq (E_norm _) _)
  have nX : ‖E aN1 ^ (2 * ma) * E aA ^ (2 * md) * E (2 * aB) ^ me * E (2 * aBe) ^ mf‖ = 1 := by
    rw [norm_mul, norm_mul, norm_mul, nE, nE, nE, nE]; norm_num
  obtain ⟨hYim, hZim⟩ := core hX (inS_N2.zpow q5_three (E_norm _) mb) (inS_T.zpow q5_two (E_norm _) (2 * mc))
    nX (nE _ _) hXYZ
  -- the power of `E(2 N2)` is ±1, so it is the power 0
  have hY2 := real_unit_sq hYim (nE _ _)
  have hmb : mb = 0 := by
    have h1 : E aN2 ^ (4 * mb) = 1 := by
      rw [← E_int]
      have e1 : ((4 * mb : ℤ) : ℝ) * aN2 = ((mb * 2 : ℤ) : ℝ) * (2 * aN2) := by push_cast; ring
      rw [e1, E_int, ← zpow_sq']; exact hY2
    have h2 := E_zpow_eq_one hex_not_ratPi h1
    omega
  have hb0 : b = 0 := by
    rw [hmb] at hb
    rcases mul_eq_zero.1 (by exact_mod_cast hb : (D : ℚ) * b = 0) with h1 | h1
    · exact absurd h1 hDq
    · exact h1
  -- then the power of `E(T)` is ±1, and so is the rest
  have hY1 : E (2 * aN2) ^ mb = 1 := by rw [hmb, zpow_zero]
  have hZ2 := real_unit_sq (hZim hY1) (nE _ _)
  rw [hY1, mul_one] at hXYZ
  have hX2 : (E aN1 ^ (2 * ma) * E aA ^ (2 * md) * E (2 * aB) ^ me * E (2 * aBe) ^ mf) ^ 2 = 1 := by
    have h1 := congrArg (fun z : ℂ => z ^ 2) hXYZ
    simp only [mul_pow, hZ2, mul_one, one_pow] at h1
    rw [mul_pow, mul_pow, mul_pow]; exact h1
  rw [mul_pow, mul_pow, mul_pow, zpow_sq', zpow_sq', zpow_sq', zpow_sq'] at hX2
  have hma := no_rel hX2
  have hma0 : ma = 0 := by omega
  have ha0 : a = 0 := by
    rw [hma0] at ha
    rcases mul_eq_zero.1 (by exact_mod_cast ha : (D : ℚ) * a = 0) with h1 | h1
    · exact absurd h1 hDq
    · exact h1
  exact ⟨ha0, hb0⟩

/-! ### The pentagon-edge angle of the cut OG -/

/-- The triangle–pentagon angle of the cut OG. -/
noncomputable def aTP : ℝ := Real.arccos (-cTP)

lemma tp_sq : cTP ^ 2 = (445 + 16 * √5) / 545 := by
  rw [cTP, Real.sq_sqrt (by positivity)]

lemma cos_2TP : Real.cos (2 * aTP) = (345 + 32 * √5) / 545 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hc : Real.cos aTP = -cTP := by
    unfold aTP
    apply Real.cos_arccos
    · rw [neg_le_neg_iff]; unfold cTP
      exact Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)
    · have : (0 : ℝ) ≤ cTP := Real.sqrt_nonneg _
      linarith
  rw [Real.cos_two_mul, hc, neg_sq, tp_sq]; ring

lemma sin_2TP : Real.sin (2 * aTP) = (60 - 184 * √5) / 545 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hc0 : 0 ≤ cTP := Real.sqrt_nonneg _
  have hc : Real.cos aTP = -cTP := by
    unfold aTP
    apply Real.cos_arccos
    · rw [neg_le_neg_iff]; unfold cTP
      exact Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)
    · linarith
  have hs : Real.sin aTP = √(1 - cTP ^ 2) := by
    unfold aTP; rw [Real.sin_arccos, neg_sq]
  have hprod : cTP * √(1 - cTP ^ 2) = (92 * √5 - 30) / 545 := by
    have h1 : cTP * √(1 - cTP ^ 2) = √(cTP ^ 2 * (1 - cTP ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]
    rw [h1, tp_sq]
    apply sqrt_of_sq (by apply div_nonneg _ (by norm_num); linarith)
    linear_combination (-(8720 / 297025 : ℝ)) * s5
  rw [Real.sin_two_mul, hs, hc]
  linear_combination (-2 : ℝ) * hprod

/-- `2 · arccos(-cTP) + arccos(1/√5) + arccos(-cKK)` is an odd multiple of π. -/
lemma tp_relation : ∃ k : ℤ, 2 * aTP + aA + aN1 = π + k * (2 * π) := by
  have h1 : E aA * E aN1 = -(E (2 * aTP))⁻¹ := by
    rw [E_inv, E_eq, E_eq, cos_A, sin_A, cos_N1, sin_N1, cos_2TP, sin_2TP, cKK]
    push_cast
    linear_combination (-69 / 545 + 12 / 545 * Complex.I) * s5c +
      (((√5 : ℝ) : ℂ) * (-48 / 545) + ((√5 : ℝ) : ℂ) ^ 2 * (12 / 109)) * Complex.I_mul_I
  have hne : E (2 * aTP) ≠ 0 := by
    intro h0
    have := E_norm (2 * aTP)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h2 : E (2 * aTP + aA + aN1 - π) = 1 := by
    have hpi : E (-π) = -1 := by
      rw [E]; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [sub_eq_add_neg, E_add, E_add, E_add, hpi, mul_assoc (E (2 * aTP)), h1]
    field_simp
  rw [E, Complex.exp_eq_one_iff] at h2
  obtain ⟨k, hk⟩ := h2
  refine ⟨k, ?_⟩
  have h3 := congrArg Complex.im hk
  simp at h3
  linarith

/-- **The pentagon-edge angle of the cut OG is independent of π, of the tetrahedron's and the dodecahedron's angles and of the golden
angles.** If `a · arccos(-cTP) + c · arccos(1/3) + d · arccos(1/√5) + e · arccos((3 - √5)/√(3(10 - 2√5)))
+ f · arccos((τ + 1)/(√3 √(τ + 2)))` is a rational multiple of π, then `a = 0`. -/
theorem cutOG_pentagon_angle_independent (a c d e f : ℚ)
    (h : (a : ℝ) * Real.arccos (-cTP) + c * Real.arccos (1 / 3) +
      d * Real.arccos (1 / √5) + e * Real.arccos ((3 - √5) / √(3 * (10 - 2 * √5))) +
      f * Real.arccos (((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2))) ∈ ratPi) :
    a = 0 := by
  obtain ⟨k, hk⟩ := tp_relation
  change (a : ℝ) * aTP + c * aT + d * aA + e * aB + f * aBe ∈ ratPi at h
  have hpi : ((a / 2 * (2 * k + 1) : ℚ) : ℝ) * π ∈ ratPi := by
    rw [ratPi, Submodule.mem_span_singleton]
    exact ⟨a / 2 * (2 * k + 1), by rw [Rat.smul_def]⟩
  have h2 := ratPi.sub_mem h hpi
  have e2 : (a : ℝ) * aTP + c * aT + d * aA + e * aB + f * aBe - ((a / 2 * (2 * k + 1) : ℚ) : ℝ) * π =
      ((-a / 2 : ℚ) : ℝ) * Real.arccos (-cKK) + ((0 : ℚ) : ℝ) * Real.arccos (-cHex) + c * Real.arccos (1 / 3) +
      ((d - a / 2 : ℚ) : ℝ) * Real.arccos (1 / √5) + e * Real.arccos ((3 - √5) / √(3 * (10 - 2 * √5))) +
      f * Real.arccos (((1 + √5) / 2 + 1) / (√3 * √((1 + √5) / 2 + 2))) := by
    change _ = ((-a / 2 : ℚ) : ℝ) * aN1 + ((0 : ℚ) : ℝ) * aN2 + c * aT + ((d - a / 2 : ℚ) : ℝ) * aA + e * aB + f * aBe
    push_cast
    linear_combination ((a : ℝ) / 2) * hk
  rw [e2] at h2
  have h3 := (og_angles_independent _ _ _ _ _ _ h2).1
  linarith

end PacketsGen
