module

public import Packets.Vol.VolTet

@[expose] public section

/-!
# The volume of a convex solid from its face fans

A convex solid `{x | aⱼ · x ≤ bⱼ}` (`bⱼ > 0`, so the origin is inside) with the corners `vⱼ,₀, …, vⱼ,ₘ₋₁` of each face in
cyclic order is the union of the fan tetrahedra `0, vⱼ,₀, vⱼ,ₖ, vⱼ,ₖ₊₁` (`1 ≤ k ≤ m − 2`), which meet only in planes; so its
volume is the sum of `det(vⱼ,₀, vⱼ,ₖ, vⱼ,ₖ₊₁) / 6` (`volume_polyP`). The certificate `FanCert` is a list of incidences and
signs, each checked exactly:

* the corners of each face lie on its plane and in the solid;
* for each edge `vₖ vₖ₊₁` of face `j`, the cross product `vₖ × vₖ₊₁` is a positive multiple of `bᵢ aⱼ − bⱼ aᵢ` for some face
  `i` (the edge plane through the origin separates face `j`'s cone from face `i`'s);
* each fan triangle is positively oriented, the fan is convex (`det(v₀, vᵢ, vₗ) ≥ 0` for `i < l`), distinct faces have
  distinct planes.

Cover: a point of the solid lies in the cone of a face `j` maximising `aⱼ · x / bⱼ`; there it is on the inner side of every
edge plane, and the signs of `det(v₀, vₖ, x)` change from `≥ 0` (`k = 1`) to `≤ 0` (`k = m − 1`), which picks its fan
tetrahedron (barycentric coordinates by Cramer's rule). Disjointness: two tetrahedra of different faces are separated by the
plane `(bⱼ' aⱼ − bⱼ aⱼ') · x = 0`, two of one face by the plane through `0, v₀, vₖ₊₁`; planes have volume zero.

Copied from the Lean development of DICTO's paper *The DICTO Hecatogdoecontahedron* (paper #34a), the proofs
unchanged. With Claude (Anthropic).
-/

namespace DictoNesting

open MeasureTheory Set

/-- Dot product on `Fin 3 → ℝ`. -/
def dot3 (p q : Fin 3 → ℝ) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- Cross product on `Fin 3 → ℝ`. -/
def cross3 (p q : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

lemma trip_eq_dot (p q r : Fin 3 → ℝ) : trip p q r = dot3 r (cross3 p q) := by simp [trip, dot3, cross3]; ring
lemma trip_eq_dot' (p q r : Fin 3 → ℝ) : trip p q r = dot3 p (cross3 q r) := by simp [trip, dot3, cross3]; ring
lemma trip_swap23 (p q r : Fin 3 → ℝ) : trip p q r = -trip p r q := by simp [trip]; ring
lemma trip_swap12 (p q r : Fin 3 → ℝ) : trip p q r = -trip q p r := by simp [trip]; ring

lemma trip_comb3 (p q u w z : Fin 3 → ℝ) (α β γ : ℝ) :
    trip p q (α • u + β • w + γ • z) = α * trip p q u + β * trip p q w + γ * trip p q z := by
  simp [trip]; ring

lemma dot_cross_eq_trip (p q x : Fin 3 → ℝ) : dot3 (cross3 p q) x = trip p q x := by
  simp [trip, dot3, cross3]; ring

lemma trip_self1 (p q : Fin 3 → ℝ) : trip p q p = 0 := by simp [trip]; ring
lemma trip_self2 (p q : Fin 3 → ℝ) : trip p q q = 0 := by simp [trip]; ring

lemma dot3_comb3 (c u w z : Fin 3 → ℝ) (α β γ : ℝ) :
    dot3 c (α • u + β • w + γ • z) = α * dot3 c u + β * dot3 c w + γ * dot3 c z := by
  simp [dot3]; ring

lemma dot3_sub_smul (x u w : Fin 3 → ℝ) (μ s t : ℝ) :
    dot3 x (μ • (s • u - t • w)) = μ * (s * dot3 u x - t * dot3 w x) := by
  simp [dot3]; ring

lemma cramer (p q r x : Fin 3 → ℝ) :
    trip p q r • x = trip x q r • p + trip p x r • q + trip p q x • r := by
  funext i; fin_cases i <;> simp [trip] <;> ring

/-- The solid of the face planes. -/
def polyP {nF : ℕ} (a : Fin nF → Fin 3 → ℝ) (b : Fin nF → ℝ) : Set (Fin 3 → ℝ) := {x | ∀ j, dot3 (a j) x ≤ b j}

/-- The fan certificate (see the module docstring). -/
structure FanCert {nF : ℕ} (a : Fin nF → Fin 3 → ℝ) (b : Fin nF → ℝ) (m : Fin nF → ℕ)
    (v : Fin nF → ℕ → Fin 3 → ℝ) : Prop where
  nF_pos : 0 < nF
  b_pos : ∀ j, 0 < b j
  m_ge : ∀ j, 3 ≤ m j
  cyc : ∀ j, v j (m j) = v j 0
  on_face : ∀ j, ∀ k < m j, dot3 (a j) (v j k) = b j
  in_poly : ∀ j, ∀ k < m j, ∀ i, dot3 (a i) (v j k) ≤ b i
  edge : ∀ j, ∀ k < m j, ∃ (i : Fin nF) (μ : ℝ), 0 < μ ∧ cross3 (v j k) (v j (k + 1)) = μ • (b i • a j - b j • a i)
  tri_pos : ∀ j, ∀ k, 1 ≤ k → k + 1 < m j → 0 < trip (v j 0) (v j k) (v j (k + 1))
  order : ∀ j, ∀ i l, 1 ≤ i → i < l → l < m j → 0 ≤ trip (v j 0) (v j i) (v j l)
  distinct : ∀ j j', j ≠ j' → b j' • a j - b j • a j' ≠ 0

variable {nF : ℕ} {a : Fin nF → Fin 3 → ℝ} {b : Fin nF → ℝ} {m : Fin nF → ℕ} {v : Fin nF → ℕ → Fin 3 → ℝ}

/-- The fan tetrahedra, indexed by face and fan step. -/
def fanIdx (m : Fin nF → ℕ) : Finset (Σ _ : Fin nF, ℕ) := Finset.univ.sigma fun j => Finset.Ico 1 (m j - 1)

def fanTet (v : Fin nF → ℕ → Fin 3 → ℝ) (t : Σ _ : Fin nF, ℕ) : Set (Fin 3 → ℝ) :=
  tetP (v t.1 0) (v t.1 t.2) (v t.1 (t.2 + 1))

lemma mem_fanIdx {t : Σ _ : Fin nF, ℕ} : t ∈ fanIdx m ↔ 1 ≤ t.2 ∧ t.2 + 2 ≤ m t.1 := by
  simp only [fanIdx, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and]; omega

/-- Each fan tetrahedron lies in the solid. -/
lemma fanTet_sub (hc : FanCert a b m v) {t : Σ _ : Fin nF, ℕ} (ht : t ∈ fanIdx m) : fanTet v t ⊆ polyP a b := by
  obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
  rintro x ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ i
  rw [dot3_comb3]
  have e0 := hc.in_poly t.1 0 (by omega) i
  have e1 := hc.in_poly t.1 t.2 (by omega) i
  have e2 := hc.in_poly t.1 (t.2 + 1) (by omega) i
  have hb := hc.b_pos i
  nlinarith [mul_le_mul_of_nonneg_left e0 hα, mul_le_mul_of_nonneg_left e1 hβ, mul_le_mul_of_nonneg_left e2 hγ]

/-- Inside the cone of a face maximising `aⱼ · x / bⱼ`, a point is on the inner side of every edge plane of that face. -/
lemma edge_side (hc : FanCert a b m v) {x : Fin 3 → ℝ} {j : Fin nF}
    (hj : ∀ i, dot3 (a i) x / b i ≤ dot3 (a j) x / b j) {k : ℕ} (hk : k < m j) :
    0 ≤ dot3 x (cross3 (v j k) (v j (k + 1))) := by
  obtain ⟨i, μ, hμ, he⟩ := hc.edge j k hk
  rw [he, dot3_sub_smul]
  have hbi := hc.b_pos i; have hbj := hc.b_pos j
  have h := hj i
  rw [div_le_div_iff₀ hbi hbj] at h
  exact mul_nonneg hμ.le (by linarith)

/-- **Cover**: every point of the solid lies in a fan tetrahedron. -/
lemma polyP_sub (hc : FanCert a b m v) : polyP a b ⊆ ⋃ t ∈ fanIdx m, fanTet v t := by
  intro x hx
  have : Nonempty (Fin nF) := ⟨⟨0, hc.nF_pos⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => dot3 (a i) x / b i) Finset.univ_nonempty
  have hj' : ∀ i, dot3 (a i) x / b i ≤ dot3 (a j) x / b j := fun i => hj i (Finset.mem_univ _)
  have hm := hc.m_ge j
  set σ : ℕ → ℝ := fun k => trip (v j 0) (v j k) x
  have hσ1 : 0 ≤ σ 1 := by
    simp only [σ]; rw [trip_eq_dot]; have := edge_side hc hj' (k := 0) (by omega); simpa using this
  have hσm : σ (m j - 1) ≤ 0 := by
    simp only [σ]
    have := edge_side hc hj' (k := m j - 1) (by omega)
    rw [show m j - 1 + 1 = m j by omega, hc.cyc] at this
    rw [trip_swap12, trip_eq_dot]; linarith
  have hex : ∃ k, 1 ≤ k ∧ k + 2 ≤ m j ∧ σ (k + 1) ≤ 0 :=
    ⟨m j - 2, by omega, by omega, by rw [show m j - 2 + 1 = m j - 1 by omega]; exact hσm⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  have hk0 : 0 ≤ σ k := by
    by_cases h1 : k = 1
    · rw [h1]; exact hσ1
    · by_contra hneg
      push Not at hneg
      have := Nat.find_min hex (m := k - 1) (by omega)
      exact this ⟨by omega, by omega, by rw [show k - 1 + 1 = k by omega]; exact hneg.le⟩
  have hD := hc.tri_pos j k hk1 (by omega)
  set D := trip (v j 0) (v j k) (v j (k + 1))
  have hα : 0 ≤ trip x (v j k) (v j (k + 1)) := by rw [trip_eq_dot']; exact edge_side hc hj' (by omega)
  have hβ : 0 ≤ trip (v j 0) x (v j (k + 1)) := by rw [trip_swap23]; simp only [σ] at hk3; linarith
  have hcr := cramer (v j 0) (v j k) (v j (k + 1)) x
  have hx' : x = (trip x (v j k) (v j (k + 1)) / D) • v j 0 + (trip (v j 0) x (v j (k + 1)) / D) • v j k +
      (σ k / D) • v j (k + 1) := by
    funext i
    have := congrFun hcr i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith
  refine Set.mem_biUnion (x := ⟨j, k⟩) (mem_fanIdx.2 ⟨hk1, hk2⟩) ?_
  refine ⟨_, _, _, div_nonneg hα hD.le, div_nonneg hβ hD.le, div_nonneg hk0 hD.le, ?_, hx'⟩
  have hsum := hx j
  rw [hx', dot3_comb3, hc.on_face j 0 (by omega), hc.on_face j k (by omega), hc.on_face j (k + 1) (by omega)] at hsum
  have hb := hc.b_pos j
  have : (trip x (v j k) (v j (k + 1)) / D + trip (v j 0) x (v j (k + 1)) / D + σ k / D) * b j ≤ 1 * b j := by
    linarith
  exact le_of_mul_le_mul_right this hb

/-- A plane through the origin has volume zero. -/
lemma plane_null {n : Fin 3 → ℝ} (hn : n ≠ 0) : volume {x : Fin 3 → ℝ | dot3 n x = 0} = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := dot3 n, map_add' := fun x y => by simp [dot3]; ring, map_smul' := fun c x => by simp [dot3]; ring }
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : n ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, dot3] at this
    apply hn; funext i
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    fin_cases i <;> simp [h0, h1, h2]
  have e : {x : Fin 3 → ℝ | dot3 n x = 0} = (LinearMap.ker f : Set (Fin 3 → ℝ)) :=
    Set.ext fun x => (LinearMap.mem_ker (f := f)).symm
  rw [e]
  exact Measure.addHaar_submodule volume _ hker

/-- Two fan tetrahedra of one face (`k < k'`) meet in the plane through `0, v₀, vₖ₊₁`. -/
lemma same_face_null (hc : FanCert a b m v) (j : Fin nF) {k k' : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m j)
    (hk2' : k' + 2 ≤ m j) (hlt : k < k') : volume (fanTet v ⟨j, k⟩ ∩ fanTet v ⟨j, k'⟩) = 0 := by
  have hD := hc.tri_pos j k hk1 (by omega)
  have hn : cross3 (v j 0) (v j (k + 1)) ≠ 0 := by
    intro h0
    have : trip (v j 0) (v j k) (v j (k + 1)) = 0 := by
      rw [trip_swap23, trip_eq_dot, h0]; simp [dot3]
    linarith
  refine measure_mono_null (fun x hx => ?_) (plane_null hn)
  obtain ⟨hx1, hx2⟩ := hx
  simp only [fanTet] at hx1 hx2
  obtain ⟨α, β, γ, hα, hβ, hγ, -, e1⟩ := hx1
  obtain ⟨α', β', γ', hα', hβ', hγ', -, e2⟩ := hx2
  have o1 : 0 ≤ trip (v j 0) (v j (k + 1)) (v j k') := by
    rcases (show k + 1 = k' ∨ k + 1 < k' by omega) with h | h
    · rw [h, trip_self2]
    · exact hc.order j _ _ (by omega) h (by omega)
  have o2 := hc.order j (k + 1) (k' + 1) (by omega) (by omega) (by omega)
  have s1 : trip (v j 0) (v j (k + 1)) x = -β * trip (v j 0) (v j k) (v j (k + 1)) := by
    rw [e1, trip_comb3, trip_self1, trip_self2, trip_swap23 (v j 0) (v j (k + 1)) (v j k)]; ring
  have s2 : trip (v j 0) (v j (k + 1)) x =
      β' * trip (v j 0) (v j (k + 1)) (v j k') + γ' * trip (v j 0) (v j (k + 1)) (v j (k' + 1)) := by
    rw [e2, trip_comb3, trip_self1]; ring
  show dot3 (cross3 (v j 0) (v j (k + 1))) x = 0
  rw [dot_cross_eq_trip]
  have := mul_nonneg hβ' o1; have := mul_nonneg hγ' o2; have := mul_nonneg hβ hD.le
  linarith

/-- **Disjointness**: two different fan tetrahedra meet in a set of volume zero. -/
lemma fanTet_aedisj (hc : FanCert a b m v) {t t' : Σ _ : Fin nF, ℕ} (ht : t ∈ fanIdx m) (ht' : t' ∈ fanIdx m)
    (hne : t ≠ t') : volume (fanTet v t ∩ fanTet v t') = 0 := by
  obtain ⟨j, k⟩ := t; obtain ⟨j', k'⟩ := t'
  obtain ⟨hk1, hk2⟩ := mem_fanIdx.1 ht; obtain ⟨hk1', hk2'⟩ := mem_fanIdx.1 ht'
  simp only at hk1 hk2 hk1' hk2'
  by_cases hj : j = j'
  · subst hj
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
    · exact same_face_null hc j hk1 hk2 hk2' hlt
    · rw [Set.inter_comm]; exact same_face_null hc j hk1' hk2' hk2 hlt
  · refine measure_mono_null (fun x hx => ?_) (plane_null (hc.distinct j j' hj))
    obtain ⟨hx1, hx2⟩ := hx
    simp only [fanTet] at hx1 hx2
    obtain ⟨α, β, γ, hα, hβ, hγ, -, e1⟩ := hx1
    obtain ⟨α', β', γ', hα', hβ', hγ', -, e2⟩ := hx2
    have hb := hc.b_pos j; have hb' := hc.b_pos j'
    have side : ∀ (u : Fin 3 → ℝ), dot3 (b j' • a j - b j • a j') u = b j' * dot3 (a j) u - b j * dot3 (a j') u :=
      fun u => by simp [dot3]; ring
    have p1 : 0 ≤ dot3 (b j' • a j - b j • a j') x := by
      rw [e1, dot3_comb3, side, side, side, hc.on_face j 0 (by omega), hc.on_face j k (by omega),
        hc.on_face j (k + 1) (by omega)]
      have := hc.in_poly j 0 (by omega) j'; have := hc.in_poly j k (by omega) j'
      have := hc.in_poly j (k + 1) (by omega) j'
      nlinarith [mul_nonneg hα hb.le, mul_nonneg hβ hb.le, mul_nonneg hγ hb.le]
    have p2 : dot3 (b j' • a j - b j • a j') x ≤ 0 := by
      rw [e2, dot3_comb3, side, side, side, hc.on_face j' 0 (by omega), hc.on_face j' k' (by omega),
        hc.on_face j' (k' + 1) (by omega)]
      have := hc.in_poly j' 0 (by omega) j; have := hc.in_poly j' k' (by omega) j
      have := hc.in_poly j' (k' + 1) (by omega) j
      nlinarith [mul_nonneg hα' hb'.le, mul_nonneg hβ' hb'.le, mul_nonneg hγ' hb'.le]
    show dot3 (b j' • a j - b j • a j') x = 0
    linarith

/-- **Inclusion from corners**: a fan-certified solid whose corners satisfy the planes of another solid round the origin
(`b' > 0`) lies inside it. -/
lemma polyP_subset_of_corners {nF' : ℕ} {a' : Fin nF' → Fin 3 → ℝ} {b' : Fin nF' → ℝ} (hc : FanCert a b m v)
    (hb' : ∀ i, 0 < b' i) (hv : ∀ j, ∀ k < m j, ∀ i, dot3 (a' i) (v j k) ≤ b' i) : polyP a b ⊆ polyP a' b' := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (polyP_sub hc hx)
  obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hxt
  intro i
  rw [dot3_comb3]
  have e0 := hv t.1 0 (by omega) i
  have e1 := hv t.1 t.2 (by omega) i
  have e2 := hv t.1 (t.2 + 1) (by omega) i
  have hb := hb' i
  nlinarith [mul_le_mul_of_nonneg_left e0 hα, mul_le_mul_of_nonneg_left e1 hβ, mul_le_mul_of_nonneg_left e2 hγ]

/-- **The volume of a convex solid is the sum over its face fans of `det / 6`.** -/
theorem volume_polyP (hc : FanCert a b m v) :
    volume (polyP a b) = ∑ j, ∑ k ∈ Finset.Ico 1 (m j - 1),
      ENNReal.ofReal (trip (v j 0) (v j k) (v j (k + 1)) / 6) := by
  have hU : polyP a b = ⋃ t ∈ fanIdx m, fanTet v t :=
    Set.Subset.antisymm (polyP_sub hc) (Set.iUnion₂_subset fun t ht => fanTet_sub hc ht)
  rw [hU, measure_biUnion_finset₀]
  · rw [fanIdx, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [fanTet, volume_tetP, abs_of_pos (hc.tri_pos j k hk.1 (by omega))]
  · intro t ht t' ht' hne
    exact fanTet_aedisj hc ht ht' hne
  · intro t _
    exact (tetP_compact _ _ _).isClosed.measurableSet.nullMeasurableSet

end DictoNesting
