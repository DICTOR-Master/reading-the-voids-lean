/-
Lean companion of DICTO's paper "Reading the Voids", **Theorem 1, the edges: the OG and the cut OG share their 120
hexagon-rim edges, and the obstruction lives only on the edges.**

An edge of a set `P` is an exposed segment: a segment `[p, q]`, `p ≠ q`, on which some linear function takes its
maximum over `P` and nowhere else in `P` (`IsExposed`, Mathlib). `edgeSet P` is the union of the edges of `P`.
* `shared_rim_edges`: at the paper's scale (`ogSet` shrunk by 342, `cutOGSet` by 18) there are 120 different segments,
  each of length √3(√5 - 1)/9, each an edge of the OG and an edge of the cut OG, and at every point inside each of them
  both solids have the hexagon-rim angle class `arccos(-cHex)`.
* `rim_edges_all`: at the paper's scale the edges of the OG of dihedral angle `arccos(-cHex)` (`edgesAtAngle`: the real
  angle `wedgeAngle` around the edge) are the edges of the cut OG of that angle, and there are 120 of them.
* `og_obstruction_on_edges`, `cutOG_obstruction_on_edges`: every point where the solid's angle class is not zero lies on
  an edge; `og_dehn_on_edges`, `cutOG_dehn_on_edges`: the Dehn invariant is the same sum taken over the points of the
  edges only.
The general part (`IsEdgeData.smul`, `IsEdgeData.isExposed`, `IsEdgeData.mem_edge_of_edgeAngle_ne_zero`,
`IsEdgeData.segment_inj`) holds for every solid with edge data; the solids' part is checked on the integer codes by
`decide +kernel`: the only corners on both faces of an edge are its two ends (`og_ends2`, `cog_ends2`), every corner
ends an edge (`og_corner_edge`, `cog_corner_edge`), the OG's rim edges `rimOG i` and the cut OG's `rimCOG i` have the
same ends at the common scale (OG codes = 19 × cut OG codes, `rim_same`), and every rim edge of each solid is listed
(`rim_all`, `rimc_all`). The two index lists were read off the
generated edge data (the OG's 120 edges of class 1, the cut OG's 120 edges of class 0, matched by their ends).
For `rim_edges_all`: an exposed segment of a solid with edge data, at whose inner points the directions that stay in
the solid span a line, is the segment of an edge (`IsEdgeData.edgesAtAngle_eq`: a point inside it that is not a corner
lies inside an edge, `IsEdgeData.mem_openSegment_of_finrank`, and an exposed segment through a point inside an edge is
that edge, `IsEdgeData.segment_eq_of_isExposed`); the real angle at an edge is π minus the angle between its two face
normals (the Canon's `wedgeAngle_two_planes`), read from the Gram values as `arccos(-c)` (`angle_of_angOK`); and the
kite–kite and triangle–pentagon angles differ from the hexagon-rim angle (`arccos_cKK_ne`, `arccos_cTP_ne`).
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.OGDehn

@[expose] public section

open scoped RealInnerProductSpace TensorProduct Pointwise
open Set Module MeasureTheory

namespace PacketsGen

open DehnCanon.Library

set_option maxRecDepth 20000

/-! ### Edges of a set -/

/-- **The edges of a set** `P`: the union of its exposed segments, the segments `[p, q]` (`p ≠ q`) on which some linear
function takes its maximum over `P` and nowhere else in `P`. -/
def edgeSet (P : Set R3) : Set R3 := ⋃₀ {S | ∃ p q : R3, p ≠ q ∧ S = segment ℝ p q ∧ IsExposed ℝ P S}

/-- **The edges of `P` at the dihedral angle `α`**: the exposed segments `[p, q]` (`p ≠ q`) of `P` such that at every
point `x` inside the segment the directions that stay in `P` form a wedge around a line (`linSpace (tcone P x)` has
dimension 1) whose angle (`wedgeAngle`, a real number) is `α`. -/
def edgesAtAngle (P : Set R3) (α : ℝ) : Set (Set R3) :=
  {S | ∃ p q : R3, p ≠ q ∧ S = segment ℝ p q ∧ IsExposed ℝ P S ∧ ∀ x ∈ openSegment ℝ p q,
    finrank ℝ (linSpace (tcone P x)) = 1 ∧ wedgeAngle (tcone P x) (linSpace (tcone P x)) = α}

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ ε : Type} {n : ι → E} {b : ι → ℝ} {p : κ → E} {fi fj : ε → ι} {vk vl : ε → κ}

lemma scale_le {c a d : ℝ} (hc : 0 < c) : c⁻¹ * a ≤ d ↔ a ≤ c * d := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  · intro h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-- A solid given by half-spaces, scaled by `c > 0`, is given by the same normals and the offsets times `c`. -/
lemma sol_smul {c : ℝ} (hc : 0 < c) (n : ι → E) (b : ι → ℝ) : c • sol n b = sol n (fun i => c * b i) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ i
    show ⟪n i, c • x⟫ ≤ c * b i
    rw [inner_smul_right]; exact mul_le_mul_of_nonneg_left (hx i) hc.le
  · intro hy
    refine ⟨c⁻¹ • y, fun i => ?_, smul_inv_smul₀ hc.ne' y⟩
    show ⟪n i, c⁻¹ • y⟫ ≤ b i
    have h1 : ⟪n i, y⟫ ≤ c * b i := hy i
    rw [inner_smul_right]; exact (scale_le hc).2 h1

/-- **Edge data of a scaled solid**: the same faces and edges, the offsets and the corners times `c`. -/
lemma _root_.DehnCanon.Library.IsEdgeData.smul (h : IsEdgeData n b p fi fj vk vl) {c : ℝ} (hc : 0 < c) :
    IsEdgeData n (fun i => c * b i) (fun k => c • p k) fi fj vk vl where
  bounded := by rw [← sol_smul hc]; exact h.bounded.smul₀ c
  corner_mem k i := by
    show ⟪n i, c • p k⟫ ≤ c * b i
    rw [inner_smul_right]; exact mul_le_mul_of_nonneg_left (h.corner_mem k i) hc.le
  corner_three k := by
    try dsimp only
    obtain ⟨m₁, m₂, m₃, h12, h13, h23, t1, t2, t3⟩ := h.corner_three k
    exact ⟨m₁, m₂, m₃, h12, h13, h23, by rw [inner_smul_right, t1], by rw [inner_smul_right, t2],
      by rw [inner_smul_right, t3]⟩
  faces_ne := h.faces_ne
  faces_inj := h.faces_inj
  tight e := by
    try dsimp only
    obtain ⟨t1, t2, t3, t4⟩ := h.tight e
    exact ⟨by rw [inner_smul_right, t1], by rw [inner_smul_right, t2], by rw [inner_smul_right, t3],
      by rw [inner_smul_right, t4]⟩
  other e m h1 h2 := by
    rcases h.other e m h1 h2 with h3 | h3
    · left; show ⟪n m, c • p (vk e)⟫ < c * b m
      rw [inner_smul_right]; exact mul_lt_mul_of_pos_left h3 hc
    · right; show ⟪n m, c • p (vl e)⟫ < c * b m
      rw [inner_smul_right]; exact mul_lt_mul_of_pos_left h3 hc
  cover x hx i j hij hi hj := by
    have hi0 : ⟪n i, x⟫ = c * b i := hi
    have hj0 : ⟪n j, x⟫ = c * b j := hj
    have hy : c⁻¹ • x ∈ sol n b := fun m => by
      have h1 : ⟪n m, x⟫ ≤ c * b m := hx m
      show ⟪n m, c⁻¹ • x⟫ ≤ b m
      rw [inner_smul_right]; exact (scale_le hc).2 h1
    have hi' : ⟪n i, c⁻¹ • x⟫ = b i := by
      rw [inner_smul_right, hi0, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have hj' : ⟪n j, c⁻¹ • x⟫ = b j := by
      rw [inner_smul_right, hj0, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have hx' : x = c • (c⁻¹ • x) := (smul_inv_smul₀ hc.ne' x).symm
    rcases h.cover _ hy i j hij hi' hj' with ⟨e, he, α, β, hα, hβ, hab, hseg⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨e, he, α, β, hα, hβ, hab, ?_⟩
      show α • (c • p (vk e)) + β • (c • p (vl e)) = x
      rw [hx', ← hseg, smul_add, smul_comm c α, smul_comm c β]
    · refine Or.inr ⟨k, ?_⟩
      show x = c • p k
      rw [hx', hk]

/-- The points of the closed segment of an edge are points of the solid on both faces of the edge. -/
lemma _root_.DehnCanon.Library.IsEdgeData.seg_tight (h : IsEdgeData n b p fi fj vk vl) (e : ε) {x : E}
    (hx : x ∈ segment ℝ (p (vk e)) (p (vl e))) :
    x ∈ sol n b ∧ ⟪n (fi e), x⟫ = b (fi e) ∧ ⟪n (fj e), x⟫ = b (fj e) := by
  obtain ⟨tik, til, tjk, tjl⟩ := h.tight e
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
  refine ⟨convex_sol n b (h.corner_mem _) (h.corner_mem _) hα hβ hab, ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, inner_smul_right, tik, til]; linear_combination (b (fi e)) * hab
  · rw [inner_add_right, inner_smul_right, inner_smul_right, tjk, tjl]; linear_combination (b (fj e)) * hab

/-- **Each edge is an exposed segment** of the solid, provided the only corners on both of its faces are its two
ends: the linear function `⟪n (fi e) + n (fj e), ·⟫` takes its maximum over the solid exactly on the segment. -/
lemma _root_.DehnCanon.Library.IsEdgeData.isExposed (h : IsEdgeData n b p fi fj vk vl) (e : ε)
    (hk : ∀ k, ⟪n (fi e), p k⟫ = b (fi e) → ⟪n (fj e), p k⟫ = b (fj e) → k = vk e ∨ k = vl e) :
    IsExposed ℝ (sol n b) (segment ℝ (p (vk e)) (p (vl e))) := by
  intro _
  refine ⟨innerSL ℝ (n (fi e) + n (fj e)), ?_⟩
  ext x
  simp only [innerSL_apply_apply, mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hs, hi, hj⟩ := h.seg_tight e hx
    refine ⟨hs, fun y hy => ?_⟩
    have h1 : ⟪n (fi e), y⟫ ≤ b (fi e) := hy (fi e)
    have h2 : ⟪n (fj e), y⟫ ≤ b (fj e) := hy (fj e)
    rw [inner_add_left, inner_add_left, hi, hj]; linarith
  · rintro ⟨hs, hmax⟩
    have h1 := hmax _ (h.corner_mem (vk e))
    obtain ⟨tik, -, tjk, -⟩ := h.tight e
    rw [inner_add_left, inner_add_left, tik, tjk] at h1
    have s1 : ⟪n (fi e), x⟫ ≤ b (fi e) := hs (fi e)
    have s2 : ⟪n (fj e), x⟫ ≤ b (fj e) := hs (fj e)
    have hi : ⟪n (fi e), x⟫ = b (fi e) := le_antisymm s1 (by linarith)
    have hj : ⟪n (fj e), x⟫ = b (fj e) := le_antisymm s2 (by linarith)
    rcases h.cover x hs _ _ (h.faces_ne e) hi hj with ⟨e', he', hseg⟩ | ⟨k, rfl⟩
    · obtain rfl := h.faces_inj e e' he'; exact hseg
    · rcases hk k hi hj with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _

/-- Different edges have different segments. -/
lemma _root_.DehnCanon.Library.IsEdgeData.segment_inj (h : IsEdgeData n b p fi fj vk vl) {e e' : ε}
    (hs : segment ℝ (p (vk e)) (p (vl e)) = segment ℝ (p (vk e')) (p (vl e'))) : e = e' := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ openSegment ℝ (p (vk e)) (p (vl e)) :=
    ⟨_, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hy2 : y ∈ segment ℝ (p (vk e')) (p (vl e')) := by
    rw [← hs]; exact openSegment_subset_segment ℝ _ _ hy
  rw [← h.faceSet_edge e] at hy
  obtain ⟨-, hi, hj⟩ := h.seg_tight e' hy2
  have mi : fi e' ∈ ({fi e, fj e} : Set ι) := by rw [← hy.2]; exact hi
  have mj : fj e' ∈ ({fi e, fj e} : Set ι) := by rw [← hy.2]; exact hj
  rw [mem_insert_iff, mem_singleton_iff] at mi mj
  have hne := h.faces_ne e'
  apply h.faces_inj
  rcases mi with mi | mi <;> rcases mj with mj | mj
  · exact absurd (mi.trans mj.symm) hne
  · rw [mi, mj]
  · rw [mi, mj, Set.pair_comm]
  · exact absurd (mi.trans mj.symm) hne

/-- An open segment `(p, q)`, `p ≠ q`, is not covered by a finite set. -/
lemma exists_openSegment_notMem {p q : E} (hpq : p ≠ q) {S : Set E} (hS : S.Finite) :
    ∃ x ∈ openSegment ℝ p q, x ∉ S := by
  have hinf : (openSegment ℝ p q).Infinite := by
    rw [openSegment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ hpq).injOn (Set.Ioo_infinite zero_lt_one)
  obtain ⟨x, hx, hxS⟩ := (hinf.sdiff hS).nonempty
  exact ⟨x, hx, hxS⟩

/-- If a point inside `[p, q]` attains a bound that holds at `p` and at `q`, then `p` and `q` attain it. -/
lemma eq_of_openSegment_of_le {p q x v : E} {c : ℝ} (hx : x ∈ openSegment ℝ p q) (hp : ⟪v, p⟫ ≤ c)
    (hq : ⟪v, q⟫ ≤ c) (hxc : ⟪v, x⟫ = c) : ⟪v, p⟫ = c ∧ ⟪v, q⟫ = c := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hxc
  have h1 : α * (c - ⟪v, p⟫) + β * (c - ⟪v, q⟫) = 0 := by linear_combination c * hab - hxc
  have h2 : 0 ≤ α * (c - ⟪v, p⟫) := mul_nonneg hα.le (by linarith)
  have h3 : 0 ≤ β * (c - ⟪v, q⟫) := mul_nonneg hβ.le (by linarith)
  have h4 : α * (c - ⟪v, p⟫) = 0 := by linarith
  have h5 : β * (c - ⟪v, q⟫) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h
  · linarith
  rcases mul_eq_zero.1 h5 with h' | h'
  · linarith
  constructor <;> linarith

/-- **An exposed segment through a point inside an edge is that edge**, provided the only corners on both faces of
the edge are its two ends. -/
lemma _root_.DehnCanon.Library.IsEdgeData.segment_eq_of_isExposed (h : IsEdgeData n b p fi fj vk vl) (e : ε)
    (hk : ∀ k, ⟪n (fi e), p k⟫ = b (fi e) → ⟪n (fj e), p k⟫ = b (fj e) → k = vk e ∨ k = vl e)
    {u w x : E} (hS : IsExposed ℝ (sol n b) (segment ℝ u w)) (hx : x ∈ openSegment ℝ u w)
    (hxe : x ∈ openSegment ℝ (p (vk e)) (p (vl e))) :
    segment ℝ u w = segment ℝ (p (vk e)) (p (vl e)) := by
  have hext := hS.isExtreme
  have hxS : x ∈ segment ℝ u w := openSegment_subset_segment ℝ _ _ hx
  have hu : u ∈ sol n b := hext.subset (left_mem_segment ℝ u w)
  have hw : w ∈ sol n b := hext.subset (right_mem_segment ℝ u w)
  have hk1 := hext.left_mem_of_mem_openSegment (h.corner_mem _) (h.corner_mem _) hxS hxe
  have hk2 := hext.right_mem_of_mem_openSegment (h.corner_mem _) (h.corner_mem _) hxS hxe
  obtain ⟨-, hi, hj⟩ := h.seg_tight e (openSegment_subset_segment ℝ _ _ hxe)
  have onEdge : ∀ y ∈ sol n b, ⟪n (fi e), y⟫ = b (fi e) → ⟪n (fj e), y⟫ = b (fj e) →
      y ∈ segment ℝ (p (vk e)) (p (vl e)) := by
    intro y hy yi yj
    rcases h.cover y hy _ _ (h.faces_ne e) yi yj with ⟨e', he', hseg⟩ | ⟨k, rfl⟩
    · obtain rfl := h.faces_inj e e' he'; exact hseg
    · rcases hk k yi yj with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  obtain ⟨ui, wi⟩ := eq_of_openSegment_of_le hx (hu (fi e)) (hw (fi e)) hi
  obtain ⟨uj, wj⟩ := eq_of_openSegment_of_le hx (hu (fj e)) (hw (fj e)) hj
  apply Subset.antisymm
  · exact (convex_segment _ _).segment_subset (onEdge u hu ui uj) (onEdge w hw wi wj)
  · exact (convex_segment u w).segment_subset hk1 hk2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Inside the segment of an edge the angle class is that of the cone of its two faces. -/
lemma _root_.DehnCanon.Library.IsEdgeData.edgeAngle_openSegment [Finite ι] (h : IsEdgeData n b p fi fj vk vl) (e : ε) {x : E}
    (hx : x ∈ openSegment ℝ (p (vk e)) (p (vl e))) :
    edgeAngle (sol n b) x = theta (cone n ({fi e, fj e} : Set ι)) := by
  rw [← h.faceSet_edge e] at hx
  rw [edgeAngle_sol n b hx.1, hx.2]

/-- **Off the edges the angle class is zero**: a point with a nonzero angle class lies on the closed segment of an
edge, provided every corner ends an edge. -/
lemma _root_.DehnCanon.Library.IsEdgeData.mem_edge_of_edgeAngle_ne_zero [Fact (finrank ℝ E = 3)] [Finite ι]
    [Nonempty ι] (h : IsEdgeData n b p fi fj vk vl) (hcov : ∀ k, ∃ e, vk e = k ∨ vl e = k) {x : E}
    (hx : edgeAngle (sol n b) x ≠ 0) : ∃ e, x ∈ segment ℝ (p (vk e)) (p (vl e)) := by
  by_cases hs : x ∈ sol n b
  swap
  · exact absurd (edgeAngle_of_notMem hs) hx
  rw [edgeAngle_sol n b hs] at hx
  have hfin : finrank ℝ (linCone n (act n b x)) = 1 := by
    by_contra hf; apply hx; unfold theta; rw [linSpace_cone, ite_eq_right hf]
  by_cases hA : ∃ e, act n b x = {fi e, fj e}
  · obtain ⟨e, he⟩ := hA
    have hf : x ∈ faceSet n b {fi e, fj e} := ⟨hs, he⟩
    rw [h.faceSet_edge e] at hf
    exact ⟨e, openSegment_subset_segment ℝ _ _ hf⟩
  · push Not at hA
    obtain ⟨k, rfl⟩ := h.faceSet_subset_corners hfin hA ⟨hs, rfl⟩
    obtain ⟨e, he | he⟩ := hcov k
    · exact ⟨e, by rw [← he]; exact left_mem_segment ℝ _ _⟩
    · exact ⟨e, by rw [← he]; exact right_mem_segment ℝ _ _⟩

/-- If the points of nonzero angle class lie in `S`, the Dehn invariant is the same sum over the points of `S`. -/
lemma dehnSet_eq_of_support (P S : Set E) (hS : ∀ x, edgeAngle P x ≠ 0 → x ∈ S) :
    dehnSet P = ∑ᶠ θ : Angle, (μH[1] {x | x ∈ S ∧ edgeAngle P x = θ}).toReal ⊗ₜ[ℚ] θ := by
  unfold dehnSet
  refine finsum_congr fun θ => ?_
  by_cases hθ : θ = 0
  · subst hθ; simp only [TensorProduct.tmul_zero]
  · have hset : {x | edgeAngle P x = θ} = {x | x ∈ S ∧ edgeAngle P x = θ} := by
      ext x; simp only [mem_ofPred_eq]; constructor
      · intro hx; exact ⟨hS x (by rw [hx]; exact hθ), hx⟩
      · exact fun hx => hx.2
    rw [hset]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A point of the solid that is not a corner, at which the directions that stay in the solid span a line, lies
inside an edge. -/
lemma _root_.DehnCanon.Library.IsEdgeData.mem_openSegment_of_finrank [Fact (finrank ℝ E = 3)] [Finite ι]
    [Nonempty ι] (h : IsEdgeData n b p fi fj vk vl) {x : E} (hs : x ∈ sol n b)
    (hfin : finrank ℝ (linSpace (tcone (sol n b) x)) = 1) (hxp : x ∉ Set.range p) :
    ∃ e, x ∈ openSegment ℝ (p (vk e)) (p (vl e)) := by
  rw [tcone_sol n b hs, linSpace_cone] at hfin
  by_cases hA : ∃ e, act n b x = {fi e, fj e}
  · obtain ⟨e, he⟩ := hA
    have hf : x ∈ faceSet n b {fi e, fj e} := ⟨hs, he⟩
    rw [h.faceSet_edge e] at hf
    exact ⟨e, hf⟩
  · push Not at hA
    exact absurd (h.faceSet_subset_corners hfin hA ⟨hs, rfl⟩) hxp

/-- Inside an edge whose two face normals are independent, the directions that stay in the solid form a wedge around
a line, of angle π minus the angle between the two normals. -/
lemma _root_.DehnCanon.Library.IsEdgeData.wedge_openSegment [Fact (finrank ℝ E = 3)] [Finite ι]
    (h : IsEdgeData n b p fi fj vk vl) (e : ε) (hli : LinearIndependent ℝ ![n (fi e), n (fj e)]) {x : E}
    (hx : x ∈ openSegment ℝ (p (vk e)) (p (vl e))) :
    finrank ℝ (linSpace (tcone (sol n b) x)) = 1 ∧
      wedgeAngle (tcone (sol n b) x) (linSpace (tcone (sol n b) x)) =
        Real.pi - InnerProductGeometry.angle (n (fi e)) (n (fj e)) := by
  rw [← h.faceSet_edge e] at hx
  have hc : cone n ({fi e, fj e} : Set ι) = cone ![n (fi e), n (fj e)] Set.univ := by
    ext v; rw [mem_cone_pair]; simp [cone]
  have hl : linCone n ({fi e, fj e} : Set ι) = linCone ![n (fi e), n (fj e)] Set.univ := by
    ext v; rw [mem_linCone_pair, mem_linCone]; simp
  rw [tcone_sol n b hx.1, hx.2, linSpace_cone, hl, hc]
  exact ⟨finrank_linCone_pair hli, wedgeAngle_two_planes _ _ hli⟩

end General

/-! ### Coded solids -/

/-- `c · v` on codes, `c` an integer. -/
def vsc (c : ℤ) (v : V3) : V3 := fun t => zmul 5 (c, 0) (v t)

lemma evv_vsc (c : ℤ) (v : V3) : evv 5 (vsc c v) = (c : ℝ) • evv 5 v := by
  ext t; fin_cases t <;> simp [evv, vsc, ev_mul, ev5]

/-- A corner on a face in the reals is on it in the codes. -/
lemma Solid.tight_of_eq {F K E : ℕ} (S : Solid 5 F K E) (hmem : ∀ m k, S.tight m k = true ∨ S.below m k = true)
    {m : Fin F} {k : Fin K} (h : ⟪S.n m, S.p k⟫ = S.b m) : S.tight m k = true :=
  (hmem m k).resolve_right fun hb => (S.below_spec (by norm_num) hb).ne h

/-! ### The OG and the cut OG -/

/-- The only corners on both faces of an OG edge are its two ends. -/
lemma og_ends2 : ∀ e k, ogSol.tight (ogSol.fi e) k = true → ogSol.tight (ogSol.fj e) k = true →
    k = ogSol.vk e ∨ k = ogSol.vl e := by decide +kernel

/-- Every corner of the OG ends an edge. -/
lemma og_corner_edge : ∀ k, ∃ e, ogSol.vk e = k ∨ ogSol.vl e = k := by decide +kernel

/-- The only corners on both faces of a cut OG edge are its two ends. -/
lemma cog_ends2 : ∀ e k, cogSol.tight (cogSol.fi e) k = true → cogSol.tight (cogSol.fj e) k = true →
    k = cogSol.vk e ∨ k = cogSol.vl e := by decide +kernel

/-- Every corner of the cut OG ends an edge. -/
lemma cog_corner_edge : ∀ k, ∃ e, cogSol.vk e = k ∨ cogSol.vl e = k := by decide +kernel

lemma og_hk (e : Fin 180) : ∀ k, ⟪ogSol.n (ogSol.fi e), ogSol.p k⟫ = ogSol.b (ogSol.fi e) →
    ⟪ogSol.n (ogSol.fj e), ogSol.p k⟫ = ogSol.b (ogSol.fj e) → k = ogSol.vk e ∨ k = ogSol.vl e :=
  fun k h1 h2 => og_ends2 e k (ogSol.tight_of_eq og_mem h1) (ogSol.tight_of_eq og_mem h2)

lemma cog_hk (e : Fin 180) : ∀ k, ⟪cogSol.n (cogSol.fi e), cogSol.p k⟫ = cogSol.b (cogSol.fi e) →
    ⟪cogSol.n (cogSol.fj e), cogSol.p k⟫ = cogSol.b (cogSol.fj e) → k = cogSol.vk e ∨ k = cogSol.vl e :=
  fun k h1 h2 => cog_ends2 e k (cogSol.tight_of_eq cog_mem h1) (cogSol.tight_of_eq cog_mem h2)

/-- The condition of `IsEdgeData.isExposed` survives scaling by `c > 0`. -/
lemma hk_smul {F K : ℕ} {n : Fin F → R3} {b : Fin F → ℝ} {p : Fin K → R3} {i j : Fin F} {k₁ k₂ : Fin K}
    {c : ℝ} (hc : 0 < c) (hk : ∀ k, ⟪n i, p k⟫ = b i → ⟪n j, p k⟫ = b j → k = k₁ ∨ k = k₂) :
    ∀ k, ⟪n i, c • p k⟫ = c * b i → ⟪n j, c • p k⟫ = c * b j → k = k₁ ∨ k = k₂ := by
  intro k h1 h2
  rw [inner_smul_right] at h1 h2
  exact hk k (mul_left_cancel₀ hc.ne' h1) (mul_left_cancel₀ hc.ne' h2)

/-- **The obstruction lives only on the edges (the OG)**: every point where the OG's angle class is not zero lies on
an edge of the OG. -/
theorem og_obstruction_on_edges : {x | edgeAngle ogSet x ≠ 0} ⊆ edgeSet ogSet := by
  intro x hx
  simp only [mem_ofPred_eq] at hx
  rw [ogSet, ogN_eq, ogB_eq] at hx ⊢
  obtain ⟨e, he⟩ := og_ned.mem_edge_of_edgeAngle_ne_zero og_corner_edge hx
  unfold edgeSet
  exact ⟨_, ⟨_, _, og_ned.corner_ne e, rfl, og_ned.isExposed e (og_hk e)⟩, he⟩

/-- **The obstruction lives only on the edges (the cut OG)**: every point where the cut OG's angle class is not zero
lies on an edge of the cut OG. -/
theorem cutOG_obstruction_on_edges : {x | edgeAngle cutOGSet x ≠ 0} ⊆ edgeSet cutOGSet := by
  intro x hx
  simp only [mem_ofPred_eq] at hx
  change edgeAngle (sol cogN cogB) x ≠ 0 at hx
  change x ∈ edgeSet (sol cogN cogB)
  rw [cogN_eq, cogB_eq] at hx ⊢
  obtain ⟨e, he⟩ := cog_ned.mem_edge_of_edgeAngle_ne_zero cog_corner_edge hx
  unfold edgeSet
  exact ⟨_, ⟨_, _, cog_ned.corner_ne e, rfl, cog_ned.isExposed e (cog_hk e)⟩, he⟩

/-- The OG's Dehn invariant read on its edges alone: the same sum over the angle classes, of the length of the points
**of the edges** of each class, tensored with the class. -/
theorem og_dehn_on_edges : dehnSet ogSet =
    ∑ᶠ θ : Angle, (μH[1] {x | x ∈ edgeSet ogSet ∧ edgeAngle ogSet x = θ}).toReal ⊗ₜ[ℚ] θ :=
  dehnSet_eq_of_support _ _ fun _ hx => og_obstruction_on_edges hx

/-- The cut OG's Dehn invariant read on its edges alone. -/
theorem cutOG_dehn_on_edges : dehnSet cutOGSet =
    ∑ᶠ θ : Angle, (μH[1] {x | x ∈ edgeSet cutOGSet ∧ edgeAngle cutOGSet x = θ}).toReal ⊗ₜ[ℚ] θ :=
  dehnSet_eq_of_support _ _ fun _ hx => cutOG_obstruction_on_edges hx

/-! ### The 120 shared hexagon-rim edges -/

/-- The OG's 120 hexagon-rim edges (class 1 of `ogLk`). -/
def rimOGL : List (Fin 180) :=
  [1, 3, 4, 6, 9, 11, 13, 14, 17, 18, 20, 21, 24, 25, 26, 27, 29, 31, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47,
    48, 50, 52, 53, 54, 55, 57, 59, 61, 62, 65, 66, 67, 69, 72, 73, 74, 75, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93,
    95, 96, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 116, 117, 118, 119, 122, 123, 124, 125, 127,
    128, 129, 130, 131, 133, 134, 135, 136, 138, 142, 143, 145, 146, 149, 150, 151, 154, 155, 156, 158, 160, 161, 163,
    164, 165, 167, 168, 170, 171, 172, 173, 174, 176, 177, 178, 179]
def rimOG (i : Fin 120) : Fin 180 := rimOGL.getD i.val 0

/-- The cut OG's 120 hexagon-rim edges (class 0 of `cogLk`), in the same order. -/
def rimCOGL : List (Fin 180) :=
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41,
    42, 43, 45, 47, 49, 50, 51, 54, 55, 57, 58, 60, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 78, 80, 82, 83, 84, 85,
    88, 90, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 115, 116, 117, 118, 120, 122,
    123, 125, 126, 128, 129, 130, 131, 132, 136, 138, 139, 141, 143, 145, 146, 147, 149, 150, 152, 154, 155, 156, 159,
    160, 163, 164, 166, 168, 169, 171, 172, 174, 175, 176, 178]
def rimCOG (i : Fin 120) : Fin 180 := rimCOGL.getD i.val 0

lemma rim_lt : ∀ i : Fin 119, rimOG i.castSucc < rimOG i.succ := by decide +kernel

lemma rim_cls : ∀ i, ogLk (rimOG i) = 1 ∧ cogLk (rimCOG i) = 0 := by decide +kernel

/-- The same ends: the OG's codes are 19 times the cut OG's (corners times 342 and times 18). -/
lemma rim_same : ∀ i, veq (ogSol.P (ogSol.vk (rimOG i))) (vsc 19 (cogSol.P (cogSol.vk (rimCOG i)))) = true ∧
    veq (ogSol.P (ogSol.vl (rimOG i))) (vsc 19 (cogSol.P (cogSol.vl (rimCOG i)))) = true := by decide +kernel

lemma rim_inj : Function.Injective rimOG := (Fin.strictMono_iff_lt_succ.2 rim_lt).injective

lemma rim_pts (i : Fin 120) :
    (18 : ℝ)⁻¹ • cogSol.p (cogSol.vk (rimCOG i)) = (342 : ℝ)⁻¹ • ogSol.p (ogSol.vk (rimOG i)) ∧
    (18 : ℝ)⁻¹ • cogSol.p (cogSol.vl (rimCOG i)) = (342 : ℝ)⁻¹ • ogSol.p (ogSol.vl (rimOG i)) := by
  obtain ⟨h1, h2⟩ := rim_same i
  refine ⟨?_, ?_⟩
  · rw [Solid.p, Solid.p, veq_spec h1, evv_vsc, smul_smul]; congr 1; norm_num
  · rw [Solid.p, Solid.p, veq_spec h2, evv_vsc, smul_smul]; congr 1; norm_num

lemma hex_theta_og {e : Fin 180} (he : ogLk e = 1) :
    theta (cone ogSol.n ({ogSol.fi e, ogSol.fj e} : Set (Fin 80))) =
      (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) := by
  have h := og_ang e
  rw [he] at h
  refine theta_of_angOK ogSol h (by unfold cHex; positivity) (by decide) ?_
  show ((109 : ℕ) : ℝ) * cHex ^ 2 = ev 5 ((51, 18) : Zd)
  rw [ev5]; unfold cHex
  rw [Real.sq_sqrt (by positivity)]; push_cast; ring

lemma hex_theta_cog {e : Fin 180} (he : cogLk e = 0) :
    theta (cone cogSol.n ({cogSol.fi e, cogSol.fj e} : Set (Fin 92))) =
      (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) := by
  have h := cog_ang e
  rw [he] at h
  refine theta_of_angOK cogSol h (by unfold cHex; positivity) (by decide) ?_
  show ((109 : ℕ) : ℝ) * cHex ^ 2 = ev 5 ((51, 18) : Zd)
  rw [ev5]; unfold cHex
  rw [Real.sq_sqrt (by positivity)]; push_cast; ring

/-- **120 common edges of the OG and the cut OG at the hexagon-rim angle class.** At the paper's scale (`ogSet`
shrunk by 342, `cutOGSet` by 18) there are 120 different segments, each of length √3(√5 - 1)/9, each an edge (an
exposed segment) of the OG and of the cut OG, and at every point inside each of them both solids have the hexagon-rim
angle class `arccos(-cHex)`. -/
theorem shared_rim_edges : ∃ s : Fin 120 → R3 × R3,
    Function.Injective (fun i => segment ℝ (s i).1 (s i).2) ∧ ∀ i, (s i).1 ≠ (s i).2 ∧
      dist (s i).1 (s i).2 = √3 * (√5 - 1) / 9 ∧
      IsExposed ℝ ((342 : ℝ)⁻¹ • ogSet) (segment ℝ (s i).1 (s i).2) ∧
      IsExposed ℝ ((18 : ℝ)⁻¹ • cutOGSet) (segment ℝ (s i).1 (s i).2) ∧
      ∀ x ∈ openSegment ℝ (s i).1 (s i).2,
        edgeAngle ((342 : ℝ)⁻¹ • ogSet) x = (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) ∧
        edgeAngle ((18 : ℝ)⁻¹ • cutOGSet) x = (Submodule.Quotient.mk (Real.arccos (-cHex)) : Angle) := by
  have c1 : (0 : ℝ) < (342 : ℝ)⁻¹ := by norm_num
  have c2 : (0 : ℝ) < (18 : ℝ)⁻¹ := by norm_num
  have hO := og_ned.smul c1
  have hC := cog_ned.smul c2
  have eO : (342 : ℝ)⁻¹ • ogSet = sol ogSol.n (fun i => (342 : ℝ)⁻¹ * ogSol.b i) := by
    show (342 : ℝ)⁻¹ • sol ogN ogB = _
    rw [ogN_eq, ogB_eq, sol_smul c1]
  have eC : (18 : ℝ)⁻¹ • cutOGSet = sol cogSol.n (fun i => (18 : ℝ)⁻¹ * cogSol.b i) := by
    show (18 : ℝ)⁻¹ • sol cogN cogB = _
    rw [cogN_eq, cogB_eq, sol_smul c2]
  refine ⟨fun i => ((342 : ℝ)⁻¹ • ogSol.p (ogSol.vk (rimOG i)), (342 : ℝ)⁻¹ • ogSol.p (ogSol.vl (rimOG i))),
    fun i j hij => rim_inj (hO.segment_inj (e := rimOG i) (e' := rimOG j) hij), fun i => ?_⟩
  dsimp only
  refine ⟨hO.corner_ne (rimOG i), ?_, ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have hl : zdot 5 (vsub (ogSol.P (ogSol.vk (rimOG i))) (ogSol.P (ogSol.vl (rimOG i))))
        (vsub (ogSol.P (ogSol.vk (rimOG i))) (ogSol.P (ogSol.vl (rimOG i)))) = ogLC 1 := by
      have := og_len (rimOG i); rw [(rim_cls i).1] at this; exact this
    rw [dist_smul₀, Solid.p, Solid.p, dist_evv, hl, og_len1, Real.norm_eq_abs, abs_of_pos c1]
    ring
  · rw [eO]; exact hO.isExposed (rimOG i) (hk_smul c1 (og_hk (rimOG i)))
  · rw [eC, ← (rim_pts i).1, ← (rim_pts i).2]; exact hC.isExposed (rimCOG i) (hk_smul c2 (cog_hk (rimCOG i)))
  · rw [eO, hO.edgeAngle_openSegment (rimOG i) hx]; exact hex_theta_og (rim_cls i).1
  · rw [← (rim_pts i).1, ← (rim_pts i).2] at hx
    rw [eC, hC.edgeAngle_openSegment (rimCOG i) hx]; exact hex_theta_cog (rim_cls i).2

/-! ### The edges at the hexagon-rim angle: exactly the 120 -/

/-- **The edges of a solid with edge data at the dihedral angle `α`** are the segments of its edges of angle `α`,
when the two face normals of every edge are independent and the only corners on both faces of an edge are its two
ends. -/
lemma _root_.DehnCanon.Library.IsEdgeData.edgesAtAngle_eq {ι κ ε : Type} [Finite ι] [Nonempty ι] [Finite κ]
    {n : ι → R3} {b : ι → ℝ} {p : κ → R3} {fi fj : ε → ι} {vk vl : ε → κ}
    (h : IsEdgeData n b p fi fj vk vl)
    (hk : ∀ e k, ⟪n (fi e), p k⟫ = b (fi e) → ⟪n (fj e), p k⟫ = b (fj e) → k = vk e ∨ k = vl e)
    (hli : ∀ e, LinearIndependent ℝ ![n (fi e), n (fj e)]) (α : ℝ) :
    edgesAtAngle (sol n b) α = {S | ∃ e, Real.pi - InnerProductGeometry.angle (n (fi e)) (n (fj e)) = α ∧
      S = segment ℝ (p (vk e)) (p (vl e))} := by
  ext S; constructor
  · rintro ⟨u, w, huw, rfl, hS, hang⟩
    obtain ⟨x, hx, hxp⟩ := exists_openSegment_notMem huw (Set.finite_range p)
    have hs : x ∈ sol n b := hS.isExtreme.subset (openSegment_subset_segment ℝ _ _ hx)
    obtain ⟨e, he⟩ := h.mem_openSegment_of_finrank hs (hang x hx).1 hxp
    refine ⟨e, ?_, h.segment_eq_of_isExposed e (hk e) hS hx he⟩
    rw [← (h.wedge_openSegment e (hli e) he).2]; exact (hang x hx).2
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, _, h.corner_ne e, rfl, h.isExposed e (hk e), fun x hx =>
      ⟨(h.wedge_openSegment e (hli e) hx).1, (h.wedge_openSegment e (hli e) hx).2.trans he⟩⟩

/-- The angle check on codes gives independent normals and the real dihedral angle `arccos (-c)`. -/
lemma angle_of_angOK {F K E : ℕ} (S : Solid 5 F K E) {num : Zd} {den : ℕ} {e : Fin E}
    (h : angOK S num den e = true) {c : ℝ} (hc0 : 0 ≤ c) (hden : 0 < den) (hcsq : (den : ℝ) * c ^ 2 = ev 5 num) :
    LinearIndependent ℝ ![S.n (S.fi e), S.n (S.fj e)] ∧
      Real.pi - InnerProductGeometry.angle (S.n (S.fi e)) (S.n (S.fj e)) = Real.arccos (-c) := by
  simp only [angOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hg, hX⟩, hY⟩, hq⟩, hne⟩ := h
  have hg' := zpos_spec (by norm_num) hg
  have hX' := zpos_spec (by norm_num) hX
  have hY' := zpos_spec (by norm_num) hY
  have hne' := zpos_spec (by norm_num) hne
  have hq' := congrArg (ev 5) hq
  simp only [ev_mul, ev_sub] at hq' hne'
  have hd : ev 5 ((den : ℤ), 0) = den := by simp [ev]
  rw [hd] at hq'
  simp only [← Solid.inner_n] at hg' hX' hY' hq' hne'
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hsq : ⟪S.n (S.fi e), S.n (S.fj e)⟫ ^ 2 =
      ⟪S.n (S.fi e), S.n (S.fi e)⟫ * ⟪S.n (S.fj e), S.n (S.fj e)⟫ * c ^ 2 := by
    have : (den : ℝ) * (⟪S.n (S.fi e), S.n (S.fj e)⟫ ^ 2 -
        ⟪S.n (S.fi e), S.n (S.fi e)⟫ * ⟪S.n (S.fj e), S.n (S.fj e)⟫ * c ^ 2) = 0 := by
      rw [← hcsq] at hq'; linear_combination hq'
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hden'.ne'
    · linarith
  refine ⟨linIndep_pair_of_gram (by rw [sq]; exact (sub_pos.1 hne').ne'), ?_⟩
  have hXY := mul_pos hX' hY'
  have hs : √(⟪S.n (S.fi e), S.n (S.fi e)⟫ * ⟪S.n (S.fj e), S.n (S.fj e)⟫) * c =
      ⟪S.n (S.fi e), S.n (S.fj e)⟫ := by
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul hXY.le, ← hsq, Real.sqrt_sq hg'.le]
  have hpos := Real.sqrt_pos.2 hXY
  unfold InnerProductGeometry.angle
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← Real.sqrt_mul hX'.le, ← hs,
    mul_div_cancel_left₀ _ hpos.ne', Real.arccos_neg]

lemma cHex_sq : cHex ^ 2 = (51 + 18 * √5) / 109 := by unfold cHex; rw [Real.sq_sqrt (by positivity)]

lemma cHex_mem : -cHex ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨l, u⟩ := sqrt5_bounds
  have h1 : cHex ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)
  have h0 : 0 ≤ cHex := Real.sqrt_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- The kite–kite angle is not the hexagon-rim angle. -/
lemma arccos_cKK_ne : Real.arccos (-cKK) ≠ Real.arccos (-cHex) := by
  intro h
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hK1 : cKK ≤ 1 := by unfold cKK; rw [div_le_one (by norm_num)]; linarith
  have hK0 : 0 ≤ cKK := by unfold cKK; positivity
  have he := Real.arccos_injOn ⟨by linarith, by linarith⟩ cHex_mem h
  have hsq : cKK ^ 2 = (51 + 18 * √5) / 109 := by rw [← cHex_sq]; congr 1; linarith
  unfold cKK at hsq
  rw [div_pow, div_eq_div_iff (by norm_num) (by norm_num)] at hsq
  nlinarith

/-- The triangle–pentagon angle is not the hexagon-rim angle. -/
lemma arccos_cTP_ne : Real.arccos (-cTP) ≠ Real.arccos (-cHex) := by
  intro h
  obtain ⟨l, u⟩ := sqrt5_bounds
  have hT1 : cTP ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one (by norm_num)]; linarith)
  have hT0 : 0 ≤ cTP := Real.sqrt_nonneg _
  have he := Real.arccos_injOn ⟨by linarith, by linarith⟩ cHex_mem h
  have hT : cTP ^ 2 = (445 + 16 * √5) / 545 := by unfold cTP; rw [Real.sq_sqrt (by positivity)]
  have hsq : (445 + 16 * √5) / 545 = (51 + 18 * √5) / 109 := by
    rw [← hT, ← cHex_sq]; congr 1; linarith
  rw [div_eq_div_iff (by norm_num) (by norm_num)] at hsq
  linarith

/-- The real dihedral angles of the OG: `arccos(-cKK)` at the kite–kite edges, `arccos(-cHex)` at the others. -/
lemma og_angle (e : Fin 180) : LinearIndependent ℝ ![ogSol.n (ogSol.fi e), ogSol.n (ogSol.fj e)] ∧
    Real.pi - InnerProductGeometry.angle (ogSol.n (ogSol.fi e)) (ogSol.n (ogSol.fj e)) =
      Real.arccos (-(if ogLk e = 1 then cHex else cKK)) := by
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := og_ang e
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) (ogLk e) with hk | hk
  · rw [hk]; show _ ∧ _ = Real.arccos (-cKK)
    rw [hk] at h; simp only [Matrix.cons_val_zero] at h
    refine angle_of_angOK ogSol h (by unfold cKK; positivity) (by norm_num) ?_
    rw [ev5]; unfold cKK; push_cast; linear_combination (81 : ℝ) * h5
  · rw [hk]; show _ ∧ _ = Real.arccos (-cHex)
    rw [hk] at h; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    refine angle_of_angOK ogSol h (by unfold cHex; positivity) (by norm_num) ?_
    rw [ev5, cHex_sq]; push_cast; ring

/-- The real dihedral angles of the cut OG: `arccos(-cHex)` at the hexagon-rim edges, `arccos(-cTP)` at the
others. -/
lemma cog_angle (e : Fin 180) : LinearIndependent ℝ ![cogSol.n (cogSol.fi e), cogSol.n (cogSol.fj e)] ∧
    Real.pi - InnerProductGeometry.angle (cogSol.n (cogSol.fi e)) (cogSol.n (cogSol.fj e)) =
      Real.arccos (-(if cogLk e = 0 then cHex else cTP)) := by
  have h := cog_ang e
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) (cogLk e) with hk | hk
  · rw [hk]; show _ ∧ _ = Real.arccos (-cHex)
    rw [hk] at h; simp only [Matrix.cons_val_zero] at h
    refine angle_of_angOK cogSol h (by unfold cHex; positivity) (by norm_num) ?_
    rw [ev5, cHex_sq]; push_cast; ring
  · rw [hk]; show _ ∧ _ = Real.arccos (-cTP)
    rw [hk] at h; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    refine angle_of_angOK cogSol h (by unfold cTP; positivity) (by norm_num) ?_
    rw [ev5]; unfold cTP; rw [Real.sq_sqrt (by positivity)]; push_cast; ring

/-- Every OG edge of class 1 is one of the 120 listed. -/
lemma rim_all : ∀ e, ogLk e = 1 → ∃ i, rimOG i = e := by decide +kernel

/-- Every cut OG edge of class 0 is one of the 120 listed. -/
lemma rimc_all : ∀ e, cogLk e = 0 → ∃ i, rimCOG i = e := by decide +kernel

lemma og_rim_iff (e : Fin 180) :
    Real.pi - InnerProductGeometry.angle (ogSol.n (ogSol.fi e)) (ogSol.n (ogSol.fj e)) = Real.arccos (-cHex) ↔
      ∃ i, rimOG i = e := by
  rw [(og_angle e).2]
  constructor
  · intro h
    by_cases h1 : ogLk e = 1
    · exact rim_all e h1
    · simp only [h1, ↓reduceIte] at h; exact absurd h arccos_cKK_ne
  · rintro ⟨i, rfl⟩
    simp only [(rim_cls i).1, ↓reduceIte]

lemma cog_rim_iff (e : Fin 180) :
    Real.pi - InnerProductGeometry.angle (cogSol.n (cogSol.fi e)) (cogSol.n (cogSol.fj e)) = Real.arccos (-cHex) ↔
      ∃ i, rimCOG i = e := by
  rw [(cog_angle e).2]
  constructor
  · intro h
    by_cases h1 : cogLk e = 0
    · exact rimc_all e h1
    · simp only [h1, ↓reduceIte] at h; exact absurd h arccos_cTP_ne
  · rintro ⟨i, rfl⟩
    simp only [(rim_cls i).2, ↓reduceIte]

/-- **The OG and the cut OG have the same edges at the hexagon-rim angle, and there are 120 of them.** At the
paper's scale (`ogSet` shrunk by 342, `cutOGSet` by 18), the edges of the OG at the dihedral angle `arccos(-cHex)`
are the edges of the cut OG at that angle, and there are 120 of them. -/
theorem rim_edges_all :
    edgesAtAngle ((342 : ℝ)⁻¹ • ogSet) (Real.arccos (-cHex)) =
      edgesAtAngle ((18 : ℝ)⁻¹ • cutOGSet) (Real.arccos (-cHex)) ∧
    (edgesAtAngle ((342 : ℝ)⁻¹ • ogSet) (Real.arccos (-cHex))).ncard = 120 := by
  have c1 : (0 : ℝ) < (342 : ℝ)⁻¹ := by norm_num
  have c2 : (0 : ℝ) < (18 : ℝ)⁻¹ := by norm_num
  have hO := og_ned.smul c1
  have hC := cog_ned.smul c2
  have eO : (342 : ℝ)⁻¹ • ogSet = sol ogSol.n (fun i => (342 : ℝ)⁻¹ * ogSol.b i) := by
    show (342 : ℝ)⁻¹ • sol ogN ogB = _
    rw [ogN_eq, ogB_eq, sol_smul c1]
  have eC : (18 : ℝ)⁻¹ • cutOGSet = sol cogSol.n (fun i => (18 : ℝ)⁻¹ * cogSol.b i) := by
    show (18 : ℝ)⁻¹ • sol cogN cogB = _
    rw [cogN_eq, cogB_eq, sol_smul c2]
  have AO : edgesAtAngle ((342 : ℝ)⁻¹ • ogSet) (Real.arccos (-cHex)) =
      Set.range fun i => segment ℝ ((342 : ℝ)⁻¹ • ogSol.p (ogSol.vk (rimOG i)))
        ((342 : ℝ)⁻¹ • ogSol.p (ogSol.vl (rimOG i))) := by
    rw [eO, hO.edgesAtAngle_eq (fun e => hk_smul c1 (og_hk e)) (fun e => (og_angle e).1)]
    ext S; constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, rfl⟩ := (og_rim_iff e).1 he
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rimOG i, (og_rim_iff _).2 ⟨i, rfl⟩, rfl⟩
  have AC : edgesAtAngle ((18 : ℝ)⁻¹ • cutOGSet) (Real.arccos (-cHex)) =
      Set.range fun i => segment ℝ ((342 : ℝ)⁻¹ • ogSol.p (ogSol.vk (rimOG i)))
        ((342 : ℝ)⁻¹ • ogSol.p (ogSol.vl (rimOG i))) := by
    rw [eC, hC.edgesAtAngle_eq (fun e => hk_smul c2 (cog_hk e)) (fun e => (cog_angle e).1)]
    ext S; constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, rfl⟩ := (cog_rim_iff e).1 he
      exact ⟨i, by beta_reduce; rw [(rim_pts i).1, (rim_pts i).2]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rimCOG i, (cog_rim_iff _).2 ⟨i, rfl⟩, by beta_reduce; rw [(rim_pts i).1, (rim_pts i).2]⟩
  refine ⟨AO.trans AC.symm, ?_⟩
  rw [AO, Set.ncard_range_of_injective
    (fun i j hij => rim_inj (hO.segment_inj (e := rimOG i) (e' := rimOG j) hij))]
  simp

end PacketsGen
