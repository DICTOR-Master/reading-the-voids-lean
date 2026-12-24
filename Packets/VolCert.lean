/-
Lean companion of DICTO's paper "Reading the Voids": **the volume of a solid given by integer codes.**

A solid `sol n b` of 3-space with normals, offsets and corners in `ℤ[√5]` (`Packets/Exact.lean`), the origin inside,
and a face-fan certificate `ZFan` (for each face its corners in order, for each edge the face across it and a
multiplier) has the volume `T / 6`, `T` the sum of the determinants of the fan triangles
(`volume_sol_of_zfan`). Every field of the certificate is a finite check on integer codes, run by Lean's kernel.
The theorem behind it is `DictoNesting.volume_polyP` (`Packets/Vol/VolFan.lean`: the solid is the union of the fan
tetrahedra, which meet only in planes), carried from `Fin 3 → ℝ` to `R3` by Mathlib's
`PiLp.volume_preserving_ofLp`.
No `sorry`. The Lean code was written with Claude (Anthropic).
-/
module

public import Packets.OGBase
public import Packets.Vol.VolFan

@[expose] public section

open scoped RealInnerProductSpace
open Set MeasureTheory

namespace PacketsGen

open DehnCanon.Library DictoNesting

/-- A coded vector as a point of `Fin 3 → ℝ`. -/
noncomputable def evf (v : V3) : Fin 3 → ℝ := fun t => ev 5 (v t)

/-- The cross product on codes. -/
def zcross (u w : V3) : V3 :=
  ![zsub (zmul 5 (u 1) (w 2)) (zmul 5 (u 2) (w 1)), zsub (zmul 5 (u 2) (w 0)) (zmul 5 (u 0) (w 2)),
    zsub (zmul 5 (u 0) (w 1)) (zmul 5 (u 1) (w 0))]

/-- A coded number times a coded vector. -/
def zsm (c : Zd) (u : V3) : V3 := fun t => zmul 5 c (u t)

/-- A certified test that a coded vector is not zero. -/
def vne (w : V3) : Bool := zne 5 (w 0) || zne 5 (w 1) || zne 5 (w 2)

lemma dot3_evf (u w : V3) : dot3 (evf u) (evf w) = ev 5 (zdot 5 u w) := by
  simp [dot3, evf, zdot, ev_add, ev_mul]

lemma cross3_evf (u w : V3) : cross3 (evf u) (evf w) = evf (zcross u w) := by
  funext t; fin_cases t <;> simp [cross3, evf, zcross, ev_sub, ev_mul]

lemma trip_evf (u w z : V3) : trip (evf u) (evf w) (evf z) = ev 5 (det3 5 u w z) := by
  simp [trip, evf, det3, ev_add, ev_sub, ev_mul]

lemma evf_zsm (c : Zd) (u : V3) : evf (zsm c u) = ev 5 c • evf u := by
  funext t; simp [evf, zsm, ev_mul]

lemma evf_vsub (u w : V3) : evf (vsub u w) = evf u - evf w := by
  funext t; simp [evf, vsub, ev_sub]

lemma evf_ne {w : V3} (h : vne w = true) : evf w ≠ 0 := by
  intro h0
  have e : ∀ t, ev 5 (w t) = 0 := fun t => congrFun h0 t
  simp only [vne, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact zne_spec (by norm_num) h (e 0)
  · exact zne_spec (by norm_num) h (e 1)
  · exact zne_spec (by norm_num) h (e 2)

lemma ev_add' (x y : Zd) : ev 5 (x + y) = ev 5 x + ev 5 y := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `ev 5` as an additive map. -/
noncomputable def evHom : Zd →+ ℝ where
  toFun := ev 5
  map_zero' := by simp [ev]
  map_add' := ev_add'

variable {F K : ℕ}

/-- The corner `k` (cyclically) of face `j`. -/
def fcz (P : Fin K → V3) (L : Fin F → List (Fin K)) (j : Fin F) (k : ℕ) : V3 :=
  match (L j)[k % (L j).length]? with
  | some i => P i
  | none => fun _ => (0, 0)

/-- **The face-fan certificate on codes**: positive offsets; at least three corners on each face, on its plane and in
the solid; for each edge of each face the cross product of its two corners is a positive multiple of
`b g • n j - b j • n g` for the face `g` across it; the fan triangles are positively oriented and the fan is convex;
different faces have different planes. -/
structure ZFan (N : Fin F → V3) (B : Fin F → Zd) (P : Fin K → V3) (L : Fin F → List (Fin K))
    (G : Fin F → ℕ → Fin F) (Mn : Fin F → ℕ → Zd) (Md : Fin F → ℕ → ℕ) : Prop where
  b_pos : ∀ j, zpos 5 (B j) = true
  m_ge : ∀ j, 3 ≤ (L j).length
  on_face : ∀ j, ∀ k < (L j).length, zdot 5 (N j) (fcz P L j k) = B j
  in_poly : ∀ j, ∀ k < (L j).length, ∀ i, znn 5 (zsub (B i) (zdot 5 (N i) (fcz P L j k))) = true
  edge : ∀ j, ∀ k < (L j).length, (zpos 5 (Mn j k) && decide (0 < Md j k) &&
    veq (zsm ((Md j k : ℤ), 0) (zcross (fcz P L j k) (fcz P L j (k + 1))))
      (zsm (Mn j k) (vsub (zsm (B (G j k)) (N j)) (zsm (B j) (N (G j k)))))) = true
  tri_pos : ∀ j, ∀ k < (L j).length, 1 ≤ k → k + 1 < (L j).length →
    zpos 5 (det3 5 (fcz P L j 0) (fcz P L j k) (fcz P L j (k + 1))) = true
  order : ∀ j, ∀ l < (L j).length, ∀ i < l, 1 ≤ i →
    znn 5 (det3 5 (fcz P L j 0) (fcz P L j i) (fcz P L j l)) = true
  distinct : ∀ j j', j ≠ j' → vne (vsub (zsm (B j') (N j)) (zsm (B j) (N j'))) = true

variable {N : Fin F → V3} {B : Fin F → Zd} {P : Fin K → V3} {L : Fin F → List (Fin K)}
  {G : Fin F → ℕ → Fin F} {Mn : Fin F → ℕ → Zd} {Md : Fin F → ℕ → ℕ}

lemma fanCert_of_zfan [NeZero F] (h : ZFan N B P L G Mn Md) :
    FanCert (fun j => evf (N j)) (fun j => ev 5 (B j)) (fun j => (L j).length)
      (fun j k => evf (fcz P L j k)) where
  nF_pos := Nat.pos_of_ne_zero (NeZero.ne F)
  b_pos j := zpos_spec (by norm_num) (h.b_pos j)
  m_ge := h.m_ge
  cyc j := by simp [fcz]
  on_face j k hk := by rw [dot3_evf, h.on_face j k hk]
  in_poly j k hk i := by
    have h1 := znn_spec (d := 5) (by norm_num) (h.in_poly j k hk i)
    rw [ev_sub] at h1
    rw [dot3_evf]; linarith
  edge j k hk := by
    have he := h.edge j k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hμ, hd⟩, hv⟩ := he
    refine ⟨G j k, ev 5 (Mn j k) / Md j k, div_pos (zpos_spec (by norm_num) hμ) (by exact_mod_cast hd), ?_⟩
    have e := congrArg evf (veq_spec hv)
    rw [evf_zsm, evf_zsm, evf_vsub, evf_zsm, evf_zsm, ← cross3_evf] at e
    have hd' : ev 5 ((Md j k : ℤ), 0) = (Md j k : ℝ) := by simp [ev]
    rw [hd'] at e
    have hne : (Md j k : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    funext i
    have e' := congrFun e i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e' ⊢
    field_simp
    linarith
  tri_pos j k hk1 hk2 := by
    rw [trip_evf]; exact zpos_spec (by norm_num) (h.tri_pos j k (by omega) hk1 hk2)
  order j i l hi hil hl := by
    rw [trip_evf]; exact znn_spec (by norm_num) (h.order j l hl i hil hi)
  distinct j j' hne := by
    have h1 := evf_ne (h.distinct j j' hne)
    rwa [evf_vsub, evf_zsm, evf_zsm] at h1

/-- The solid of `R3` given by coded normals and offsets is the preimage of the solid of `Fin 3 → ℝ`. -/
lemma sol_eq_preimage (N : Fin F → V3) (B : Fin F → Zd) :
    sol (fun j => evv 5 (N j)) (fun j => ev 5 (B j)) =
      (fun x : R3 => (WithLp.ofLp x : Fin 3 → ℝ)) ⁻¹' polyP (fun j => evf (N j)) (fun j => ev 5 (B j)) := by
  ext x
  simp only [sol, polyP, mem_ofPred_eq, mem_preimage]
  refine forall_congr' fun j => ?_
  rw [evv, inner3]
  simp [dot3, evf]

/-- **The volume of a coded solid** with a face-fan certificate: the sum `T` of the fan determinants over six. -/
theorem volume_sol_of_zfan [NeZero F] (h : ZFan N B P L G Mn Md) (T : Zd)
    (hT : ∑ j, ∑ k ∈ Finset.Ico 1 ((L j).length - 1),
      det3 5 (fcz P L j 0) (fcz P L j k) (fcz P L j (k + 1)) = T) :
    volume (sol (fun j => evv 5 (N j)) (fun j => ev 5 (B j))) = ENNReal.ofReal (ev 5 T / 6) := by
  have hc := fanCert_of_zfan h
  have hcl : IsClosed (polyP (fun j => evf (N j)) (fun j => ev 5 (B j))) := by
    have e : polyP (fun j => evf (N j)) (fun j => ev 5 (B j)) =
        ⋂ j, {x : Fin 3 → ℝ | dot3 (evf (N j)) x ≤ ev 5 (B j)} := by
      ext x; simp [polyP]
    rw [e]
    exact isClosed_iInter fun j => isClosed_le (by unfold dot3; fun_prop) continuous_const
  rw [sol_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hcl.measurableSet.nullMeasurableSet,
    volume_polyP hc]
  have hpos : ∀ j, ∀ k ∈ Finset.Ico 1 ((L j).length - 1),
      0 ≤ trip (evf (fcz P L j 0)) (evf (fcz P L j k)) (evf (fcz P L j (k + 1))) / 6 := by
    intro j k hk; rw [Finset.mem_Ico] at hk
    exact div_nonneg (hc.tri_pos j k hk.1 (by omega)).le (by norm_num)
  rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (hpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg (hpos j)]
  congr 1
  have e : ev 5 T = evHom T := rfl
  rw [e, ← hT, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trip_evf]; rfl

end PacketsGen
