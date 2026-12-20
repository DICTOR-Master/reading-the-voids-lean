/-
Lean companion of DICTO's paper "Reading the Voids", Theorem 1 (the OG and the cut OG have nonzero Dehn
invariants): the difference of two coded vectors and the distance of two coded points.
No `sorry`.
-/
module

public import Packets.Exact

@[expose] public section

open scoped RealInnerProductSpace

namespace PacketsGen

open DehnCanon.Library

/-- `u - v` on codes. -/
def vsub (u v : V3) : V3 := fun t => zsub (u t) (v t)

lemma evv_vsub (d : ℕ) (u v : V3) : evv d (vsub u v) = evv d u - evv d v := by
  ext t; fin_cases t <;> simp [evv, vsub, ev_sub]

/-- The distance of two coded points is the square root of the code of the squared distance. -/
lemma dist_evv (d : ℕ) (u v : V3) : dist (evv d u) (evv d v) = √(ev d (zdot d (vsub u v) (vsub u v))) := by
  rw [← inner_evv, evv_vsub, dist_eq_norm, norm_eq_sqrt_real_inner]

end PacketsGen
