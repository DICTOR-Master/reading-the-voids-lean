# Reading the Voids, Theorem 1: the OG and the cut OG have nonzero Dehn invariants (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's paper *Reading the Voids: Spherical Waves, Harmonics and
Golden Bricks in the Gaps of a Packing*** (paper #96, Zenodo, version 4, DICTO DOI: 10.5281/zenodo.25417664).

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic); see `formalization.yaml`, section
`automation`.

## The theorems

The Dehn invariant `dehnSet P` is defined from the set `P` alone, as in DICTO's *The Dehn Canon* (Palomar
PALOMAR-2026-11-20-000003): at an edge point the angle is read from the cone of directions that stay in `P`, taken
modulo rational multiples of π, and `dehnSet P` sums, over the angle classes, the length (1-dimensional Hausdorff
measure) of the points of each class tensored with the class, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`. `edgeTerm L θ` is `L ⊗ (θ mod ℚπ)`.

The OG (DICTO's Ogdoecontahedron, `ogSet`, 80 faces) and the cut OG (`cogSet`, also `cutOGSet`, 92 faces) are given by
their face inequalities, exact in ℚ(√5): the OG with the paper's corners times 342, the cut OG with them times 18.

- `og_dehn`: `dehnSet ogSet = edgeTerm (60 * (54 + 6 * √5)) (arccos (-cKK)) + edgeTerm (120 * (38 * √3 * (√5 - 1))) (arccos (-cHex))`
  (60 kite–kite edges, 120 kite–hexagon edges, the hexagon rims).
- `og_dehn_ne_zero` (**Theorem 1, the OG**): `dehnSet ogSet ≠ 0`.
- `cutOG_dehn`: `dehnSet cogSet = edgeTerm (120 * (2 * √3 * (√5 - 1))) (arccos (-cHex)) + edgeTerm (60 * 4) (arccos (-cTP))`
  (120 hexagon-rim edges, 60 triangle–pentagon edges).
- `cutOG_dehn_ne_zero` (**Theorem 1, the cut OG**): `dehnSet cogSet ≠ 0`.
- `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`: every similar copy (any position, any positive scale,
  mirror images included) has a nonzero Dehn invariant; `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero`: in
  particular the solids at the paper's scale (`ogSet` shrunk by 342, `cogSet` by 18).

Here `cHex = √((51 + 18√5)/109)`, `cTP = √((445 + 16√5)/545)`, `cKK = (80 + 9√5)/109`. At the paper's scale the
hexagon-rim edges of both solids have the same length, 38√3(√5 - 1)/342 = 2√3(√5 - 1)/18 = √3(√5 - 1)/9, and the same
angle class `arccos(-cHex)`: this is read off `og_dehn` and `cutOG_dehn` and is not a separate Lean statement.

## Correspondence with the paper

| Paper #96 | Lean (`Challenge.lean`, namespace `ReadingTheVoids`) |
|---|---|
| Theorem 1, the OG | `og_dehn_ne_zero` (with the exact invariant `og_dehn`) |
| Theorem 1, the cut OG | `cutOG_dehn_ne_zero` (with the exact invariant `cutOG_dehn`) |
| Theorem 1 at any size and position | `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`, `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero` |

Not formalised: that the two solids share their 120 hexagon-rim edges as segments (the cut OG lying in the OG); that the
obstruction lives only on those edges, as a separate statement (the proofs of `og_dehn_ne_zero` and
`cutOG_dehn_ne_zero` use the hexagon-rim term: its angle is not a rational multiple of π and the two edge lengths of each
solid are rationally independent); Theorem 2 and the rest of the paper (waves, rooms, golden bricks).

## Proof account

Each solid is generated from exact corners (`scripts/gen_og.py`, exact arithmetic in ℚ(√5) with `scripts/q5.py`) into
`Packets/GenOG.lean` and `Packets/GenCutOG.lean`: face normals, offsets and edge data (`IsEdgeData`: the faces and
corners at each edge, an interior point, boundedness), every fact checked again in Lean by `decide +kernel` on integer
codes in ℤ[√5] (`Packets/Exact.lean`). `Packets/OGDehn.lean` sorts the 180 edges of each solid into two classes by squared
length and reads each dihedral angle from the Gram values of its two face normals (`angOK`, `decide +kernel`); the
Canon's edge reading `IsEdgeData.dehnSet_eq` then gives the invariant exactly (`dehnSet_two_classes`). The two lengths of
each solid are rationally independent (`not_mem_span_of_sq`) and `arccos(-cHex) ∉ ℚπ` (`Packets/OGAngles.lean`: Mathlib's
`Real.isIntegral_two_mul_cos_rat_mul_pi` applied to twice the hexagon-rim angle: if the angle were a rational multiple of π,
twice its cosine would be an algebraic integer, which would force the quadratic trace to be an integer, whereas here it is
−28/109), so neither invariant is zero. Similar
copies follow from the Canon's `dehnSet_similarCopy_eq_zero_iff`.

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the eight statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Packets/OGDehn.lean` | the exact invariants and Theorem 1 |
| `Packets/OGAngles.lean` | the three angle classes; `arccos(-cHex)` is not a rational multiple of π |
| `Packets/GenOG.lean`, `Packets/GenCutOG.lean` | generated solids and edge data |
| `Packets/OGBase.lean`, `Packets/Exact.lean` | exact codes in ℤ[√d] and their evaluation |
| `Packets/Canon/` | 25 modules of DICTO's Dehn Canon, unchanged from its registered commit except that their imports read `Packets.Canon` |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |

The Dehn Canon (https://github.com/DICTOR-Master/dehn-canon-lean, commit `9ea20f6dfd64fc3f10f64b1fb59a754a77e5cf57`,
Palomar PALOMAR-2026-11-20-000003) is included in `Packets/Canon/` rather than required as a Git dependency: its
repository has its own root modules `Challenge` and `Solution`, which would shadow this entry's. The same 25 modules and
`Packets/Exact.lean` are in DICTO's entry *Dehn Packets* (https://github.com/DICTOR-Master/dehn-packets-lean, Palomar
PALOMAR-2026-11-26-000007).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The eight theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Neither `sorry` (outside `Challenge.lean`) nor `native_decide` is used. Every Lean
file uses the module system.

## How to check

```
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

`scripts/check-lean-sources.py`, `scripts/verify-comparator.sh` and `scripts/validate-formalization.rb` come from
Palomar's entry template (PalomarRegistry). `verify-comparator.sh` runs `lake comparator` with Lean's kernel and the
toolchain's independent kernels NanoDa and con-ron, as Palomar does (`CON_RON_JOBS=1` runs con-ron with one job, for
smaller machines). The entry is submitted through Palomar's form, https://submit.palomar-registry.org/.

## Credits

The Dehn invariant is M. Dehn's (Ueber den Rauminhalt, Math. Ann. 55, 1901). The OG (Ogdoecontahedron) and its name are
DICTO's. The set-defined angle and the edge reading are those of DICTO's *The Dehn Canon*. Mathlib's `Real.isIntegral_two_mul_cos_rat_mul_pi` (the integrality form of
Niven's theorem) is used for the angle step.

## Papers

- DICTO, *Reading the Voids: Spherical Waves, Harmonics and Golden Bricks in the Gaps of a Packing* (paper #96), Zenodo,
  version 4, DICTO DOI: 10.5281/zenodo.25417664.
- DICTO, *The Dehn Canon: Hilbert's Third Problem, Machine-Checked*, Zenodo, DICTO DOI: 10.5281/zenodo.24383552.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
