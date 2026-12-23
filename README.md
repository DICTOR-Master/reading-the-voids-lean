# Reading the Voids, Theorem 1: the OG and the cut OG have nonzero Dehn invariants, share their 120 hexagon-rim edges, and the obstruction lives only on the edges (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's paper *Reading the Voids: Spherical Waves, Harmonics and
Golden Bricks in the Gaps of a Packing*** (paper #96, Zenodo, version 4, DICTO DOI: 10.5281/zenodo.25417664).

Version 2 adds statements for the rest of Theorem 1 (the paper: "they share their 120 hexagon-rim edges, and the
obstruction lives only on the edges"): 120 edges common to the two solids, all of the hexagon-rim angle, which are
all the edges of that angle of each solid, and the obstruction only on the edges (six theorems, module
`Packets/OGEdges.lean`). The eight theorems of version 1 (registered as PALOMAR-2026-12-21-000041) are unchanged.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic); see `formalization.yaml`, section
`automation`.

## The theorems

The Dehn invariant `dehnSet P` is defined from the set `P` alone, as in DICTO's *The Dehn Canon* (Palomar
PALOMAR-2026-11-20-000003): at an edge point the angle is read from the cone of directions that stay in `P`, taken
modulo rational multiples of π, and `dehnSet P` sums, over the angle classes, the length (1-dimensional Hausdorff
measure) of the points of each class tensored with the class, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`. `edgeTerm L θ` is `L ⊗ (θ mod ℚπ)`.

The OG (DICTO's Ogdoecontahedron, `ogSet`, 80 inequalities) and the cut OG (`cogSet`, also `cutOGSet`, 92
inequalities) are given by their face inequalities, exact in ℚ(√5): the OG with the paper's corners times 342, the cut
OG with them times 18. An edge of a set `P` is an exposed segment (Mathlib's `IsExposed`): a segment `[p, q]`, `p ≠ q`,
on which some linear function takes its maximum over `P` and nowhere else in `P`; `edgeSet P` is the union of the
edges of `P`. `edgesAtAngle P α` is the set of the edges of `P` of dihedral angle `α`: at every point `x` inside the
edge the directions that stay in `P` form a wedge around a line (`linSpace (tcone P x)` has dimension 1) whose real
angle `wedgeAngle` is `α` (the number whose class modulo ℚπ is the angle class `edgeAngle P x`).

- `og_dehn`: `dehnSet ogSet = edgeTerm (60 * (54 + 6 * √5)) (arccos (-cKK)) + edgeTerm (120 * (38 * √3 * (√5 - 1))) (arccos (-cHex))`
  (60 kite–kite edges, 120 kite–hexagon edges, the hexagon rims).
- `og_dehn_ne_zero` (**Theorem 1, the OG**): `dehnSet ogSet ≠ 0`.
- `cutOG_dehn`: `dehnSet cogSet = edgeTerm (120 * (2 * √3 * (√5 - 1))) (arccos (-cHex)) + edgeTerm (60 * 4) (arccos (-cTP))`
  (120 hexagon-rim edges, 60 triangle–pentagon edges).
- `cutOG_dehn_ne_zero` (**Theorem 1, the cut OG**): `dehnSet cogSet ≠ 0`.
- `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`: every similar copy (any position, any positive scale,
  mirror images included) has a nonzero Dehn invariant; `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero`: in
  particular the solids at the paper's scale (`ogSet` shrunk by 342, `cogSet` by 18).

- `shared_rim_edges`: at the paper's scale (`ogSet` shrunk by 342, `cutOGSet` by 18) there are 120 different
  segments, each of length √3(√5 - 1)/9, each an edge of the OG and an edge of the cut OG, and at every point inside
  each of them both solids have the hexagon-rim angle class `arccos(-cHex)`.
- `rim_edges_all` (with `shared_rim_edges`, **they share their 120 hexagon-rim edges**): at the paper's scale
  `edgesAtAngle (342⁻¹ • ogSet) (arccos (-cHex)) = edgesAtAngle (18⁻¹ • cutOGSet) (arccos (-cHex))`, and this set has
  120 elements (`Set.ncard`): the edges of the OG of the hexagon-rim dihedral angle are those of the cut OG, 120 of
  them. This statement alone gives the paper's sentence. `shared_rim_edges` adds the length of 120 common edges and
  gives their angle as a class modulo ℚπ; both proofs use the same 120 segments (the library's list `rimOG`), but that the
  segments of `shared_rim_edges` are the 120 of `rim_edges_all` is not a compared statement.
- `og_obstruction_on_edges`, `cutOG_obstruction_on_edges` (**the obstruction lives only on the edges**):
  `{x | edgeAngle P x ≠ 0} ⊆ edgeSet P` for the OG and for the cut OG (stated for `ogSet` and `cutOGSet`, the solids at
  342 and 18 times the paper's scale; the scaled versions are not separate statements): every point where the angle class is not zero
  lies on an edge.
- `og_dehn_on_edges`, `cutOG_dehn_on_edges`: `dehnSet P` is the same sum taken over the points of `edgeSet P` only.

What the compared statements say about counts and faces. In `og_dehn` and `cutOG_dehn` the numbers 60 and 120 are
factors of the total lengths. That each solid has exactly 120 edges of the hexagon-rim dihedral angle, the same for
both, is the compared `rim_edges_all` (stated at the paper's scale; `og_dehn` and `cutOG_dehn` are for `ogSet` and
`cogSet`, 342 and 18 times it, and that scaling keeps the edges is not a separate statement). That the OG has exactly 60 kite–kite edges (length 54 + 6√5) and the cut OG 60
triangle–pentagon edges (length 4) is proved in the library on the generated edge data (`og_card0`, `cog_card1`, with
`og_ned`, `cog_ned`, in `Packets/OGDehn.lean`); these lemmas are not compared. `rim_edges_all` is stated for the real
angle; whether some other edge has the same angle class modulo ℚπ as the hexagon rims is not stated. The names of the
faces (kites, hexagons, triangles, pentagons), and with them "kite–kite", "hexagon-rim" and "triangle–pentagon", and
the counts of 80 and 92 faces, are the paper's description of the two solids: no compared statement describes the
shape of a face or says that each listed inequality is a face.

Here `cHex = √((51 + 18√5)/109)`, `cTP = √((445 + 16√5)/545)`, `cKK = (80 + 9√5)/109`.

## Correspondence with the paper

| Paper #96 | Lean (`Challenge.lean`, namespace `ReadingTheVoids`) |
|---|---|
| Theorem 1, the OG | `og_dehn_ne_zero` (with the exact invariant `og_dehn`) |
| Theorem 1, the cut OG | `cutOG_dehn_ne_zero` (with the exact invariant `cutOG_dehn`) |
| Theorem 1 at any size and position | `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`, `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero` |
| Theorem 1 (abstract): "they share their 120 hexagon-rim edges"; proof: "the same 120 hexagon-rim edges" | `shared_rim_edges`, `rim_edges_all` |
| Theorem 1 (abstract): "the obstruction lives only on the edges" | `og_obstruction_on_edges`, `cutOG_obstruction_on_edges`, `og_dehn_on_edges`, `cutOG_dehn_on_edges` |

Not formalised: Theorem 2 (the room adaptors of the lattice packings and DICTO's Bull-horns OG adaptor carry minus the
OG's invariant, or a third of it) and the rest of the paper (waves, rooms, golden bricks, computed in floating point);
the paper's numerical evidence that the OG's angles are independent of those of the golden pieces.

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

`Packets/OGEdges.lean` proves, for every solid with edge data: scaled edge data (`IsEdgeData.smul`); each edge is an
exposed segment when the only corners on both of its faces are its two ends (`IsEdgeData.isExposed`, the linear function
`⟪n i + n j, ·⟫` of the edge's two face normals); different edges have different segments (`IsEdgeData.segment_inj`);
inside an edge the angle class is that of its two faces; and a point with a nonzero angle class lies on an edge when
every corner ends an edge (`IsEdgeData.mem_edge_of_edgeAngle_ne_zero`, from the Canon's `faceSet_edge` and
`faceSet_subset_corners`); and, in ℝ³, when the two face normals of every edge are linearly independent and the only corners on both faces of an
edge are its two ends, the edges of a given dihedral angle are the segments of the edges of that angle
(`IsEdgeData.edgesAtAngle_eq`: a point inside an exposed segment that is not a corner, where the directions span a
line, lies inside an edge, and an exposed segment through a point inside an edge is that edge; the real angle is π
minus the angle between the two face normals, the Canon's `wedgeAngle_two_planes`). For the two solids the conditions
are checked by `decide +kernel` on the codes (`og_ends2`, `cog_ends2`, `og_corner_edge`, `cog_corner_edge`; the
independence of the normals comes with the angle check, `og_angle`, `cog_angle`). Two lists of 120 edges, `rimOG` and
`rimCOG`, hold the OG's edges of class 1 and the cut OG's of class 0 (`rim_cls`), without repetition (`rim_lt`), and
every edge of the class is in its list (`rim_all`, `rimc_all`); they are matched end to end (`rim_same`): the OG's
corner codes are 19 times the cut OG's (scales 342 and 18), so at the paper's scale the segments coincide. Each edge's real angle is read from the Gram values of its face normals as `arccos(-c)`
(`angle_of_angOK`); the kite–kite and triangle–pentagon angles are not the hexagon-rim angle (`arccos_cKK_ne`,
`arccos_cTP_ne`: the squares of the cosines differ in ℚ(√5)).

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the fourteen statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Packets/OGDehn.lean` | the exact invariants and Theorem 1 |
| `Packets/OGEdges.lean` | the shared hexagon-rim edges (all of them) and the obstruction on the edges |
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

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The fourteen theorems depend only on the axioms `propext`,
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
