# Reading the Voids, Theorems 1 and 2: the OG and the cut OG have nonzero Dehn invariants, their adaptors carry minus that invariant, or a third of it, and their angles are independent of the golden angles; the exact volumes of the OG and of the Bull-horns adaptor (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of **Theorems 1 and 2 of DICTO's paper *Reading the Voids: Spherical Waves, Harmonics
and Golden Bricks in the Gaps of a Packing*** (paper #96, Zenodo, version 4, DICTO DOI: 10.5281/zenodo.25417664), and a
proof of the independence of the angles for which the paper gives numerical evidence, and the exact volumes of the OG
and of DICTO's Bull-horns OG adaptor as Lebesgue measures.

Version 2 adds twenty-three theorems to the eight of version 1 (registered as PALOMAR-2026-12-21-000041), which are
unchanged:
- the rest of Theorem 1 (the paper: "they share their 120 hexagon-rim edges, and the obstruction lives only on the
  edges"): six theorems, module `Packets/OGEdges.lean`;
- Theorem 2 (the room adaptor of every lattice packing carries minus the solid's Dehn invariant, DICTO's Bull-horns OG
  adaptor minus a third of the OG's, and no dissection into pieces with rational angles exists), with the exact
  statements behind the paper's golden bricks and Golden Skin: twelve theorems, modules `Packets/Adaptor.lean`,
  `Packets/Voronoi.lean`, `Packets/BullHorns.lean`, `Packets/Theorem2.lean`;
- the angles of the OG and of the cut OG are independent of π, of the angles arccos(1/3) and arccos(1/√5) of the tetrahedron and the dodecahedron and of the paper's two golden
  angles: two
  theorems, module `Packets/OGIndependent.lean`. The paper gives numerical evidence for this (a search for integer
  relations); here it is proved;
- the exact volumes of the OG, of the cell of the body-centred double network and of the Bull-horns OG adaptor (the
  paper's 0.111898 is `(18728 − 6296√5)/41553`): three theorems, modules `Packets/BullVol.lean`,
  `Packets/VolCert.lean`, `Packets/GenVol.lean`, `Packets/Vol/`.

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

### Theorem 2

An adaptor is not convex, so its invariant is read near each point: `dehnLocal`, from DICTO's *The Dehn Canon*,
version 2 (module `Packets/Canon/Dehn11Union.lean`). The cone at `x` is the set of directions that stay in the set for
a short way (`ltcone`), its line is the set of directions along which the cone is unchanged by translation
(`invSpace`), and the angle is the same sector share. For a convex polytope (`IsPoly`: a bounded intersection of
finitely many closed half-spaces) `dehnLocal` is `dehnSet` (`dehnLocal_convex`). `voronoi S p` is the set of points at
least as near to `p` as to every point of `S`; `latticeOf b` is the lattice of the whole-number combinations of a
basis `b` of ℝ³; `roomAdaptor b c P` is the Voronoi cell of the room centre `c` among the centres `c + l` minus the
open solids `l +ᵥ P`, `l` in the lattice.

- `voronoi_lattice`: for every lattice and every centre, the Voronoi cell is a convex polytope of Dehn invariant zero
  whose lattice translates cover space with pairwise disjoint interiors.
- `roomAdaptor_dehn` (**Theorem 2, lattice packings**): if the lattice translates of a convex polytope `P` have
  pairwise disjoint interiors, then `dehnLocal (roomAdaptor b c P) = -dehnSet P`, for every room centre `c`.
- `og_roomAdaptor_dehn`, `cutOG_roomAdaptor_dehn`: for every lattice packing of a similar copy `Q` of the OG, or of
  the cut OG, the room adaptor has invariant `-dehnSet Q`, and it is not zero. The statement holds for every lattice,
  so also for the densest lattice the paper finds numerically, whatever its exact basis.
- `og_network_packing`: in the body-centred double network, at the scale of `ogSet`, the OGs sit at the sites
  `bullH · (i, j, k)`, `i`, `j`, `k` whole numbers all even or all odd (`bccSites`), `bullH = 76 + 76√5` (342 times
  the paper's `a/2 = 4φ/9`); the OGs at different sites have disjoint interiors (stated for the site 0 and any other site;
  the sites are closed under differences).
- `bullHorns_dehn` (**Theorem 2, the Bull-horns OG adaptor**): the holes (`bccHoles`) are the other points
  `bullH · (i, j, k)`; `bullHorns` is the Voronoi cell of the hole `(bullH, 0, 0)` among all holes minus the open OGs;
  `dehnLocal bullHorns = -((1/3) • dehnSet ogSet)`, and it is not zero.
- `no_zero_dissection`, `no_rational_dissection` (**no dissection**): a set with `dehnLocal ≠ 0` is no finite union,
  with pairwise disjoint interiors, of convex polytopes of Dehn invariant zero; in particular of convex polytopes all
  of whose dihedral angles are rational multiples of π (the angle class `edgeAngle` of each piece is zero at every
  point). `brick_dehn_zero`: every similar copy of the
  prolate or oblate golden rhombohedron, of the cube or of the rhombic dodecahedron has Dehn invariant zero (the
  Canon's values). So an adaptor of the OG or of the cut OG (the three theorems above) is no finite union of such
  bricks with pairwise disjoint interiors, whatever share of its volume they fill: `no_zero_dissection` with
  `brick_dehn_zero`, and with the fact that a similar copy of a convex polytope is one (`IsPoly.similarCopy`, library,
  not compared).
- `skin_dehn` (the Golden Skin, for every cluster): a finite cluster of convex polytopes of Dehn invariant zero, with
  pairwise disjoint interiors, that covers a convex polytope `P`, minus the open `P`, has invariant `-dehnSet P`.
- `roomAdaptor_fills`: the lattice translates of the room adaptor, with the open solids, cover space. This is the
  covering half only. That the parts do not overlap is not a separate statement: each translate of the adaptor lies in
  the translate of the Voronoi cell, whose interiors are disjoint by `voronoi_lattice`, and by its definition contains
  no point of an open solid.

### The angles

- `og_angles_independent`: if `a · arccos(-cKK) + b · arccos(-cHex) + c · arccos(1/3) + d · arccos(1/√5)
  + e · arccos((3 - √5)/√(3(10 - 2√5))) + f · arccos((τ + 1)/(√3 √(τ + 2)))`, `τ = (1 + √5)/2`, with rational
  `a`, …, `f`, is a rational multiple of π, then `a = 0` and `b = 0`. The first two angles are the OG's (kite–kite and
  hexagon rim); `arccos(1/3)` is the dihedral angle of the regular tetrahedron; `arccos(1/√5)` is π minus that of the
  dodecahedron; the fifth angle is the paper's δ (its cosine equals `(τ - 1)/(√3 √(τ + 2))`: `cB_eq_delta` in the
  library) and the sixth the paper's β, the angles of the golden pieces.
- `cutOG_pentagon_angle_independent`: the same for the pentagon-edge angle `arccos(-cTP)` of the cut OG alone, against
  π and the last four angles (the hexagon-rim angle is common to the two solids and is in the first statement).
  "Independent" means: no combination with rational coefficients that is a rational multiple of π has a nonzero
  coefficient on these angles; the first statement has the OG's two angles together. The pentagon-edge angle is not
  independent of the OG's kite–kite angle: `2 · arccos(−cTP) + arccos(1/√5) + arccos(−cKK)` is an odd multiple of π
  (`tp_relation`, library, not compared); a joint statement for the cut OG's two angles is not compared.

### The volumes

The volume is Mathlib's Lebesgue measure `MeasureTheory.volume` on `R3 = EuclideanSpace ℝ (Fin 3)`, applied to the
sets themselves; the values are `ENNReal.ofReal` of the real numbers below.

- `og_volume`: `volume ogSet = 32230080√5 − 25992000`, and at the paper's scale
  `volume (342⁻¹ • ogSet) = (1240√5 − 1000)/1539` ≈ 1.151868.
- `bcc_cell_volume`: the Voronoi cell of the hole `(bullH, 0, 0)` among all holes has volume `(4/3) bullH³`.
- `bullHorns_volume` (**the volume of the Bull-horns OG adaptor**):
  `volume bullHorns = (4 bullH³ − (32230080√5 − 25992000))/3`, a third of the volume `4 bullH³` of the network per OG
  less the volume of the OG, and at the paper's scale `volume (342⁻¹ • bullHorns) = (18728 − 6296√5)/41553` ≈ 0.111898,
  the value the paper gives in decimals.

The paper's share of space filled by the OGs in this network, 77.4%, is the quotient of the volume of the OG by
`4 bullH³`, three times the cell of `bcc_cell_volume` (0.77433…); the quotient is not a separate compared statement,
and that there are three cells per OG is proved in the library (`sum_inter_OGs`, `hole_decomp`), not compared.

## Correspondence with the paper

| Paper #96 | Lean (`Challenge.lean`, namespace `ReadingTheVoids`) |
|---|---|
| Theorem 1, the OG | `og_dehn_ne_zero` (with the exact invariant `og_dehn`) |
| Theorem 1, the cut OG | `cutOG_dehn_ne_zero` (with the exact invariant `cutOG_dehn`) |
| Theorem 1 at any size and position | `og_similarCopy_dehn_ne_zero`, `cutOG_similarCopy_dehn_ne_zero`, `og_paper_dehn_ne_zero`, `cutOG_paper_dehn_ne_zero` |
| Theorem 1 (abstract): "they share their 120 hexagon-rim edges"; proof: "the same 120 hexagon-rim edges" | `shared_rim_edges`, `rim_edges_all` |
| Theorem 1 (abstract): "the obstruction lives only on the edges" | `og_obstruction_on_edges`, `cutOG_obstruction_on_edges`, `og_dehn_on_edges`, `cutOG_dehn_on_edges` |
| Theorem 2, the room adaptor of a lattice packing of the OG or the cut OG | `og_roomAdaptor_dehn`, `cutOG_roomAdaptor_dehn` (from `roomAdaptor_dehn`, `voronoi_lattice`) |
| Theorem 2, DICTO's Bull-horns OG adaptor in the body-centred double network | `bullHorns_dehn` (with `og_network_packing`) |
| Theorem 2, "never zero"; no dissection into golden rhombohedra, cubes or pieces with rational angles | the `≠ 0` parts of the three theorems above; `no_zero_dissection`, `no_rational_dissection`, `brick_dehn_zero` |
| Golden bricks never fill an adaptor; the Golden Skin | `no_zero_dissection` with `brick_dehn_zero`; `skin_dehn` |
| The adaptor and the solids fill space | `roomAdaptor_fills` (they cover space), with `voronoi_lattice` (the cells' interiors are disjoint) |
| "Rebuilt from its definition (volume 0.111898)", DICTO's Bull-horns adaptor | `bullHorns_volume` (exact: `(18728 − 6296√5)/41553`), with `og_volume`, `bcc_cell_volume` |
| "no [integer relation] between β, δ, π and any of the OG's angles … or the cut OG's pentagon edge" (numerical in the paper) | `og_angles_independent`, `cutOG_pentagon_angle_independent` (proved) |

What stays numerical in the paper, and why (not formalised):
- The wave fields, the harmonics and the counts of their critical points: readings of functions sampled on a grid; the
  paper states them as computed values, not as exact statements.
- The densest lattice packing of the cut OG (density 0.776244): a lattice found by numerical optimisation, with no
  exact basis and no proof that it is densest. Theorem 2 is proved for every lattice, so it holds for this one.
- The shares of volume filled by golden bricks, the numbers of bricks, and the thickness of the Golden Skin at each
  size: outputs of a greedy growth with floating-point overlap tests, which depend on the run. The exact statements
  behind them are proved: the fill is never complete and the skin carries minus the solid's invariant.
- The volume of the DICTO Void Keeper (0.326555) and the densities 0.776244 and 77.6% / 22.4% of the cut-OG packing:
  floating-point values for the lattice found by numerical optimisation, which has no exact basis; the paper lists the
  exact form of the Void Keeper as open. No exact value is given here.
- The OG density 0.5633 on the scaled golden rhombohedral lattice of the Golden Skin: a decimal in the paper, whose
  text does not give the scale of the lattice exactly; not formalised.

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

`Packets/Adaptor.lean` proves the general step of Theorem 2 in any Euclidean space of dimension 3. The cells of the
arrangement of finitely many planes are convex polytopes with disjoint interiors, so a finite union of polytopes `C k`
minus the open polytopes `Q i` is a finite union of cells, and the Canon's `dehnLocal_iUnion` and `dehnSet_dissection`
give `dehnLocal ((⋃ C k) \ ⋃ interior (Q i)) = Σ dehnSet (C k) − Σ dehnSet (C k ∩ Q i)` (`dehnLocal_diff`). When the
`C k` tile under a group of translations with finitely many elements in every ball, the parts `C k ∩ (l + P)`, moved
back by `−l`, dissect `P` (`dehnSet_exchange`, `dehnLocal_diff_subgroup`): the cells minus the solids carry
`Σ dehnSet (C k) − dehnSet P`. Two tilings of space by the same translations have the same total invariant
(`dehnSet_two_tilings`). `Packets/Voronoi.lean`: the Voronoi cell `V` of a lattice `L` is a polytope (finitely many
lattice points matter), its translates tile, and `2V` is the Voronoi cell of `2L`; `V` tiles under `2L` with 8
translates and `2V` with one, so `8 · dehnSet V = dehnSet (2V) = 2 · dehnSet V`, and `dehnSet V = 0`
(`voronoi_dehn_zero`). `Packets/BullHorns.lean`: an OG lies in `|x i| ≤ 228 < bullH` and in
`±x 0 ± x 1 ± x 2 ≤ (3/2) bullH` (bounds read from its faces by certificates checked by `decide +kernel`), so the OGs
at the sites do not overlap; the cell of the hole `(bullH, 0, 0)` is the solid `|x 1|, |x 2| ≤ bullH/2`,
`|x 0 − bullH| + |x 1| ≤ bullH`, `|x 0 − bullH| + |x 2| ≤ bullH` (`cell0_eq`), whose face normals are among those of
the cube and the rhombic dodecahedron, so its invariant is zero (the Canon's `dehnSet_sol_eq_zero_of_rational`); the
holes are the translates by the sites of three holes, so the three adaptors together carry `−dehnSet ogSet`; the
rotation `(x, y, z) ↦ (z, x, y)` keeps the OG (`rot3_og`, on the face codes), the sites and the holes and carries
each adaptor to the next, and rigid motions keep `dehnLocal` (`dehnLocal_image`).

`Packets/BullVol.lean` proves the volumes. A solid `sol n b` with codes in ℤ[√5], the origin inside, and a face-fan
certificate (`ZFan`, `Packets/VolCert.lean`: the corners of each face in order, the face across each edge with a
multiplier, orientation and convexity of each fan) is the union of the tetrahedra spanned by the origin and the fan
triangles of its faces, which meet only in planes; so its volume is a sixth of the sum of the fan determinants
(`volume_sol_of_zfan`, from `DictoNesting.volume_polyP` in `Packets/Vol/VolFan.lean`, the theorem of the Lean
development of DICTO's paper *The DICTO Hecatogdoecontahedron*, carried from `Fin 3 → ℝ` to `R3` by Mathlib's `PiLp.volume_preserving_ofLp`; the
tetrahedron's volume `|det|/6` comes from Mathlib's volume of the ball of the sum norm). The certificates of the OG
(80 faces, 102 corners, the codes of `Packets/GenOG.lean`) and of the cell of the network (12 faces, 10 corners) are
generated by `scripts/gen_vol.py` into `Packets/GenVol.lean` and checked by `decide +kernel`. For the adaptor: the
cells of the holes are the translates by the sites of three cells; they cover space, and two different cells, being
convex with disjoint interiors, meet in a set of volume zero (Mathlib's `Convex.addHaar_frontier`). So the volume of
the open OG is the sum over all cells of the volume of its part in the cell (`tiling_sum`); moving each part back by
its site, this is the sum over the three cells of the volume of the open OGs of the network in the cell
(`sum_inter_OGs`; the OGs do not overlap, `og_bcc_packing`). The rotation `(x, y, z) ↦ (z, x, y)` keeps volumes and
the network and carries each cell to the next, so the open OGs fill `vol OG / 3` of each cell, and the adaptor has
the volume of the cell less that. No list of the OGs that meet the cell is needed.

`Packets/OGIndependent.lean` proves the independence of the angles with `E θ = exp(iθ)`. After clearing denominators
a relation is a product of whole powers of `E(N1)`, `E(2 N2)`, `E(T)`, `E(A)`, `E(2δ)`, `E(2β)` equal to 1. These
numbers are exact: `E(N1)`, `E(A)`, `E(2δ)`, `E(2β)` lie in ℚ(√5)(i), `E(2 N2)` in ℚ(√5)(√3 i), `E(T)` in ℚ(√2 i). Since
√2, √3, √6 are not in ℚ(√5), comparing real and imaginary parts makes the power of `E(2 N2)` equal to ±1, hence the
power 0 (`hex_not_ratPi`), and leaves a relation in ℚ(√5)(i). There `(17 − 6√5) E(N1) = (−10 + 3√5) + (−12 + 6√5) i`
and `17 − 6√5` divides 109: under the ring map ℤ[√5][i] → ℤ/109 with `√5 ↦ 21`, `i ↦ 76`, the number `17 − 6√5` goes
to 0 and the numerators of the other factors to nonzero classes, so the power of `E(N1)` is 0 (`no_rel`). For the cut
OG, `2 · arccos(−cTP) + arccos(1/√5) + arccos(−cKK)` is an odd multiple of π (`tp_relation`).

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the thirty-one statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `Packets/OGDehn.lean` | the exact invariants and Theorem 1 |
| `Packets/OGEdges.lean` | the shared hexagon-rim edges (all of them) and the obstruction on the edges |
| `Packets/OGAngles.lean` | the three angle classes; `arccos(-cHex)` is not a rational multiple of π |
| `Packets/Adaptor.lean` | cells minus solids, reassembly by translations, two tilings, rigid motions keep `dehnLocal` |
| `Packets/Voronoi.lean` | Voronoi cells of a lattice: polytope, tiling, Dehn invariant zero; Theorem 2 for lattice packings |
| `Packets/BullHorns.lean` | the body-centred double network and Theorem 2 for the Bull-horns OG adaptor |
| `Packets/Theorem2.lean` | Theorem 2 for the OG and the cut OG, no dissection, the bricks, the skin |
| `Packets/OGIndependent.lean` | the independence of the angles |
| `Packets/BullVol.lean` | the volumes of the OG, of the cell and of the Bull-horns OG adaptor |
| `Packets/VolCert.lean` | the volume of a coded solid from a face-fan certificate |
| `Packets/GenVol.lean` | generated certificates of the OG and of the cell (`scripts/gen_vol.py`, `scripts/gen_vol.tpl`) |
| `Packets/Vol/` | three modules of the Lean development of DICTO's paper *The DICTO Hecatogdoecontahedron* (`VolCorner`, `VolTet`, `VolFan`: the tetrahedron and the face-fan volume theorem; its directory `DictoNesting/`, commit `5964ed46dd0e92d0465540df5479d48be4ae77af`), proofs unchanged, imports reading `Packets.Vol` |
| `Packets/GenOG.lean`, `Packets/GenCutOG.lean` | generated solids and edge data |
| `Packets/OGBase.lean`, `Packets/Exact.lean` | exact codes in ℤ[√d] and their evaluation |
| `Packets/Canon/` | 26 modules of DICTO's Dehn Canon: 25 unchanged from its registered commit except that their imports read `Packets.Canon`, and `Dehn11Union.lean` from its version 2 (see below) |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |

The Dehn Canon (https://github.com/DICTOR-Master/dehn-canon-lean, commit `9ea20f6dfd64fc3f10f64b1fb59a754a77e5cf57`,
Palomar PALOMAR-2026-11-20-000003) is included in `Packets/Canon/` rather than required as a Git dependency: its
repository has its own root modules `Challenge` and `Solution`, which would shadow this entry's.
`Packets/Canon/Dehn11Union.lean` is the Canon's module `DehnCanon/Dehn11Union.lean` at commit
`5839a825f67e59e524db5bc7223d284ccb379eee` (the invariant read near each point and its additivity over finite unions),
without its two edge-sum theorems, which need a further Canon module. The same 25 modules and
`Packets/Exact.lean` are in DICTO's entry *Dehn Packets* (https://github.com/DICTOR-Master/dehn-packets-lean, Palomar
PALOMAR-2026-11-26-000007).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The thirty-one theorems depend only on the axioms `propext`,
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
Niven's theorem) is used for the angle step. The body-centred double network and the Bull-horns OG adaptor are
DICTO's. Voronoi cells are G. Voronoi's (J. reine angew. Math. 134, 1908). That a function additive under cuts is
additive over dissections is classical (H. Hadwiger); it is used through the Canon. The independence of the angles is
proved by the method of J. H. Conway, C. Radin and L. Sadun (On angles whose squared trigonometric functions are
rational, Discrete Comput. Geom. 22, 1999): numbers on the unit circle read at a prime, here a prime of ℚ(√5) above
109. The face-fan volume theorem and the form
of its certificate are those of the Lean development of DICTO's paper *The DICTO Hecatogdoecontahedron* (paper #34a,
DICTO DOI: 10.5281/zenodo.23483440), where the same solid's volume is proved in another frame and scale
(`volume_o`: (1395√5 − 1125)/152, which is (9/4)³ times the value of `og_volume` at the paper's scale); Mathlib's `MeasureTheory.volume_sum_rpow_lt`, `Measure.addHaar_image_linearMap`, `Convex.addHaar_frontier`,
`measure_iUnion₀` and `LinearIsometryEquiv.measurePreserving` carry the measure steps.
Mathlib: `Zsqrtd` (the ring ℤ[√5] and its maps), `ZMod`, `Complex.exp_eq_one_iff`, `irrational_sqrt_natCast_iff`,
`Metric.finite_isBounded_inter_isClosed`.

## Papers

- DICTO, *Reading the Voids: Spherical Waves, Harmonics and Golden Bricks in the Gaps of a Packing* (paper #96), Zenodo,
  version 4, DICTO DOI: 10.5281/zenodo.25417664.
- DICTO, *The Dehn Canon: Hilbert's Third Problem, Machine-Checked*, Zenodo, DICTO DOI: 10.5281/zenodo.24383552.
- DICTO, *The DICTO Hecatogdoecontahedron* (paper #34a), Zenodo, version 2, DICTO DOI: 10.5281/zenodo.23483440.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
