# Claims of the paper and of the Challenge header, and the theorems that prove them

Format: claim :: kind :: checked theorems :: why the statements establish the claim and not only instances of it.

- Theorem 1, the OG: DICTO's Ogdoecontahedron has a nonzero Dehn invariant :: structure :: ReadingTheVoids.og_dehn_ne_zero, ReadingTheVoids.og_paper_dehn_ne_zero :: the OG is the solution set ogSet of its 80 exact face inequalities over ℚ(√5) (the paper's corners times 342); dehnSet is the Dehn invariant defined from the set alone (Dehn Canon), not an edge sum supplied by hand; og_paper_dehn_ne_zero is the solid at the paper's scale
- Theorem 1, the cut OG: the cut OG has a nonzero Dehn invariant :: structure :: ReadingTheVoids.cutOG_dehn_ne_zero, ReadingTheVoids.cutOG_paper_dehn_ne_zero :: the cut OG is the solution set cogSet of its 92 exact face inequalities (the paper's corners times 18), with the same set-defined dehnSet
- The exact invariants (proof of Theorem 1): OG = 60 kite–kite edges at arccos(-cKK) + 120 hexagon-rim edges at arccos(-cHex); cut OG = 120 hexagon-rim edges at arccos(-cHex) + 60 triangle–pentagon edges at arccos(-cTP) :: structure :: ReadingTheVoids.og_dehn, ReadingTheVoids.cutOG_dehn :: equalities in ℝ ⊗[ℚ] (ℝ/ℚπ) of the set-defined invariant with two explicit edge terms each; the counts 60 and 120, the lengths and the angle classes are all in the statements
- Any size, any position, mirror images included :: structure :: ReadingTheVoids.og_similarCopy_dehn_ne_zero, ReadingTheVoids.cutOG_similarCopy_dehn_ne_zero :: for every set Q that is a positive scaling of the solid moved by any isometry of ℝ³ (IsSimilarCopy)

## Not formalised

The two solids share their 120 hexagon-rim edges: og_dehn and cutOG_dehn show 120 edges of each solid in the class arccos(-cHex), of the same length at the paper's scale (38√3(√5 - 1)/342 = 2√3(√5 - 1)/18); that they are the same segments is not stated in Lean.

The obstruction lives only on the edges: the proofs of og_dehn_ne_zero and cutOG_dehn_ne_zero use the hexagon-rim term (arccos(-cHex) is not a rational multiple of π, and each solid's two lengths are rationally independent); there is no separate Lean statement of this claim.
