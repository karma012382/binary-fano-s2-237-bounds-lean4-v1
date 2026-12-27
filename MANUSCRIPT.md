# At most fifteen α-points in a binary q-Fano plane: a Lean 4 reduction to two finite searches

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 2026-12-27

## Abstract

The existence of a binary q-analog of the Fano plane is open. We prove in Lean 4 (v4.37.1, without Mathlib and without axioms) that two statements about its hyperplane sections, SB1 and SB2, imply that such a plane has at most 15 α-points and at least 112 non-α-points; the published upper bounds are 42 (Kurz), 22 (Braun) and 21 (Badalov). SB1 is Badalov's theorem that a section has at most 15 focal points. SB2 says that a spanning set of at least 10 focal points has at most 11 elements and that some nonzero functional is 1 on at most two of them; we establish it by an exhaustive computer search, which is included in the package. Under SB1 alone at least 2032 of the 2667 five-subspaces are not β-flats. Without any hypothesis Lean proves parts of Kurz's Lemma 3.2, that four explicit sections have exactly 11, 15, 15 and 11 focal points, and that the blocks of a design inside a hyperplane form a section. The proofs of SB1 and SB2 are not formalized; every theorem that uses them names them.

## 1. Introduction

Let `V = F_q⁷`. A q-analog of the Fano plane is a set `D` of 3-subspaces (blocks) of `V` such that every
2-subspace lies in exactly one block. Kiermaier [Ki] calls the existence question "arguably, the most
important open problem in the theory of q-analogs of designs" and notes that "it is undecided for every
single prime power value q ≥ 2"; Kurz [Ku] writes that "its existence is open for every prime power q".
The question goes back to Thomas [Th]; the first nontrivial q-Steiner system `S₂(2,3,13)` was
constructed by Braun, Etzion, Östergård, Vardy and Wassermann [BEOVW], and a binary q-Fano plane would
have an automorphism group of order at most 2 [BKN, KKW]. A point `P` is an α-point if the derived design
at `P` is a geometric (equivalently Desarguesian) line spread. Heden and Sissokho [HS] showed for `q = 2` that the
non-α-points meet every hyperplane, and Kiermaier [Ki] for `q` prime or even that every hyperplane
contains a non-α-point. For `q = 2` Kurz [Ku] proved that every hyperplane
section has at least 41 points that are not focal points of β-flats, and hence that the plane has at most 42 α-points, and
asked for the maximum number of β-flats (Problem 8.2). Braun [Br] proved at most 22 α-points, and
Badalov [Ba] at most 21. Badalov [Ba] proved, with an exhaustive computer search, that an abstract section has at most 15 focal points; Kurz's Appendix B section attains 15. The same maximum was stated on 18 November 2026 in an open pull request to the GitHub repository elder-plinius/V3R1T4S [V3], with SAT refutations whose proof files are not attached, and on 1 December 2026 in a Zenodo record of Z. He [He]. That record was removed from Zenodo on 18 December 2026, so its proof could not be read. For the total number of these points, versions 1 to 3 of Kurz's survey arXiv:2112.11766 stated the range 19 to 44, and version 4 (21 December 2026) states 15 to 22.

This work formalizes the objects and the steps from sections to designs, and proves the bound 15 for
α-points under the bound 15 for sections and a sharper bound for spanning focal sets. The two
hypotheses are Lean propositions `SB1` and `SB2`; each theorem that uses one takes it as an argument and
names it.

## 2. Definitions

Points of `F₂⁷` are the numbers `1, …, 127` (bit vectors), points of `F₂⁶` the numbers `1, …, 63`; a
functional `f` is a number and `dt f x` its value at `x`. A plane (`IsPlane N B`) is a list of seven
distinct nonzero points closed under sums of distinct points.

**Definition 1 (abstract section; Kurz, Definition 3.1).** `IsSection K`: `K` is a list of planes of
`F₂⁶`, every nonzero point lies on exactly five blocks, and two blocks at different positions of the list share at most one point (so no block is repeated).

**Definition 2 (β-flat, focal point; Kurz, Definitions 2.1 and 3.1).** `Focal K f P`: `1 ≤ f, P < 64` and every
block of `K` inside `ker f` passes through `P`. `IsFocus K P` and `IsBeta K f` are the projections.

**Definition 3 (design).** `IsDesign D`: `D` is a list of planes of `F₂⁷`, and two distinct points lie on
exactly one entry of `D` (so no block is repeated). `restrict D h` lists the blocks inside `ker h` in coordinates of `F₂⁶`.

**Definition 4 (α-point).** `IsAlpha D P`: for a point `1 ≤ P < 128`, every five-dimensional subspace containing two distinct blocks
through `P` contains at least five blocks through `P`. This says that the derived spread at `P` is
geometric, which is Kurz's definition of an α-point [Ku, Section 2.1]; geometric spreads are exactly the
Desarguesian ones.

**Definition 5 (β five-subspace).** `Beta5 D x y`: some point `P` of `ker x ∩ ker y` lies on every block
inside `ker x ∩ ker y`. A canonical pair is `1 ≤ x < y < x ⊕ y`; there is one for each five-dimensional
subspace of `F₂⁷`.

**Hypotheses.** `SB1`: in every abstract section a list of distinct focal points has length at most 15.
`SB2`: in every abstract section a list of at least 10 distinct focal points that spans `F₂⁶` has length
at most 11, and some nonzero functional takes the value 1 on at most two of its entries.

## 3. Results

Theorems that use only the definitions:

- `example_sections`, `example_betas`: four lists `section6D`, `section5D`, `section4D`, `section6Db` are
  abstract sections with exactly 11, 15, 15, 11 focal points and 11, 15, 15, 11 β-flats;
- `example_annihilators`: the functionals vanishing on all focal points are `{0}`, `{0, 32}`,
  `{0, 22, 32, 54}` and `{0}`, so the focal points span subspaces of dimensions 6, 5, 4, 6; the first
  and last carry the alternating form with rows `[4, 8, 1, 2, 0, 0]` and radical `{0, 16, 32, 48}`;
- `section6D_weights`, `section6Db_weights`: on these two spanning sets of 11 focal points the 63
  nonzero functionals take the value 1 on 2, 4, 6, 8 points for 4, 14, 36, 9 functionals;
- `sec_len`, `sec_ker5`, `focal_iff`, `focal_cover`, `focal_unique_f`, `focal_unique_P`: every section
  has 45 blocks, every five-subspace contains exactly 5 blocks, `ker f` is a β-flat with focal point
  `P` iff every block through `P` lies in `ker f`, these blocks cover `ker f`, and focal points and
  β-flats determine each other (parts of [Ku, Lemma 3.2]);
- `design_restriction_isSection`: for every hyperplane `h`, `restrict D h` is an abstract section;
- `alpha_point_isFocus`: an α-point in `ker h` is a focal point of `restrict D h` ([Ku, Lemma 2.2(c)]);
- `secB_sound`, `focalB_iff`, `isFocusB_iff`, `alphaB_iff`, `beta5B_iff`: soundness and equivalence of
  the Boolean tests used in the examples and counts.

Theorems with hypotheses:

- `alpha_le_15_of_SB1_SB2`: under `SB1` and `SB2`, a list of distinct α-points of a design has length
  at most 15;
- `nonalpha_ge_112_of_SB1_SB2`: under `SB1` and `SB2`, at least 112 of the 127 points are not α-points;
- `nonbeta_ge_2032_of_SB1`: there are 2667 canonical pairs, and under `SB1` at least 2032 of them are
  not β-flats.

The exact statements, with the 108 definitions they use, are in `STATEMENTS.txt`.

## 4. Proofs

### 4.1 Sections

In a section the 45 blocks follow from `63 · 5 = 7 · |K|`. A five-subspace containing `b` blocks
satisfies `31 · 5 = 7b + 3(45 − b)`, so `b = 5`. If the five blocks of `ker f` pass through `P`, their
other points partition the rest of `ker f`, so every block through `P` lies in `ker f`; this gives
`focal_iff`, `focal_cover` and the uniqueness statements. Two focal points of one `f` would put a line into five blocks; two distinct `f` for one `P` would put five blocks through `P` into a solid, which has only 15 points. The four examples are checked by Boolean tests
evaluated by the kernel (`decide +kernel`): `secB` for the section axioms, `focalB` for every pair
`(f, P)`, and list tests for the annihilators, the alternating form and the weights. `section4D` is the
section of [Ku, Appendix B].

### 4.2 From designs to sections

If `D` is a design and `h ≠ 0`, the blocks inside `ker h` are planes of `ker h ≅ F₂⁶`. A point `P` of
`ker h` lies on 21 blocks of `D`; each of the 31 lines through `P` in `ker h` lies on exactly one of
them, a block inside `ker h` contains three such lines and any other block one, so `3b + (21 − b) = 31`
and exactly `b = 5` blocks through `P` lie in `ker h`. Two blocks share no line. The coordinate change `Dh h` is linear and injective on `ker h`, so `restrict D h` is an
abstract section. If `P ∈ ker h` is an α-point, two blocks `B ≠ B'` through `P` inside `ker h` span a
five-subspace with at least five blocks through `P`, all inside `ker h`; this five-subspace is a β-flat
of the section with focal point `P`.

### 4.3 At most 15 α-points

Let `A` be a list of `n` distinct α-points and choose `h*` with the largest number `m` of α-points in
`ker h*`. Their images are `m` distinct focal points of the section of `h*`. For a hyperplane `g ≠ h*`
every point of `A` lies in exactly one or in all three of `ker h*`, `ker g`, `ker(h* ⊕ g)`, hence
`n + 2|A ∩ ker h* ∩ ker g| ≤ 3m`. In section coordinates: `n + 2 z(k) ≤ 3m` for every nonzero functional
`k`, where `z(k)` is the number of the `m` focal points killed by `k`.

- If `m ≤ 4`, some `k` kills all of them: `n ≤ m`.
- If `5 ≤ m ≤ 8`, some `k` kills five: `n ≤ 3m − 10 ≤ 14`.
- If `m = 9`, the functionals killing four chosen focal points form a space of dimension at least 2; of three of them, `k₁, k₂, k₁ + k₂` with `k₁, k₂` independent, each remaining point is killed by at least one, so one of them kills at least two of the other five, six in all: `n ≤ 27 − 12 = 15`.
- If `m ≥ 10` and the `m` images of α-points do not span, some `k` kills all: `n ≤ m ≤ 15` by `SB1`.
- If `m ≥ 10` and the `m` images of α-points span, `SB2` gives `m ≤ 11` and `k` with `z(k) ≥ m − 2`: `n ≤ m + 4 ≤ 15`.

The first three cases use no hypothesis. Since `D` has 127 points, at least `127 − 15 = 112` are not
α-points.

### 4.4 Five-subspaces that are not β-flats

Fix `x ≠ 0`. If `ker x ∩ ker y` is a β five-subspace of `D`, its image is a β-flat of the section of
`x`; under `SB1` (focal points and β-flats correspond, `focal_unique_f`, `focal_unique_P`) the section has at most 15 β-flats, and at most two `y` give the same functional on
`ker x`. So `x` lies in at most 30 ordered β pairs `(x, y)`. A five-subspace is `ker x ∩ ker y` for
exactly the six ordered pairs of distinct elements of `{x, y, x ⊕ y}`, so at most `127 · 30 / 6 = 635` of
the 2667 canonical pairs are β, and at least 2032 are not. This is the counting of [Ku, Corollary 6.12]
with 48 non-focal points per section in place of 41.

## 5. The hypotheses SB1 and SB2

`SB1` is Badalov's theorem [Ba] answering [Ku, Problem 8.2]; the proof reduces, by Kurz's focal polarity, to finite cases settled by exhaustive computer search.
For spanning focal sets the known upper bounds are 19 in the polarized case (Kurz [Ku, Theorem 5.7]), 17 (Braun [Br, Lemma 2]) and 13 (Badalov [Ba]); `SB2` is sharper, and the examples `section6D` and `section6Db` show that 11 spanning focal points occur.

For a focal point `p` let `G(p)` be its β-flat. The author's support for `SB2` is an exhaustive computer search, included in the package as
`search/sb2_search.c` with its output `search/sb2_search.log`. For focal points `p ≠ q`, `q ∈ G(p)`
holds iff `p` and `q` share a block, so the normals `a_p` of the β-flats `G(p)` satisfy
`a_p(q) = a_q(p)` and `a_p(p) = 0` and define an alternating form `B` on `F₂⁶` once the focal points
span it ([Ku, Lemmas 5.1, 5.3]). Its radical contains no focal point, and distinct focal points have
distinct normals, so rank 2 would allow at most three of them; with at least 10 the rank is 6 or 4.
All alternating forms of one rank are equivalent under `GL(6,2)`, so `B` is fixed: the standard
symplectic form for rank 6, and for rank 4 the form with radical `⟨16, 32⟩`. A spanning list of 12
or more focal points contains a spanning sublist of exactly 12, so it suffices to examine spanning
lists of 10, 11 and 12 focal points.

A vertex is a point `p` outside the radical together with five blocks through `p` that cover `p⊥`
and pairwise meet only in `p`, i.e. a line spread of `p⊥/p`. Two vertices are compatible if their
points differ and are not congruent modulo the radical, two distinct blocks never share a line, and
every block of one vertex that contains the point of the other vertex is also a block of the other vertex. A list of
focal points of a section, each with its five blocks, is a set of pairwise compatible vertices. For
rank 6 this graph has 3,528 vertices and 1,874,880 edges, for rank 4 it has 3,360 and 1,751,040.
Using the group of the form (orders 1,451,520 and 1,105,920), the first vertex of a clique is taken
from the orbit representatives and the second from the orbits of the stabilizer of the first; the
remaining vertices come from orbits of equal or larger index. Every clique of 10, 11 or 12 vertices
whose points span `F₂⁶` is tested for completion to a section by an exhaustive search that
enumerates all completions, with every point on exactly five blocks and no line on two blocks.

For rank 6 there are 717,760, 135,092 and 10,212 spanning cliques of sizes 10, 11 and 12, and none
completes. For rank 4 there are 931, 72 and 0. The 10- and 11-point cliques have 372 completions in
all (one section may arise from several cliques; they give 48 distinct sets of blocks), and every
completed section has exactly 11 focal points with the weight distribution of `section6D_weights`.
On every prescribed list of 10 or 11 focal points some nonzero functional takes the value 1 at most
twice. Hence `SB2` holds. As controls, the search recovers `section6D` and `section6Db` from their
focal points, and it refutes the two stronger statements "at most 10 entries" and "a functional that
is 1 on at most one entry". The two runs take about a minute on a desktop computer. The search is
not formalized, and no theorem depends on it: `SB1` and `SB2` enter only as hypotheses.

## 6. Formal verification

The Lean development has 20 modules, Lean 4.37.1 core only, built serially with
`autoImplicit=false` and `warningAsError=true`. `verify.py` runs `#print axioms` on all 1,091
declarations and traces every declaration directly (485 theorems, 0 axioms; compiler
auxiliaries are counted separately). The export is accepted by `leanchecker` and by `nanoda` with
`permitted_axioms []` (2,013 declarations). The statements of the 21 theorems and the
108 definitions they depend on are printed by Lean and compared with `STATEMENTS.txt`; the two
hypotheses are definitions of type `Prop`, so they appear there with their full text.
`verify.py --force-fail` plants faults one at a time (among them a weakened statement, a `sorry`, an
axiom, a changed literal in the export and a planted error in each row of the integer checker) and
checks that each one is rejected.

## 7. Independent integer checks

`check/integer_check.py` uses Python integers only and shares no code with the Lean development. It
compares `data/sections.json` with the lists in the Lean sources, checks the section axioms of the four
examples, recomputes all focal points and β-flats from the 63 × 63 pairs `(f, P)`, the dimensions of the
spans, the alternating form, its radical and the weight distributions, and the counts 2667, 635, 2032
and the case analysis of Section 4.3 (30,387 checks, `BAD=0`).
The search program of Section 5 is in `search/`; `verify.py` checks its file and the numbers of its log, and does not compile it.

## 8. Related work

Kiermaier [Ki] introduced the α-point approach and Kurz [Ku] abstract hyperplane sections.
Badalov [Ba] determined the maximum 15 of focal points, which was also stated in [V3] and [He] (Section 1); Braun [Br] proved at most 22 α-points and
checked part of his computation in Lean 4 [BrL]; Badalov [Ba] proved at most 21. The Lean project of
TheorySwampland [TS] proves at most 21 α-points and at least 106 non-α-points with Mathlib, depending on
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## AI-assisted research disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

- [Ba] E. Badalov, Extremal focal sets in binary hyperplane sections, figshare,
  doi:10.6084/m9.figshare.35185684.v1 (2026).
- [BEOVW] M. Braun, T. Etzion, P. R. J. Östergård, A. Vardy, A. Wassermann, Existence of q-analogs of
  Steiner systems, Forum Math. Pi 4 (2016) e7.
- [BKN] M. Braun, M. Kiermaier, A. Nakić, On the automorphism group of a binary q-analog of the Fano
  plane, European J. Combin. 51 (2016) 443–457.
- [Br] M. Braun, At most twenty-two alpha-points in a binary q-Fano plane, arXiv:2612.20612 (2026).
- [BrL] M. Braun, A Lean 4 check of the dense-section exclusion for binary q-Fano planes, Zenodo,
  doi:10.5281/zenodo.25150273 (2026).
- [He] Z. He, The exact maximum of focal flats in binary hyperplane sections, Zenodo, doi:10.5281/zenodo.24700452 (2026); removed from Zenodo on 2026-12-18.
- [V3] calgulbenkian, binary-q-fano-plane-s2-2-3-7: p3 is not reachable as stated (the alpha'-point maximum is 15), pull request #1169 to elder-plinius/V3R1T4S, GitHub, 18 November 2026 (open).
- [HS] O. Heden, P. A. Sissokho, On the existence of a (2,3)-spread in V(7,2), Ars Combin. 124 (2016)
  161–164.
- [Ki] M. Kiermaier, On α-points of q-analogs of the Fano plane, Des. Codes Cryptogr. 90 (2022)
  1335–1345, arXiv:2105.00365.
- [KKW] M. Kiermaier, S. Kurz, A. Wassermann, The order of the automorphism group of a binary q-analog
  of the Fano plane is at most two, Des. Codes Cryptogr. 86 (2018) 239–250.
- [Ku] S. Kurz, Alpha-points of a putative binary q-analog of the Fano plane, arXiv:2611.30333v1 (2026).
- [Th] S. Thomas, Designs over finite fields, Geom. Dedicata 24 (1987) 237–242.
- [TS] TheorySwampland, binary-q-fano-plane--lean, GitHub, commit a5ea7ee (2026).
