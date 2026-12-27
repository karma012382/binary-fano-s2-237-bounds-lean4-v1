# At most fifteen α-points in a binary q-Fano plane: a Lean 4 reduction to two finite searches

The existence of a binary q-analog of the Fano plane is open. We prove in Lean 4 (v4.37.1, without Mathlib and without axioms) that two statements about its hyperplane sections, SB1 and SB2, imply that such a plane has at most 15 α-points and at least 112 non-α-points; the published upper bounds are 42 (Kurz), 22 (Braun) and 21 (Badalov). SB1 is Badalov's theorem that a section has at most 15 focal points. SB2 says that a spanning set of at least 10 focal points has at most 11 elements and that some nonzero functional is 1 on at most two of them; we establish it by an exhaustive computer search, which is included in the package. Under SB1 alone at least 2032 of the 2667 five-subspaces are not β-flats. Without any hypothesis Lean proves parts of Kurz's Lemma 3.2, that four explicit sections have exactly 11, 15, 15 and 11 focal points, and that the blocks of a design inside a hyperplane form a section. The proofs of SB1 and SB2 are not formalized; every theorem that uses them names them.

## The two hypotheses

- **`SB1`**: every abstract hyperplane section has at most 15 focal points. This is Badalov's answer to Kurz's Problem 8.2; his proof is computer-assisted and is not formalized here. The same maximum was stated in pull request #1169 of elder-plinius/V3R1T4S on GitHub (18 November 2026, SAT refutations, proof files not attached) and in a Zenodo record of Z. He (1 December 2026, removed on 18 December 2026).
- **`SB2`**: in every abstract section, a spanning list of at least 10 distinct focal points has at
  most 11 entries, and some nonzero functional takes the value 1 on at most two of them. This improves the spanning bounds of 19 in the polarized case (Kurz), 17 (Braun) and 13 (Badalov). It is established by an exhaustive computer search (manuscript, Section 5; `search/sb2_search.c` and its log), which is not formalized.

For rank 6 the graph has 3,528 vertices and 1,874,880 edges. Its 717,760, 135,092 and 10,212 spanning cliques tested at sizes 10, 11 and 12 yield no completion. For rank 4 the graph has 3,360 vertices and 1,751,040 edges. The corresponding counts are 931, 72 and 0. The 372 completions give 48 distinct sets of blocks. Each completed section has exactly 11 focal points.

Under `SB1` and `SB2`, every binary q-Fano plane has at most **15** α-points and at least **112**
non-α-points; under `SB1` alone, at least **2032** of its **2667** five-dimensional subspaces are not
β-flats. Neither hypothesis is proved in Lean; every theorem that uses one names it in its
type and in its name (`…_of_SB1_SB2`, `…_of_SB1`).

**Author:** Kangsu Kim (KΛRMA Research), ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151),
KARMA082@proton.me. 2026-12-27. **License:** MIT (see `LICENSE`).

**AI-assisted research disclosure:** Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## Theorems

All statements are about the definitions in `src/FanoSections/Sections/Definitions.lean`,
`src/FanoSections/Design/Restriction.lean` and `src/FanoSections/Design/Hypotheses.lean`.
`STATEMENTS.txt` holds the exact text of the theorems and of the 108 definitions they use, as
printed by Lean. The first eighteen theorems use only the definitions; the last three take the
hypotheses shown.

| Theorem | Statement |
|---|---|
| `example_sections` | four block lists `section6D`, `section5D`, `section4D`, `section6Db` are abstract sections; their focal points are exactly the lists `foci…` with 11, 15, 15, 11 distinct entries |
| `example_betas` | their β-flats are exactly the lists `betas…`, with 11, 15, 15, 11 distinct entries |
| `example_annihilators` | the functionals vanishing on all focal points are `{0}`, `{0,32}`, `{0,22,32,54}`, `{0}` (spans of dimension 6, 5, 4, 6); the first and last focal sets span `F₂⁶` and carry the alternating form with rows `[4,8,1,2,0,0]` and radical `{0,16,32,48}` |
| `section6D_weights` | the numbers of focal points of `section6D` on which a nonzero functional is 1 take the values 2, 4, 6, 8 for 4, 14, 36, 9 functionals |
| `section6Db_weights` | the same for `section6Db` |
| `sec_len` | every abstract section has 45 blocks |
| `sec_ker5` | every five-dimensional subspace `ker f` of `F₂⁶` contains exactly 5 blocks of a section |
| `focal_iff` | `ker f` is a β-flat with focal point `P` iff `P ∈ ker f` and every block through `P` lies in `ker f` |
| `focal_cover` | the blocks through a focal point `P` cover `ker f` |
| `focal_unique_f` | a focal point determines its β-flat |
| `focal_unique_P` | a β-flat determines its focal point |
| `secB_sound` | the Boolean test `secB` implies `IsSection` |
| `focalB_iff` | the Boolean test `focalB` is equivalent to `Focal` |
| `isFocusB_iff` | in a section, the Boolean test `isFocusB` is equivalent to `IsFocus` |
| `design_restriction_isSection` | the blocks of a binary q-Fano plane inside a hyperplane form an abstract section (in hyperplane coordinates) |
| `alpha_point_isFocus` | an α-point in a hyperplane is a focal point of that section (Kurz, Lemma 2.2(c)) |
| `alphaB_iff` | the Boolean test `alphaB` is equivalent to `IsAlpha` |
| `beta5B_iff` | the Boolean test `beta5B` is equivalent to `Beta5` |
| `alpha_le_15_of_SB1_SB2` | **under `SB1` and `SB2`**: a list of distinct α-points of a binary q-Fano plane has length at most 15 |
| `nonalpha_ge_112_of_SB1_SB2` | **under `SB1` and `SB2`**: at least 112 of the 127 points are not α-points |
| `nonbeta_ge_2032_of_SB1` | **under `SB1`**: there are 2667 canonical pairs (one for each five-dimensional subspace of `F₂⁷`), and at least 2032 of them are not β-flats |

### The definitions

- Points of `F₂⁷` (and of `F₂⁶`) are the numbers `1..127` (`1..63`); a functional `f` is a number,
  `dt f x` its value at `x`, and `ker f` for `f ≠ 0` is a hyperplane. `IsPlane N B`: `B` lists seven
  distinct nonzero points closed under sums of distinct points.
- `IsSection K` (Kurz, Definition 3.1): `K` is a list of planes of `F₂⁶`, every point lies on exactly
  five blocks, and two blocks share at most one point.
- `Focal K f P`: every block inside `ker f` passes through `P` (`ker f` is a β-flat with focal point
  `P`; Kurz, Definition 2.1). `IsFocus K P`: some `f` has `Focal K f P`. `IsBeta K f`: some `P` has
  `Focal K f P`.
- `IsDesign D`: `D` is a list of planes of `F₂⁷` and two distinct points lie on exactly one block
  (`S₂(2,3,7)`, a binary q-Fano plane). `restrict D h`: the blocks inside `ker h`, in coordinates of
  `F₂⁶`.
- `IsAlpha D P`: every five-dimensional subspace that contains two distinct blocks through `P`
  contains at least five blocks through `P`, i.e. the derived spread at `P` is geometric. Kurz
  (Section 2.1) defines an α-point by this condition; geometric spreads are exactly the Desarguesian
  ones.
- `SB1`, `SB2`: the hypotheses above (`src/FanoSections/Design/Hypotheses.lean`), stated as
  propositions about all abstract sections.

## How the proof works

**Sections.** The four example sections and their complete lists of focal points and β-flats are
checked by Boolean tests that the Lean kernel evaluates (`decide +kernel`), with soundness theorems
for each test. `section4D` is the section of Kurz's Appendix B; `section6D` and `section6Db` are
sections whose 11 focal points span `F₂⁶`, so 11 spanning focal points occur. The general facts
`sec_len` … `focal_unique_P` are parts of Kurz's Lemma 3.2.

**α ≤ 15 under `SB1`, `SB2`.** Let `A` be a set of `n` α-points and choose the hyperplane `h*` that
contains the most of them, `m`. Its α-points are distinct focal points of the section of `h*`. For every
other hyperplane `g`, each point of `A` lies in exactly one or in all three of `h*`, `g`, `h* + g`, so
`n + 2·|A ∩ h* ∩ g| ≤ 3m`. In section coordinates this holds for every nonzero functional `k`:
`n + 2·#{focal points killed by k} ≤ 3m`.

- `m ≤ 4`: some `k` kills all of them, so `n ≤ m`;
- `5 ≤ m ≤ 8`: some `k` kills five, so `n ≤ 3m − 10 ≤ 14`;
- If `m = 9`, the functionals killing four chosen focal points form a space of dimension at least 2; of three of them, `k₁, k₂, k₁ + k₂` with `k₁, k₂` independent, each remaining point is killed by at least one, so one of them kills at least two of the other five, six in all: `n ≤ 27 − 12 = 15`.
- `m ≥ 10`, not spanning: some `k` kills all, so `n ≤ m ≤ 15` by `SB1`;
- `m ≥ 10`, spanning: by `SB2`, `m ≤ 11` and some `k` is 1 on at most two, so `n ≤ m + 4 ≤ 15`.

The first three cases use no hypothesis. Then `127 − 15 = 112` gives the non-α bound.

**Non-β ≥ 2032 under `SB1`.** Fix a hyperplane `x`. A β-flat of the design inside `x` is a β-flat of
the section of `x`, which has at most 15 of them by `SB1`, and each comes from at most two functionals `y`; so
`x` lies in at most 30 ordered β pairs `(x, y)`. Each five-dimensional subspace is the kernel of
exactly six ordered pairs, so at most `127·30/6 = 635` canonical pairs are β-flats, and at least
`2667 − 635 = 2032` are not. This is Kurz's counting of Corollary 6.12 with 48 in place of 41.

## Relation to other work

- Kurz (arXiv:2611.30333v1) introduced abstract sections and β-flats, proved at least 41 nonfocal
  points per section, at most 42 α-points and at least 1736 non-β five-subspaces, and asked for the
  maximum number of β-flats (Problem 8.2); his Appendix B section has 15.
- Badalov (doi:10.6084/m9.figshare.35185684.v1) proved that 15 is the maximum (`SB1`), a value also stated in pull request #1169 of elder-plinius/V3R1T4S (18 November 2026) and in He's removed Zenodo record; Badalov also proved at most 13 focal points when they span, and at most 21
  α-points. Braun (arXiv:2612.20612) proved at most 22 α-points.
- The Lean project `binary-q-fano-plane--lean` of TheorySwampland on GitHub proves at most 21
  α-points and at least 106 non-α-points with Mathlib; its result file `research/alpha-point-bound-lean/work/RESULT.md` lists the axioms `propext`,
  `Classical.choice` and `Quot.sound`. Braun's Zenodo record 25150273 checks the dense-section
  exclusion of his proof in Lean 4.
- This package gives axiom-free Lean proofs of the statements above. Its contribution beyond the
  literature is the sharper spanning hypothesis `SB2` (supported by the author's search) and the
  resulting bound 15 under `SB1` and `SB2`.

## How to verify

Requirements: [elan](https://github.com/leanprover/elan) (it installs Lean 4.37.1 from
`lean-toolchain`), Python 3.8 or later. No Mathlib and no network access during the build.

```
python3 verify.py              # all checks (about 5 minutes)
python3 verify.py --force-fail # plants faults one at a time; must end with EXIT=1
```

`verify.py` checks the file list and `SHA256SUMS.txt`, builds the library serially from scratch, runs
`#print axioms` on every declaration (1,091 in all, none depends on an axiom), traces every
declaration directly, compares the printed statements with `STATEMENTS.txt`, exports the library and
checks it with `leanchecker` and with `nanoda` (`permitted_axioms []`, 2,013 declarations) when
they are installed, and runs the independent integer checker `check/integer_check.py`
(30,387 checks, `FloatOps=0`). It prints `EXIT=0` on success. `leanchecker` ships with Lean;
`nanoda` is at https://github.com/ammkrn/nanoda_lib (set `NANODA=/path/to/nanoda_bin`).

`verify.py` checks the log against the manuscript and README and both control sections against `data/sections.json`. It does not compile or run C.

To rerun the SB2 search: `cd search && gcc -O2 -o sb2_search sb2_search.c && ./sb2_search 6 && ./sb2_search 4` (about a minute; each run ends with `SB2 HOLDS`).

## Files

| Path | Content |
|---|---|
| `src/FanoSections/` | Lean sources (20 modules, core only) |
| `src/FanoSections/Design/Hypotheses.lean` | the hypotheses `SB1`, `SB2` (definitions only, no proofs) |
| `STATEMENTS.txt` | printed statements of the 21 theorems and the definitions they use |
| `check/integer_check.py` | independent integer checker (Python integers only) |
| `data/sections.json` | the four sections with their focal points and β-flats |
| `search/` | the SB2 search program, its log, two control sections and its README |
| `tools/` | Lean scripts used by `verify.py` (axiom scan, statements) |
| `MANUSCRIPT.md`, `MANUSCRIPT.tex` | the manuscript |
| `MANUSCRIPT.pdf` | the manuscript compiled from `MANUSCRIPT.tex` (Tectonic 0.17.0) |
| `SUMMARY_KO.md` | summary in Korean |
| `verify.py`, `SHA256SUMS.txt` | verification script, checksums |

## References

- S. Thomas, Designs over finite fields, Geom. Dedicata 24 (1987) 237–242.
- M. Braun, T. Etzion, P. R. J. Östergård, A. Vardy, A. Wassermann, Existence of q-analogs of Steiner
  systems, Forum Math. Pi 4 (2016) e7.
- M. Braun, M. Kiermaier, A. Nakić, On the automorphism group of a binary q-analog of the Fano plane,
  European J. Combin. 51 (2016) 443–457.
- M. Kiermaier, S. Kurz, A. Wassermann, The order of the automorphism group of a binary q-analog of the
  Fano plane is at most two, Des. Codes Cryptogr. 86 (2018) 239–250.
- O. Heden, P. A. Sissokho, On the existence of a (2,3)-spread in V(7,2), Ars Combin. 124 (2016)
  161–164.
- M. Kiermaier, On α-points of q-analogs of the Fano plane, Des. Codes Cryptogr. 90 (2022) 1335–1345,
  arXiv:2105.00365.
- S. Kurz, Alpha-points of a putative binary q-analog of the Fano plane, arXiv:2611.30333v1 (2026).
- [He] Z. He, The exact maximum of focal flats in binary hyperplane sections, Zenodo, doi:10.5281/zenodo.24700452 (2026); removed from Zenodo on 2026-12-18.
- [V3] calgulbenkian, binary-q-fano-plane-s2-2-3-7: p3 is not reachable as stated (the alpha'-point maximum is 15), pull request #1169 to elder-plinius/V3R1T4S, GitHub, 18 November 2026 (open).
- E. Badalov, Extremal focal sets in binary hyperplane sections, figshare,
  doi:10.6084/m9.figshare.35185684.v1 (2026).
- M. Braun, At most twenty-two alpha-points in a binary q-Fano plane, arXiv:2612.20612 (2026).
- M. Braun, A Lean 4 check of the dense-section exclusion for binary q-Fano planes, Zenodo,
  doi:10.5281/zenodo.25150273 (2026).
- TheorySwampland, binary-q-fano-plane--lean, GitHub, commit a5ea7ee (2026).
