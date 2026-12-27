import FanoSections.Design.NonBetaCount
import FanoSections.Sections.Examples

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Main theorems

**Theorems about sections** (no hypotheses beyond the definitions): the structure of an abstract section
(`Sections/Structure.lean`), four explicit sections with complete lists of focal points and β-flats, the
restriction of a binary q-Fano plane to a hyperplane, and the passage from α-points to focal points.

**Theorems with hypotheses.** The three global bounds take `SB1` and `SB2` as explicit arguments, and their
names end in the hypotheses they use:

* `SB1` : in every abstract section a list of distinct focal points has length at most 15;
* `SB2` : in every abstract section a spanning list of at least 10 distinct focal points has length at most 11
  and some nonzero functional is 1 on at most two of its entries.

`SB1` and `SB2` are propositions defined in `Design/Hypotheses.lean`.  They are supported by an exhaustive
computation described in the manuscript and are not proved in Lean.  The hypothesis `IsDesign D` says that
`D` is a binary q-Fano plane; whether one exists is an open problem. -/

namespace FanoSections

/-! ## 1. Theorems about sections -/

/-- Four block lists are abstract sections.  The complete lists of their focal points have
    11, 15, 15 and 11 different members. -/
theorem example_sections :
    IsSection section6D ∧ IsSection section5D ∧ IsSection section4D ∧ IsSection section6Db ∧
    (∀ P, IsFocus section6D P ↔ inB P foci6D = true) ∧
    (∀ P, IsFocus section5D P ↔ inB P foci5D = true) ∧
    (∀ P, IsFocus section4D P ↔ inB P foci4D = true) ∧
    (∀ P, IsFocus section6Db P ↔ inB P foci6Db = true) ∧
    (Dist foci6D ∧ foci6D.length = 11 ∧
     Dist foci5D ∧ foci5D.length = 15 ∧
     Dist foci4D ∧ foci4D.length = 15 ∧
     Dist foci6Db ∧ foci6Db.length = 11) :=
  ⟨section6D_isSection, section5D_isSection, section4D_isSection, section6Db_isSection,
   section6D_isFocus_iff, section5D_isFocus_iff, section4D_isFocus_iff, section6Db_isFocus_iff, foci_length⟩

/-- The same for β-flats: 11, 15, 15 and 11. -/
theorem example_betas :
    (∀ f, IsBeta section6D f ↔ inB f betas6D = true) ∧
    (∀ f, IsBeta section5D f ↔ inB f betas5D = true) ∧
    (∀ f, IsBeta section4D f ↔ inB f betas4D = true) ∧
    (∀ f, IsBeta section6Db f ↔ inB f betas6Db = true) ∧
    (Dist betas6D ∧ betas6D.length = 11 ∧
     Dist betas5D ∧ betas5D.length = 15 ∧
     Dist betas4D ∧ betas4D.length = 15 ∧
     Dist betas6Db ∧ betas6Db.length = 11) :=
  ⟨section6D_isBeta_iff, section5D_isBeta_iff, section4D_isBeta_iff, section6Db_isBeta_iff, betas_length⟩

/-- The functionals vanishing on all focal points: 1, 2, 4 and 1 of them, which are the annihilators of
    subspaces of dimensions 6, 5, 4 and 6.  The focal points of the first and last example span F₂⁶, and
    both carry the alternating form with rows `[4,8,1,2,0,0]` and radical `{0,16,32,48}`. -/
theorem example_annihilators :
    AnnList section6D [0] ∧ AnnList section5D [0, 32] ∧ AnnList section4D [0, 22, 32, 54] ∧
    AnnList section6Db [0] ∧ Spans section6D ∧ Spans section6Db ∧
    FormWit section6D [4, 8, 1, 2, 0, 0] [0, 16, 32, 48] ∧
    FormWit section6Db [4, 8, 1, 2, 0, 0] [0, 16, 32, 48] :=
  ⟨section6D_ann, section5D_ann, section4D_ann, section6Db_ann, section6D_spans, section6Db_spans,
   section6D_form, section6Db_form⟩

/-- The hyperplane sections of a binary q-Fano plane are abstract sections. -/
theorem design_restriction_isSection {D : List (List Nat)} (hD : IsDesign D) {h : Nat} (h1 : 1 ≤ h)
    (h2 : h < 128) : IsSection (restrict D h) := restrict_sec hD h1 h2

/-- An α-point is a focal point of every hyperplane section through it. -/
theorem alpha_point_isFocus {D : List (List Nat)} (hD : IsDesign D) {P h : Nat} (hP : IsAlpha D P)
    (h1 : 1 ≤ h) (h2 : h < 128) (hPh : dt h P = 0) : IsFocus (restrict D h) (Dh h P) :=
  alpha_focus hD hP h1 h2 hPh

/-! ## 2. Global bounds under the hypotheses `SB1` and `SB2` -/

/-- **Conditional on `SB1` and `SB2`.** A binary q-Fano plane has at most 15 different α-points. -/
theorem alpha_le_15_of_SB1_SB2 (H1 : SB1) (H2 : SB2) {D : List (List Nat)} (hD : IsDesign D) {A : List Nat}
    (hA : Dist A) (hα : ∀ P, inB P A = true → IsAlpha D P) : A.length ≤ 15 :=
  alpha_le_15 H1 H2 hD hA hα

/-- **Conditional on `SB1` and `SB2`.** At least 112 of the 127 points are not α-points
    (`alphaB_iff` identifies the test `alphaB` with `IsAlpha`). -/
theorem nonalpha_ge_112_of_SB1_SB2 (H1 : SB1) (H2 : SB2) {D : List (List Nat)} (hD : IsDesign D) :
    112 ≤ cnt (fun P => !Nat.beq P 0 && !alphaB D P) 128 := nonalpha_ge_112 H1 H2 hD

/-- **Conditional on `SB1`.** Among the 2667 canonical pairs, which represent the five-dimensional subspaces
    of F₂⁷, at least 2032 are not β-flats (`beta5B_iff` identifies the test `beta5B` with `Beta5`). -/
theorem nonbeta_ge_2032_of_SB1 (H1 : SB1) {D : List (List Nat)} (hD : IsDesign D) :
    DS canon = 2667 ∧ 2032 ≤ DS (fun x y => canon x y && !beta5B D x y) :=
  ⟨canon_total, nonbeta_ge_2032 H1 hD⟩

end FanoSections
