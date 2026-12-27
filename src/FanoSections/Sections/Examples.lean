/-
  Four explicit sections, checked by the kernel.
  * `section6D`, `section6Db` : 11 focal points spanning F₂⁶
  * `section5D` : 15 focal points spanning a five-dimensional subspace
  * `section4D` : the section printed in Appendix B of Kurz's paper, 15 focal points spanning dimension 4
  * complete lists of focal points and of β-flats, annihilators of the focal points, and for the two
    six-dimensional examples the alternating form with radical `{0,16,32,48}` and the weight frequencies
-/
import FanoSections.Sections.CheckerTools
import FanoSections.Sections.ExampleData

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-! ## 1. General tools -/

/-- The β-flat test (the blocks inside `ker f` are selected first). -/
def betaB (K : List (List Nat)) (f : Nat) : Bool :=
  Nat.ble 1 f && Nat.ble (f + 1) 64 &&
    anyN (fun P => Nat.ble 1 P && allL (inB P) (filtL (inKerB f) K)) 64

theorem betaB_iff {K : List (List Nat)} {f : Nat} : betaB K f = true ↔ IsBeta K f := by
  constructor
  · intro h
    have h1 := and_true_split h
    have h2 := and_true_split h1.1
    obtain ⟨P, hP, hP'⟩ := anyN_sound h1.2
    have hP'' := and_true_split hP'
    refine ⟨P, Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2, Nat.le_of_ble_eq_true hP''.1, hP,
      fun B hB hk => ?_⟩
    exact allL_sound hP''.2 B (mem_filtL.mpr ⟨hB, inKerB_iff.mpr hk⟩)
  · intro ⟨P, a1, a2, a3, a4, a5⟩
    show (Nat.ble 1 f && Nat.ble (f + 1) 64 && anyN _ 64) = true
    rw [Nat.ble_eq_true_of_le a1, Nat.ble_eq_true_of_le a2]
    refine anyN_of a4 ?_
    show (Nat.ble 1 P && allL (inB P) (filtL (inKerB f) K)) = true
    rw [Nat.ble_eq_true_of_le a3]
    exact allL_of (fun B hB => by
      have := mem_filtL.mp hB
      exact a5 B this.1 (inKerB_iff.mp this.2))

theorem inB_lt_of {L : List Nat} (hL : allL (fun x => Nat.ble (x + 1) 64) L = true) {x : Nat}
    (hx : inB x L = true) : x < 64 :=
  Nat.le_of_ble_eq_true (allL_sound hL x (inB_true_iff_mem hx))

/-- Checking a complete list of focal points. -/
theorem foci_of_check {K : List (List Nat)} {L : List Nat} (hK : IsSection K)
    (hL : allL (fun x => Nat.ble (x + 1) 64) L = true)
    (hc : allN (fun P => beqB (isFocusB K P) (inB P L)) 64 = true) :
    ∀ P, IsFocus K P ↔ inB P L = true := by
  intro P
  constructor
  · intro h
    have hP := (focus_lt h).2
    rw [← beqB_eq (allN_sound hc P hP)]
    exact (isFocusB_iff hK).mpr h
  · intro h
    have hP := inB_lt_of hL h
    refine (isFocusB_iff hK).mp ?_
    rw [beqB_eq (allN_sound hc P hP)]; exact h

/-- Checking a complete list of β-flats. -/
theorem betas_of_check {K : List (List Nat)} {L : List Nat}
    (hL : allL (fun x => Nat.ble (x + 1) 64) L = true)
    (hc : allN (fun f => beqB (betaB K f) (inB f L)) 64 = true) :
    ∀ f, IsBeta K f ↔ inB f L = true := by
  intro f
  constructor
  · intro h
    obtain ⟨_, hF⟩ := h
    rw [← beqB_eq (allN_sound hc f hF.2.1)]
    exact betaB_iff.mpr ⟨_, hF⟩
  · intro h
    refine betaB_iff.mp ?_
    rw [beqB_eq (allN_sound hc f (inB_lt_of hL h))]; exact h

/-- `A` lists all functionals, including zero, that vanish on every focal point. -/
def AnnList (K : List (List Nat)) (A : List Nat) : Prop :=
  ∀ h, h < 64 → ((∀ P, IsFocus K P → dt h P = 0) ↔ inB h A = true)

theorem ann_of_check {K : List (List Nat)} {L A : List Nat} (hF : ∀ P, IsFocus K P ↔ inB P L = true)
    (hc : allN (fun h => beqB (allL (fun P => Nat.beq (dt h P) 0) L) (inB h A)) 64 = true) :
    AnnList K A := by
  intro h hh
  have e := beqB_eq (allN_sound hc h hh)
  constructor
  · intro hz
    rw [← e]
    exact allL_of (fun P hP => by rw [hz P ((hF P).mpr (inB_of_mem hP))]; rfl)
  · intro hA P hP
    rw [← e] at hA
    exact Nat.eq_of_beq_eq_true (allL_sound hA P (inB_true_iff_mem ((hF P).mp hP)))

/-- The focal points span `H`: every nonzero functional takes the value 1 on some focal point. -/
def Spans (K : List (List Nat)) : Prop :=
  ∀ h, 1 ≤ h → h < 64 → ∃ P, IsFocus K P ∧ dt h P = 1

theorem spans_of_ann {K : List (List Nat)} {L : List Nat} (hF : ∀ P, IsFocus K P ↔ inB P L = true)
    (hA : AnnList K [0]) : Spans K := by
  intro h h1 h2
  cases e : allL (fun P => Nat.beq (dt h P) 0) L with
  | false =>
    obtain ⟨P, hP, hP0⟩ := allL_false e
    refine ⟨P, (hF P).mpr (inB_of_mem hP), ?_⟩
    rcases dt_cases h P with z | z
    · rw [z] at hP0; exact nomatch hP0
    · exact z
  | true =>
    have z : ∀ P, IsFocus K P → dt h P = 0 := fun P hP =>
      Nat.eq_of_beq_eq_true (allL_sound e P (inB_true_iff_mem ((hF P).mp hP)))
    have := (hA h h2).mp z
    have e0 : h = 0 := by
      cases inB_cons_cases this with
      | inl e => exact e
      | inr e => exact nomatch e
    rw [e0] at h1; exact absurd h1 (Nat.lt_irrefl 0)

/-- The linear map `x ↦ Σ x_i row_i`; the bilinear form is `B(x,y) = dt (fa rows x) y`. -/
def fa : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, x => vx (r * (x % 2)) (fa rs (x / 2))

/-- An alternating form such that `ker B(P,·)` is the β-flat of every focal point `P`, with its radical. -/
def FormWit (K : List (List Nat)) (rows R : List Nat) : Prop :=
  (∀ x y, x < 64 → y < 64 → dt (fa rows x) y = dt (fa rows y) x) ∧
  (∀ x, x < 64 → dt (fa rows x) x = 0) ∧
  (∀ P, IsFocus K P → Focal K (fa rows P) P) ∧
  (∀ x, x < 64 → ((∀ y, y < 64 → dt (fa rows x) y = 0) ↔ inB x R = true))

theorem form_of_check {K : List (List Nat)} {L rows R : List Nat} (hF : ∀ P, IsFocus K P ↔ inB P L = true)
    (h1 : allN (fun x => allN (fun y => Nat.beq (dt (fa rows x) y) (dt (fa rows y) x)) 64) 64 = true)
    (h2 : allN (fun x => Nat.beq (dt (fa rows x) x) 0) 64 = true)
    (h3 : allL (fun P => focalB K (fa rows P) P) L = true)
    (h4 : allN (fun x => beqB (allN (fun y => Nat.beq (dt (fa rows x) y) 0) 64) (inB x R)) 64 = true) :
    FormWit K rows R := by
  refine ⟨fun x y hx hy => Nat.eq_of_beq_eq_true (allN_sound (allN_sound h1 x hx) y hy),
    fun x hx => Nat.eq_of_beq_eq_true (allN_sound h2 x hx),
    fun P hP => focalB_iff.mp (allL_sound h3 P (inB_true_iff_mem ((hF P).mp hP))), fun x hx => ?_⟩
  have e := beqB_eq (allN_sound h4 x hx)
  constructor
  · intro hz
    rw [← e]
    exact allN_of' (fun y hy => by rw [hz y hy]; rfl)
  · intro hR y hy
    rw [← e] at hR
    exact Nat.eq_of_beq_eq_true (allN_sound hR y hy)
where
  allN_of' {p : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = true) → allN p n = true
    | 0, _ => rfl
    | n+1, h => by
      show (allN p n && p n) = true
      rw [allN_of' (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]; rfl

/-- The weight of a functional: the number of focal points at which `h` is 1. -/
def fwt (L : List Nat) (h : Nat) : Nat := cntL (fun P => Nat.beq (dt h P) 1) L

/-! ## 2. The four sections -/

theorem section6D_isSection : IsSection section6D := secB_sound (by decide +kernel)
theorem section5D_isSection : IsSection section5D := secB_sound (by decide +kernel)
theorem section4D_isSection : IsSection section4D := secB_sound (by decide +kernel)
theorem section6Db_isSection : IsSection section6Db := secB_sound (by decide +kernel)

theorem section6D_isFocus_iff : ∀ P, IsFocus section6D P ↔ inB P foci6D = true :=
  foci_of_check section6D_isSection (by decide +kernel) (by decide +kernel)
theorem section5D_isFocus_iff : ∀ P, IsFocus section5D P ↔ inB P foci5D = true :=
  foci_of_check section5D_isSection (by decide +kernel) (by decide +kernel)
theorem section4D_isFocus_iff : ∀ P, IsFocus section4D P ↔ inB P foci4D = true :=
  foci_of_check section4D_isSection (by decide +kernel) (by decide +kernel)
theorem section6Db_isFocus_iff : ∀ P, IsFocus section6Db P ↔ inB P foci6Db = true :=
  foci_of_check section6Db_isSection (by decide +kernel) (by decide +kernel)

theorem foci_length : Dist foci6D ∧ foci6D.length = 11 ∧
    Dist foci5D ∧ foci5D.length = 15 ∧
    Dist foci4D ∧ foci4D.length = 15 ∧
    Dist foci6Db ∧ foci6Db.length = 11 :=
  ⟨distB_sound (by decide +kernel), rfl, distB_sound (by decide +kernel), rfl,
   distB_sound (by decide +kernel), rfl, distB_sound (by decide +kernel), rfl⟩

theorem section6D_isBeta_iff : ∀ f, IsBeta section6D f ↔ inB f betas6D = true :=
  betas_of_check (by decide +kernel) (by decide +kernel)
theorem section5D_isBeta_iff : ∀ f, IsBeta section5D f ↔ inB f betas5D = true :=
  betas_of_check (by decide +kernel) (by decide +kernel)
theorem section4D_isBeta_iff : ∀ f, IsBeta section4D f ↔ inB f betas4D = true :=
  betas_of_check (by decide +kernel) (by decide +kernel)
theorem section6Db_isBeta_iff : ∀ f, IsBeta section6Db f ↔ inB f betas6Db = true :=
  betas_of_check (by decide +kernel) (by decide +kernel)

theorem betas_length : Dist betas6D ∧ betas6D.length = 11 ∧
    Dist betas5D ∧ betas5D.length = 15 ∧
    Dist betas4D ∧ betas4D.length = 15 ∧
    Dist betas6Db ∧ betas6Db.length = 11 :=
  ⟨distB_sound (by decide +kernel), rfl, distB_sound (by decide +kernel), rfl,
   distB_sound (by decide +kernel), rfl, distB_sound (by decide +kernel), rfl⟩

/-- Annihilators of the focal points: `{0}` for the two examples of dimension 6, two functionals for
    dimension 5 and four functionals for dimension 4. -/
theorem section6D_ann : AnnList section6D [0] := ann_of_check section6D_isFocus_iff (by decide +kernel)
theorem section6Db_ann : AnnList section6Db [0] := ann_of_check section6Db_isFocus_iff (by decide +kernel)
theorem section5D_ann : AnnList section5D [0, 32] := ann_of_check section5D_isFocus_iff (by decide +kernel)
theorem section4D_ann : AnnList section4D [0, 22, 32, 54] := ann_of_check section4D_isFocus_iff (by decide +kernel)

theorem section6D_spans : Spans section6D := spans_of_ann section6D_isFocus_iff section6D_ann
theorem section6Db_spans : Spans section6Db := spans_of_ann section6Db_isFocus_iff section6Db_ann

/-- The alternating form of `section6D`: rows `[4,8,1,2,0,0]` (coordinates 0↔2, 1↔3), radical ⟨16, 32⟩. -/
theorem section6D_form : FormWit section6D [4, 8, 1, 2, 0, 0] [0, 16, 32, 48] :=
  form_of_check section6D_isFocus_iff (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem section6Db_form : FormWit section6Db [4, 8, 1, 2, 0, 0] [0, 16, 32, 48] :=
  form_of_check section6Db_isFocus_iff (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The weights of the 63 nonzero functionals on the 11 focal points of `section6D`:
    `2⁴ 4¹⁴ 6³⁶ 8⁹`, so the smallest weight is 2. -/
theorem section6D_weights :
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6D h) 2) 64 = 4 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6D h) 4) 64 = 14 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6D h) 6) 64 = 36 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6D h) 8) 64 = 9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The weights of the 63 nonzero functionals on the 11 focal points of `section6Db`:
    `2⁴ 4¹⁴ 6³⁶ 8⁹`, so the smallest weight is 2. -/
theorem section6Db_weights :
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6Db h) 2) 64 = 4 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6Db h) 4) 64 = 14 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6Db h) 6) 64 = 36 ∧
    cnt (fun h => !Nat.beq h 0 && Nat.beq (fwt foci6Db h) 8) 64 = 9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FanoSections
