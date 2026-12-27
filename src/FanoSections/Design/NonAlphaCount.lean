/-
  Non-α points: at least 112 under the hypotheses `SB1` and `SB2`.
  * `alphaB` is the α-point test and `alphaB_iff` proves `alphaB D P = true ↔ IsAlpha D P`.
  * `nonalpha_ge_112` : at least 112 of the points `1..127` fail the test.
-/
import FanoSections.Design.AlphaBound

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-- Equality test for lists. -/
def lstEq : List Nat → List Nat → Bool
  | [], m => match m with
    | [] => true
    | _ :: _ => false
  | a :: l, m => match m with
    | [] => false
    | b :: m' => Nat.beq a b && lstEq l m'

theorem lstEq_sound : ∀ {a b : List Nat}, lstEq a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons x m => exact nomatch h
  | cons x l ih => intro b h; cases b with
    | nil => exact nomatch h
    | cons y m =>
      have h' := and_true_split (show (Nat.beq x y && lstEq l m) = true from h)
      rw [Nat.eq_of_beq_eq_true h'.1, ih h'.2]

theorem lstEq_refl : ∀ a : List Nat, lstEq a a = true
  | [] => rfl
  | x :: l => by
    show (Nat.beq x x && lstEq l l) = true
    rw [beq_self, lstEq_refl l] <;> rfl

theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

theorem or_l_false {a b : Bool} (h : (a || b) = true) (ha : a = true → False) : b = true := by
  cases or_true_split h with
  | inl e => exact (ha e).elim
  | inr e => exact e

theorem allN_of {p : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = true) → allN p n = true
  | 0, _ => rfl
  | n+1, h => by
    show (allN p n && p n) = true
    rw [allN_of (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)] <;> rfl

/-- The innermost part of the α test: two functionals `g`, `h`. -/
def alphaH (D : List (List Nat)) (P : Nat) (B C : List Nat) (g h : Nat) : Bool :=
  Nat.beq h 0 || Nat.beq g h || !inKerB g B || !inKerB g C || !inKerB h B || !inKerB h C ||
    Nat.ble 5 (cntL (fun E => inB P E && inKerB g E && inKerB h E) D)

def alphaG (D : List (List Nat)) (P : Nat) (B C : List Nat) (g : Nat) : Bool :=
  Nat.beq g 0 || allN (alphaH D P B C g) 128

def alphaIn (D : List (List Nat)) (P : Nat) (B C : List Nat) : Bool :=
  !inB P B || !inB P C || lstEq B C || allN (alphaG D P B C) 128

/-- The α-point test. -/
def alphaB (D : List (List Nat)) (P : Nat) : Bool :=
  !Nat.beq P 0 && Nat.ble (P + 1) 128 && allL (fun B => allL (alphaIn D P B) D) D

theorem alphaB_sound {D : List (List Nat)} {P : Nat} (h : alphaB D P = true) : IsAlpha D P := by
  have a1 := and_true_split h
  have a2 := and_true_split a1.1
  have P1 : 1 ≤ P := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (by
    cases e : Nat.beq P 0 with
    | false => rfl
    | true => have := a2.1; rw [e] at this; exact absurd this (by decide)))
  refine ⟨P1, Nat.le_of_ble_eq_true a2.2,
    fun B C hB hC hPB hPC hne g hh g1 g2 h1 h2 gne kgB kgC khB khC => ?_⟩
  have t : alphaIn D P B C = true := allL_sound (allL_sound a1.2 B hB) C hC
  have eq : lstEq B C = false := by
    cases e : lstEq B C with
    | false => rfl
    | true => exact absurd (lstEq_sound e) hne
  have t' : (!inB P B || !inB P C || lstEq B C || allN (alphaG D P B C) 128) = true := t
  rw [hPB, hPC, eq] at t'
  have t2 := or_l_false t' (fun e => absurd e (by decide))
  have u : alphaG D P B C g = true := allN_sound t2 g g2
  have u' : (Nat.beq g 0 || allN (alphaH D P B C g) 128) = true := u
  rw [ne0_of_pos g1] at u'
  have u'' := or_l_false u' (fun e => absurd e (by decide))
  have u2 : alphaH D P B C g hh = true := allN_sound u'' hh h2
  have u3 : (Nat.beq hh 0 || Nat.beq g hh || !inKerB g B || !inKerB g C || !inKerB hh B || !inKerB hh C ||
      Nat.ble 5 (cntL (fun E => inB P E && inKerB g E && inKerB hh E) D)) = true := u2
  rw [ne0_of_pos h1, beq_false_of_ne gne, inKerB_iff.mpr kgB, inKerB_iff.mpr kgC, inKerB_iff.mpr khB,
    inKerB_iff.mpr khC] at u3
  exact Nat.le_of_ble_eq_true (or_l_false u3 (fun e => absurd e (by decide)))

theorem alphaB_complete {D : List (List Nat)} {P : Nat} (h : IsAlpha D P) : alphaB D P = true := by
  obtain ⟨P1, P2, hA⟩ := h
  have inner : ∀ B C, B ∈ D → C ∈ D → inB P B = true → inB P C = true → B ≠ C →
      ∀ g, g < 128 → alphaG D P B C g = true := by
    intro B C hB hC ePB ePC hne g hg
    show (Nat.beq g 0 || allN (alphaH D P B C g) 128) = true
    cases eg : Nat.beq g 0 with
    | true => rfl
    | false =>
      refine or_r (allN_of (fun hh hhh => ?_))
      show (Nat.beq hh 0 || Nat.beq g hh || !inKerB g B || !inKerB g C || !inKerB hh B ||
        !inKerB hh C || Nat.ble 5 (cntL (fun E => inB P E && inKerB g E && inKerB hh E) D)) = true
      cases eh : Nat.beq hh 0 with
      | true => rfl
      | false => cases egh : Nat.beq g hh with
        | true => rfl
        | false => cases e1 : inKerB g B with
          | false => rfl
          | true => cases e2 : inKerB g C with
            | false => rfl
            | true => cases e3 : inKerB hh B with
              | false => rfl
              | true => cases e4 : inKerB hh C with
                | false => rfl
                | true =>
                  exact or_r (Nat.ble_eq_true_of_le (hA B C hB hC ePB ePC hne g hh
                    (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false eg)) hg
                    (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false eh)) hhh
                    (Nat.ne_of_beq_eq_false egh) (inKerB_iff.mp e1) (inKerB_iff.mp e2)
                    (inKerB_iff.mp e3) (inKerB_iff.mp e4)))
  have hall : allL (fun B => allL (alphaIn D P B) D) D = true := allL_of (fun B hB => allL_of (fun C hC => by
    show (!inB P B || !inB P C || lstEq B C || allN (alphaG D P B C) 128) = true
    cases ePB : inB P B with
    | false => rfl
    | true => cases ePC : inB P C with
      | false => rfl
      | true => cases eq : lstEq B C with
        | true => rfl
        | false =>
          have hne : B ≠ C := fun e => by rw [e, lstEq_refl] at eq; exact nomatch eq
          exact or_r (allN_of (fun g hg => inner B C hB hC ePB ePC hne g hg))))
  show (!Nat.beq P 0 && Nat.ble (P + 1) 128 && allL (fun B => allL (alphaIn D P B) D) D) = true
  rw [ne0_of_pos P1, Nat.ble_eq_true_of_le P2, hall] <;> rfl

theorem alphaB_iff {D : List (List Nat)} {P : Nat} : alphaB D P = true ↔ IsAlpha D P :=
  ⟨alphaB_sound, alphaB_complete⟩

/-! ## 1. Range lists -/

def rng : Nat → List Nat
  | 0 => []
  | n+1 => n :: rng n

theorem rng_lt : ∀ {n x : Nat}, inB x (rng n) = true → x < n
  | 0, _, h => nomatch h
  | n+1, x, h => by
    cases inB_cons_cases h with
    | inl e => rw [e]; exact Nat.lt_succ_self n
    | inr h' => exact Nat.lt_succ_of_lt (rng_lt h')

theorem rng_dist : ∀ n, Dist (rng n)
  | 0 => trivial
  | n+1 => ⟨inB_false_of (fun y hy e => by rw [e] at hy; exact Nat.lt_irrefl n (rng_lt hy)), rng_dist n⟩

theorem cnt_rng (p : Nat → Bool) : ∀ n, cntL p (rng n) = cnt p n
  | 0 => rfl
  | n+1 => by
    show bv (p n) + cntL p (rng n) = cnt p n + bv (p n)
    rw [cnt_rng p n, Nat.add_comm]

theorem cnt127 : cnt (fun x => !Nat.beq x 0) 128 = 127 := by decide +kernel

theorem arith112 {X Y Z : Nat} (sp : 127 = X + Y) (mo : X ≤ Z) (L : Z ≤ 15) : 112 ≤ Y := by
  cases Nat.lt_or_ge Y 112 with
  | inr h => exact h
  | inl h =>
    have h1 : X + Y < 15 + 112 := Nat.add_lt_add_of_le_of_lt (Nat.le_trans mo L) h
    rw [← sp] at h1
    exact absurd h1 (Nat.lt_irrefl 127)

/-- **Conditional on `SB1` and `SB2`.** A binary q-Fano plane has at least 112 points that are not α-points. -/
theorem nonalpha_ge_112 (H1 : SB1) (H2 : SB2) {D : List (List Nat)} (hD : IsDesign D) :
    112 ≤ cnt (fun P => !Nat.beq P 0 && !alphaB D P) 128 := by
  have hA : Dist (filtL (alphaB D) (rng 128)) := dist_filtL _ (rng_dist 128)
  have L := alpha_le_15 H1 H2 hD hA (fun P hP => alphaB_sound (inB_filtL hP).2)
  rw [filtL_length, cnt_rng] at L
  have L' : cnt (alphaB D) 128 ≤ 15 := L
  have sp : cnt (fun P => !Nat.beq P 0) 128 = cnt (fun P => !Nat.beq P 0 && alphaB D P) 128 +
      cnt (fun P => !Nat.beq P 0 && !alphaB D P) 128 := cnt_split _ _ 128
  rw [cnt127] at sp
  have mo : cnt (fun P => !Nat.beq P 0 && alphaB D P) 128 ≤ cnt (alphaB D) 128 :=
    cnt_mono (fun x _ hx => (and_true_split hx).2)
  exact arith112 sp mo L'

end FanoSections
