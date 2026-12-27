/-
  Abstract hyperplane sections of a binary q-Fano plane (Kurz, arXiv:2611.30333v1, Definition 3.1), β-flats and
  focal points (Definition 2.1).
  * The points of `H = F₂⁶` are the numbers `1..63`; a five-dimensional subspace is the kernel of a nonzero
    functional `f` (`1..63`).
  * `IsSection K` : the members of `K` are planes, every point lies on exactly five blocks, and no line lies
    in two blocks.
  * `Focal K f P` : all blocks inside `ker f` pass through `P`, that is, `ker f` is a β-flat with focal point `P`.
-/
import FanoSections.Geometry.Planes

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-! ## 1. Definitions -/

/-- Two blocks share at most one point (no common line). -/
def Meet1 (B C : List Nat) : Prop :=
  ∀ x y, inB x B = true → inB y B = true → inB x C = true → inB y C = true → x = y

/-- Blocks at different positions of the list have no common line. -/
def LineFree : List (List Nat) → Prop
  | [] => True
  | B :: K => (∀ C, C ∈ K → Meet1 B C) ∧ LineFree K

/-- An abstract hyperplane section on F₂⁶ (Kurz, Definition 3.1). -/
def IsSection (K : List (List Nat)) : Prop :=
  (∀ B, B ∈ K → IsPlane 64 B) ∧ (∀ x, 1 ≤ x → x < 64 → cntL (inB x) K = 5) ∧ LineFree K

/-- The block lies in the five-dimensional subspace `ker f`. -/
def InKer (f : Nat) (B : List Nat) : Prop := ∀ y, inB y B = true → dt f y = 0

/-- `ker f` is a β-flat with focal point `P`: all blocks inside `ker f` pass through `P` (Kurz, Definition 2.1). -/
def Focal (K : List (List Nat)) (f P : Nat) : Prop :=
  1 ≤ f ∧ f < 64 ∧ 1 ≤ P ∧ P < 64 ∧ ∀ B, B ∈ K → InKer f B → inB P B = true

/-- `P` is a focal point. -/
def IsFocus (K : List (List Nat)) (P : Nat) : Prop := ∃ f, Focal K f P

/-- β-flat -/
def IsBeta (K : List (List Nat)) (f : Nat) : Prop := ∃ P, Focal K f P

/-! ## 2. Boolean tests -/

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && allL p l

def anyN (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => anyN p n || p n

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allN p n && p n

theorem allL_sound {α : Type} {p : α → Bool} : ∀ {l : List α}, allL p l = true → ∀ a, a ∈ l → p a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, ha => by
    have h' := and_true_split h
    cases ha with
    | head => exact h'.1
    | tail _ ha' => exact allL_sound h'.2 a ha'

theorem allL_of {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a, a ∈ l → p a = true) → allL p l = true
  | [], _ => rfl
  | b :: l, h => by
    show (p b && allL p l) = true
    rw [h b (List.Mem.head l), allL_of (fun a ha => h a (List.Mem.tail b ha))]; rfl

theorem anyN_sound {p : Nat → Bool} : ∀ {n : Nat}, anyN p n = true → ∃ x, x < n ∧ p x = true
  | 0, h => nomatch h
  | n+1, h => by
    cases or_true_split h with
    | inl h' => obtain ⟨x, hx, hp⟩ := anyN_sound h'; exact ⟨x, Nat.lt_succ_of_lt hx, hp⟩
    | inr h' => exact ⟨n, Nat.lt_succ_self n, h'⟩

theorem anyN_of {p : Nat → Bool} : ∀ {n x : Nat}, x < n → p x = true → anyN p n = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, x, h, hp => by
    show (anyN p n || p n) = true
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [← e, hp]; cases anyN p x <;> rfl
    | inr l => rw [anyN_of l hp]; rfl

theorem allN_sound {p : Nat → Bool} : ∀ {n : Nat}, allN p n = true → ∀ x, x < n → p x = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, h, x, hx => by
    have h' := and_true_split h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl e => rw [e]; exact h'.2
    | inr l => exact allN_sound h'.1 x l

def inKerB (f : Nat) (B : List Nat) : Bool := allL (fun y => Nat.beq (dt f y) 0) B

theorem inKerB_iff {f : Nat} {B : List Nat} : inKerB f B = true ↔ InKer f B := by
  constructor
  · intro h y hy
    exact Nat.eq_of_beq_eq_true (allL_sound h y (inB_true_iff_mem hy))
  · intro h
    exact allL_of (fun y hy => by rw [h y (inB_of_mem hy)]; rfl)

/-! ## 3. Absence of common lines as a count -/

theorem lf_count {K : List (List Nat)} (hK : LineFree K) {x y : Nat} (hxy : x ≠ y) :
    cntL (fun B => inB x B && inB y B) K ≤ 1 := by
  induction K with
  | nil => exact Nat.zero_le 1
  | cons B K ih =>
    show bv (inB x B && inB y B) + cntL _ K ≤ 1
    cases e : (inB x B && inB y B) with
    | false => show 0 + _ ≤ 1; rw [Nat.zero_add]; exact ih hK.2
    | true =>
      have e' := and_true_split e
      have z : cntL (fun B => inB x B && inB y B) K = 0 := cntL_zero (fun C hC => by
        cases e2 : (inB x C && inB y C) with
        | false => rfl
        | true =>
          have e2' := and_true_split e2
          exact absurd (hK.1 C hC x y e'.1 e'.2 e2'.1 e2'.2) hxy)
      rw [z]; exact Nat.le_refl 1

/-! ## 4. Range checks -/

theorem kerCount_all : allN (fun f => Nat.beq f 0 ||
    Nat.beq (cnt (fun x => !Nat.beq x 0 && Nat.beq (dt f x) 0) 64) 31) 64 = true := by decide +kernel

/-- The kernel of a nonzero functional has 31 nonzero points. -/
theorem kerCount {f : Nat} (h1 : 1 ≤ f) (h2 : f < 64) :
    cnt (fun x => !Nat.beq x 0 && Nat.beq (dt f x) 0) 64 = 31 := by
  have h := allN_sound kerCount_all f h2
  have hf : Nat.beq f 0 = false := beq_false_of_ne (fun e => by rw [e] at h1; exact Nat.lt_irrefl 0 h1)
  rw [hf] at h
  exact Nat.eq_of_beq_eq_true h

theorem fun_ext_all : allN (fun h => Nat.beq h 0 ||
    anyN (fun x => Nat.beq (dt h x) 1) 64) 64 = true := by decide +kernel

/-- Functionals with equal values are equal (six bits). -/
theorem fun_ext {f g : Nat} (hf : f < 64) (hg : g < 64) (h : ∀ x, x < 64 → dt f x = dt g x) : f = g := by
  have hv : vx f g < 64 := vx_lt64 hf hg
  have h0 : ∀ x, x < 64 → dt (vx f g) x = 0 := fun x hx => by
    rw [vx_dt, h x hx]
    rcases dt_cases g x with e | e <;> rw [e] <;> rfl
  have c := allN_sound fun_ext_all (vx f g) hv
  cases e : Nat.beq (vx f g) 0 with
  | true => exact vx_eq_zero (Nat.lt_trans hf (by decide)) (Nat.lt_trans hg (by decide))
              (Nat.eq_of_beq_eq_true e)
  | false =>
    cases or_true_split c with
    | inl h1 => rw [e] at h1; exact nomatch h1
    | inr h2 =>
    obtain ⟨x, hx, hx1⟩ := anyN_sound h2
    have e1 : dt (vx f g) x = 1 := Nat.eq_of_beq_eq_true hx1
    rw [h0 x hx] at e1
    exact absurd e1 (by decide)

end FanoSections
