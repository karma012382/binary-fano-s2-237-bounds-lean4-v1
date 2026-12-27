/-
  Boolean checkers for sections and focal points.
  * `secB K = true → IsSection K` (one direction)
  * for a section, `isFocusB K P = true ↔ IsFocus K P` (through `focal_iff`)
  * `focalB K f P = true ↔ Focal K f P`
-/
import FanoSections.Sections.Structure

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

def planeB (B : List Nat) : Bool :=
  Nat.beq B.length 7 && distB B && allL (fun x => Nat.ble 1 x && Nat.ble (x + 1) 64) B &&
    allL (fun x => allL (fun y => Nat.beq x y || inB (vx x y) B) B) B

def meet1B (B C : List Nat) : Bool :=
  allL (fun x => allL (fun y => Nat.beq x y || !(inB x C && inB y C)) B) B

def lineFreeB : List (List Nat) → Bool
  | [] => true
  | B :: K => allL (fun C => meet1B B C) K && lineFreeB K

def degB (K : List (List Nat)) : Bool :=
  allN (fun x => Nat.beq x 0 || Nat.beq (cntL (inB x) K) 5) 64

def secB (K : List (List Nat)) : Bool := allL planeB K && degB K && lineFreeB K

theorem planeB_sound {B : List Nat} (h : planeB B = true) : IsPlane 64 B := by
  have h1 := and_true_split h
  have h2 := and_true_split h1.1
  have h3 := and_true_split h2.1
  refine ⟨Nat.eq_of_beq_eq_true h3.1, distB_sound h3.2, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · have := and_true_split (allL_sound h2.2 x (inB_true_iff_mem hx))
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  · have := allL_sound (allL_sound h1.2 x (inB_true_iff_mem hx)) y (inB_true_iff_mem hy)
    cases or_true_split this with
    | inl e => exact absurd (Nat.eq_of_beq_eq_true e) hxy
    | inr e => exact e

theorem meet1B_sound {B C : List Nat} (h : meet1B B C = true) : Meet1 B C := by
  intro x y hx hy hxC hyC
  have := allL_sound (allL_sound h x (inB_true_iff_mem hx)) y (inB_true_iff_mem hy)
  cases or_true_split this with
  | inl e => exact Nat.eq_of_beq_eq_true e
  | inr e => rw [hxC, hyC] at e; exact nomatch e

theorem lineFreeB_sound : ∀ {K : List (List Nat)}, lineFreeB K = true → LineFree K
  | [], _ => trivial
  | B :: K, h => by
    have h' := and_true_split h
    exact ⟨fun C hC => meet1B_sound (allL_sound h'.1 C hC), lineFreeB_sound h'.2⟩

theorem secB_sound {K : List (List Nat)} (h : secB K = true) : IsSection K := by
  have h1 := and_true_split h
  have h2 := and_true_split h1.1
  refine ⟨fun B hB => planeB_sound (allL_sound h2.1 B hB), fun x hx1 hx2 => ?_, lineFreeB_sound h1.2⟩
  have := allN_sound h2.2 x hx2
  have hx0 : Nat.beq x 0 = false := beq_false_of_ne (fun e => by rw [e] at hx1; exact Nat.lt_irrefl 0 hx1)
  rw [hx0] at this
  exact Nat.eq_of_beq_eq_true this

/-- The focal point test: all blocks through `P` lie in one five-dimensional subspace. -/
def isFocusB (K : List (List Nat)) (P : Nat) : Bool :=
  Nat.ble 1 P && Nat.ble (P + 1) 64 &&
    anyN (fun f => Nat.ble 1 f && allL (fun B => !inB P B || inKerB f B) K) 64

/-- The test for `Focal`, following the definition. -/
def focalB (K : List (List Nat)) (f P : Nat) : Bool :=
  Nat.ble 1 f && Nat.ble (f + 1) 64 && Nat.ble 1 P && Nat.ble (P + 1) 64 &&
    allL (fun B => !inKerB f B || inB P B) K

theorem focalB_iff {K : List (List Nat)} {f P : Nat} : focalB K f P = true ↔ Focal K f P := by
  constructor
  · intro h
    have h1 := and_true_split h
    have h2 := and_true_split h1.1
    have h3 := and_true_split h2.1
    have h4 := and_true_split h3.1
    refine ⟨Nat.le_of_ble_eq_true h4.1, Nat.le_of_ble_eq_true h4.2, Nat.le_of_ble_eq_true h3.2,
      Nat.le_of_ble_eq_true h2.2, fun B hB hk => ?_⟩
    have := allL_sound h1.2 B hB
    rw [inKerB_iff.mpr hk] at this
    cases e : inB P B with
    | true => rfl
    | false => rw [e] at this; exact nomatch this
  · intro h
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    show (Nat.ble 1 f && Nat.ble (f + 1) 64 && Nat.ble 1 P && Nat.ble (P + 1) 64 &&
      allL (fun B => !inKerB f B || inB P B) K) = true
    rw [Nat.ble_eq_true_of_le a1, Nat.ble_eq_true_of_le a2, Nat.ble_eq_true_of_le a3,
      Nat.ble_eq_true_of_le a4]
    exact allL_of (fun B hB => by
      cases e : inKerB f B with
      | false => rfl
      | true => rw [a5 B hB (inKerB_iff.mp e)]; rfl)

theorem isFocusB_iff {K : List (List Nat)} (hK : IsSection K) {P : Nat} :
    isFocusB K P = true ↔ IsFocus K P := by
  constructor
  · intro h
    have h1 := and_true_split h
    have h2 := and_true_split h1.1
    have hP1 := Nat.le_of_ble_eq_true h2.1
    have hP2 : P < 64 := Nat.le_of_ble_eq_true h2.2
    obtain ⟨f, hf, hf'⟩ := anyN_sound h1.2
    have hf'' := and_true_split hf'
    have hf1 := Nat.le_of_ble_eq_true hf''.1
    have blk : ∀ B, B ∈ K → inB P B = true → InKer f B := fun B hB hPB => by
      have := allL_sound hf''.2 B hB
      rw [hPB] at this
      exact inKerB_iff.mp this
    exact ⟨f, hf1, hf, hP1, hP2, (focal_iff hK hf1 hf hP1 hP2).mpr blk⟩
  · intro ⟨f, hF⟩
    show (Nat.ble 1 P && Nat.ble (P + 1) 64 && anyN _ 64) = true
    rw [Nat.ble_eq_true_of_le hF.2.2.1, Nat.ble_eq_true_of_le hF.2.2.2.1]
    refine anyN_of hF.2.1 ?_
    show (Nat.ble 1 f && allL _ K) = true
    rw [Nat.ble_eq_true_of_le hF.1]
    exact allL_of (fun B hB => by
      cases e : inB P B with
      | false => rfl
      | true => rw [inKerB_iff.mpr (focal_blocks hK hF B hB e)]; rfl)

theorem focus_lt {K : List (List Nat)} {P : Nat} (h : IsFocus K P) : 1 ≤ P ∧ P < 64 :=
  let ⟨_, hF⟩ := h; ⟨hF.2.2.1, hF.2.2.2.1⟩

end FanoSections
