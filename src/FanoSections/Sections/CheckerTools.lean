/-
  Tools for the checkers: equality of Booleans `beqB`, filtering `filtL`, `allL_false`.
-/
import FanoSections.Sections.Checkers

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

def beqB (a b : Bool) : Bool := (a && b) || (!a && !b)

theorem beqB_eq {a b : Bool} (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact nomatch h

def filtL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: l => if p a = true then a :: filtL p l else filtL p l

theorem mem_filtL {α : Type} {p : α → Bool} : ∀ {l : List α} {a : α}, a ∈ filtL p l ↔ (a ∈ l ∧ p a = true)
  | [], a => ⟨fun (h : a ∈ ([] : List α)) => (nomatch h), fun (h : a ∈ ([] : List α) ∧ p a = true) => (nomatch h.1)⟩
  | b :: l, a => by
    show a ∈ (if p b = true then b :: filtL p l else filtL p l) ↔ _
    cases e : p b with
    | true =>
      show a ∈ b :: filtL p l ↔ _
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head l, e⟩
        | tail _ h' => have := mem_filtL.mp h'; exact ⟨List.Mem.tail b this.1, this.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail b (mem_filtL.mpr ⟨h', h2⟩)
    | false =>
      show a ∈ filtL p l ↔ _
      constructor
      · intro h; have := mem_filtL.mp h; exact ⟨List.Mem.tail b this.1, this.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | head => rw [e] at h2; exact nomatch h2
        | tail _ h' => exact mem_filtL.mpr ⟨h', h2⟩

theorem allL_false {α : Type} {p : α → Bool} : ∀ {l : List α}, allL p l = false → ∃ a, a ∈ l ∧ p a = false
  | [], h => nomatch h
  | b :: l, h => by
    cases e : p b with
    | false => exact ⟨b, List.Mem.head l, e⟩
    | true =>
      have h' : allL p l = false := by
        have : (p b && allL p l) = false := h
        rw [e] at this; exact this
      obtain ⟨a, ha, hpa⟩ := allL_false h'
      exact ⟨a, List.Mem.tail b ha, hpa⟩

end FanoSections
