import FanoSections.Sections.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # The two hypotheses of the global bounds

`SB1` and `SB2` are statements about all abstract sections.  An exhaustive computer search described in the
manuscript supports them; that search has not been formalized, and this library contains no proof of either
statement.  Each global theorem names the hypotheses it uses in its type and in its name. -/

namespace FanoSections

/-- **Hypothesis `SB1`.** In every abstract section a list of distinct focal points has length at most 15.

This is a proposition, not a theorem of this library: theorems that need it take it as an argument. -/
def SB1 : Prop := ∀ K : List (List Nat), IsSection K → ∀ l : List Nat, Dist l →
  (∀ u, inB u l = true → IsFocus K u) → l.length ≤ 15

/-- The list spans F₂⁶: every nonzero functional takes the value 1 on some entry. -/
def SpansL (l : List Nat) : Prop := ∀ k, 1 ≤ k → k < 64 → ∃ u, inB u l = true ∧ dt k u = 1

/-- **Hypothesis `SB2`.** In every abstract section, a list of at least 10 distinct focal points that spans
F₂⁶ has length at most 11, and some nonzero functional takes the value 1 on at most two of its entries.

This is a proposition, not a theorem of this library: theorems that need it take it as an argument. -/
def SB2 : Prop := ∀ K : List (List Nat), IsSection K → ∀ l : List Nat, Dist l →
  (∀ u, inB u l = true → IsFocus K u) → SpansL l → 10 ≤ l.length →
  l.length ≤ 11 ∧ ∃ k, 1 ≤ k ∧ k < 64 ∧ cntL (fun u => Nat.beq (dt k u) 1) l ≤ 2

end FanoSections
