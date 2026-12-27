/-
  Normal forms for exclusive-or expressions: the tactic `xnorm`.
  * expressions `XE` (atoms, zero, sums) and their normal form `nf`, a parity mask of atom numbers
  * soundness: if all atoms have at most seven bits then `ev ρ e = evm ρ (nf e)`
  * `xnorm [a, b, c] using ⟨ha, hb, hc, trivial⟩` proves equality of two `vx` expressions
-/
import FanoSections.Geometry.Vectors

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

inductive XE where
  | atom (i : Nat)
  | zero
  | add (a b : XE)

def XE.ev (ρ : List Nat) : XE → Nat
  | .atom i => nth ρ i
  | .zero => 0
  | .add a b => vx (a.ev ρ) (b.ev ρ)

def XE.nf : XE → Nat
  | .atom i => 2 ^ i
  | .zero => 0
  | .add a b => xr 24 a.nf b.nf

/-- The sum of the atoms in the mask `m`. -/
def evm : List Nat → Nat → Nat
  | [], _ => 0
  | x :: ρ, m => vx (x * (m % 2)) (evm ρ (m / 2))

/-- All atoms have at most seven bits. -/
def allLt : List Nat → Prop
  | [] => True
  | x :: l => x < 128 ∧ allLt l

theorem vx_comm4 (a b c d : Nat) : vx (vx a b) (vx c d) = vx (vx a c) (vx b d) := by
  rw [vx_assoc, ← vx_assoc b, vx_comm b c, vx_assoc c, ← vx_assoc a]

theorem vx_mul_bit {x : Nat} (hx : x < 128) (u v : Nat) :
    x * ((u % 2 + v % 2) % 2) = vx (x * (u % 2)) (x * (v % 2)) := by
  rcases m2 u with hu | hu <;> rcases m2 v with hv | hv <;> rw [hu, hv]
  · show x * 0 = vx (x * 0) (x * 0); rw [Nat.mul_zero, vx_self]
  · show x * 1 = vx (x * 0) (x * 1); rw [Nat.mul_zero, Nat.mul_one, zero_vx hx]
  · show x * 1 = vx (x * 1) (x * 0); rw [Nat.mul_zero, Nat.mul_one, vx_zero hx]
  · show x * 0 = vx (x * 1) (x * 1); rw [Nat.mul_zero, vx_self]

theorem nth_lt : ∀ {ρ : List Nat}, allLt ρ → ∀ i, nth ρ i < 128
  | [], _, _ => Nat.succ_pos _
  | _ :: _, h, 0 => h.1
  | _ :: _, h, i+1 => nth_lt h.2 i

theorem evm_zero : ∀ (ρ : List Nat), evm ρ 0 = 0
  | [] => rfl
  | x :: ρ => by
    show vx (x * (0 % 2)) (evm ρ (0 / 2)) = 0
    have e1 : (0:Nat) % 2 = 0 := rfl
    have e2 : (0:Nat) / 2 = 0 := rfl
    rw [e1, e2, Nat.mul_zero, evm_zero ρ, vx_self]

theorem evm_pow : ∀ {ρ : List Nat}, allLt ρ → ∀ i, evm ρ (2 ^ i) = nth ρ i
  | [], _, _ => rfl
  | x :: ρ, h, 0 => by
    show vx (x * (1 % 2)) (evm ρ (1 / 2)) = x
    have e1 : (1:Nat) % 2 = 1 := rfl
    have e2 : (1:Nat) / 2 = 0 := rfl
    rw [e1, e2, Nat.mul_one, evm_zero, vx_zero h.1]
  | x :: ρ, h, i+1 => by
    show vx (x * (2 ^ (i+1) % 2)) (evm ρ (2 ^ (i+1) / 2)) = nth ρ i
    have e0 : 2 ^ (i+1) = 0 + 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.zero_add, Nat.mul_comm]
    rw [e0, md2 _ two_pos, dv2 _ two_pos, Nat.mul_zero, evm_pow h.2 i, zero_vx (nth_lt h.2 i)]

theorem evm_lt : ∀ (ρ : List Nat) (m : Nat), evm ρ m < 128
  | [], _ => Nat.succ_pos _
  | _ :: _, _ => vx_lt128 _ _

theorem evm_xr : ∀ {ρ : List Nat}, allLt ρ → ∀ (k m1 m2 : Nat), ρ.length ≤ k →
    evm ρ (xr k m1 m2) = vx (evm ρ m1) (evm ρ m2)
  | [], _, _, _, _, _ => (vx_self 0).symm
  | _ :: _, _, 0, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | x :: ρ, h, k+1, m1, m2, hk => by
    show vx (x * (xr (k+1) m1 m2 % 2)) (evm ρ (xr (k+1) m1 m2 / 2)) =
      vx (vx (x * (m1 % 2)) (evm ρ (m1 / 2))) (vx (x * (m2 % 2)) (evm ρ (m2 / 2)))
    rw [xr_mod, xr_div, evm_xr h.2 k _ _ (Nat.le_of_succ_le_succ hk), vx_mul_bit h.1, vx_comm4]

theorem XE.sound {ρ : List Nat} (h : allLt ρ) (hl : ρ.length ≤ 24) : ∀ e : XE, e.ev ρ = evm ρ e.nf
  | .atom i => (evm_pow h i).symm
  | .zero => (evm_zero ρ).symm
  | .add a b => by
    show vx (a.ev ρ) (b.ev ρ) = evm ρ (xr 24 a.nf b.nf)
    rw [evm_xr h 24 _ _ hl, XE.sound h hl a, XE.sound h hl b]

class XRf (ρ : List Nat) (x : Nat) (e : outParam XE) : Prop where
  eq : e.ev ρ = x

instance (priority := low) xrfAtom {ρ : List Nat} {x i : Nat} [h : Lk ρ x i] :
    XRf ρ x (.atom i) := ⟨h.eq⟩

instance xrfAdd {ρ : List Nat} {a b : Nat} {A B : XE} [ha : XRf ρ a A] [hb : XRf ρ b B] :
    XRf ρ (vx a b) (.add A B) := ⟨by show vx (A.ev ρ) (B.ev ρ) = vx a b; rw [ha.eq, hb.eq]⟩

instance xrfZero {ρ : List Nat} : XRf ρ (nat_lit 0) .zero := ⟨rfl⟩
instance xrfZero' {ρ : List Nat} : XRf ρ (OfNat.ofNat (nat_lit 0)) .zero := ⟨rfl⟩

theorem xn_core (ρ : List Nat) {a b : Nat} {A B : XE} [ra : XRf ρ a A] [rb : XRf ρ b B]
    (h : allLt ρ) (hl : ρ.length ≤ 24) (chk : Nat.beq A.nf B.nf = true) : a = b := by
  rw [← ra.eq, ← rb.eq, XE.sound h hl A, XE.sound h hl B, Nat.eq_of_beq_eq_true chk]

syntax "xnorm" "[" term,* "]" "using" term : tactic
macro_rules
  | `(tactic| xnorm [$ts,*] using $h) => `(tactic| exact xn_core [$ts,*] $h (Nat.le_of_ble_eq_true rfl) (by decide))

example (a b c : Nat) (ha : a < 128) (hb : b < 128) (hc : c < 128) :
    vx (vx a b) (vx c a) = vx c b := by xnorm [a, b, c] using ⟨ha, hb, hc, trivial⟩

example (a b : Nat) (ha : a < 128) (hb : b < 128) : vx (vx a b) b = a := by
  xnorm [a, b] using ⟨ha, hb, trivial⟩

end FanoSections
