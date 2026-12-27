/-
  Vectors of F₂ⁿ as natural numbers (bit `i` is coordinate `i`).
  * `xr n a b` : exclusive or of the lowest `n` bits; `vx = xr 7` (F₂⁶ sits inside F₂⁷)
  * `dp n f x` : inner product of the lowest `n` bits modulo 2; `dt = dp 7`
  * Commutativity, associativity, cancellation and linearity are proved by induction on the bits (the lemmas
    on core `Nat.xor` depend on axioms).
-/
import FanoSections.Foundations.Lists

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

theorem pow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.succ_pos 0
  | k+1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow2_pos k) two_pos

theorem half_lt {a k : Nat} (h : a < 2 * k) : a / 2 < k := by
  cases Nat.lt_or_ge (a / 2) k with
  | inl h' => exact h'
  | inr h' =>
    have e := dm2 a
    have h2 : 2 * k ≤ 2 * (a / 2) := Nat.mul_le_mul_left 2 h'
    have hf : False := by lin [a, a % 2, a / 2, k] using e, h, h2
    exact hf.elim

/-- Exclusive or of the lowest `n` bits. -/
def xr : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a % 2 + b % 2) % 2 + 2 * xr n (a / 2) (b / 2)

/-- Inner product of the lowest `n` bits modulo 2. -/
def dp : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, f, x => (f % 2 * (x % 2) + dp n (f / 2) (x / 2)) % 2

/-- Seven-bit exclusive or: vector addition. -/
def vx (a b : Nat) : Nat := xr 7 a b
/-- Seven-bit inner product: the value of a linear functional. -/
def dt (f x : Nat) : Nat := dp 7 f x

theorem xr_mod (n a b : Nat) : xr (n+1) a b % 2 = (a % 2 + b % 2) % 2 := md2 _ (mod2_lt _)
theorem xr_div (n a b : Nat) : xr (n+1) a b / 2 = xr n (a / 2) (b / 2) := dv2 _ (mod2_lt _)

theorem dp_lt2 : ∀ (n f x : Nat), dp n f x < 2
  | 0, _, _ => two_pos
  | _+1, _, _ => mod2_lt _

/-- Associativity of addition modulo 2. -/
theorem bx_assoc (u v w : Nat) : ((u % 2 + v % 2) % 2 + w % 2) % 2 = (u % 2 + (v % 2 + w % 2) % 2) % 2 := by
  rcases m2 u with hu | hu <;> rcases m2 v with hv | hv <;> rcases m2 w with hw | hw <;>
    rw [hu, hv, hw] <;> rfl

theorem xr_comm : ∀ (n a b : Nat), xr n a b = xr n b a
  | 0, _, _ => rfl
  | n+1, a, b => by
    show (a % 2 + b % 2) % 2 + 2 * xr n (a / 2) (b / 2) = (b % 2 + a % 2) % 2 + 2 * xr n (b / 2) (a / 2)
    rw [Nat.add_comm (a % 2), xr_comm n (a / 2)]

theorem xr_assoc : ∀ (n a b c : Nat), xr n (xr n a b) c = xr n a (xr n b c)
  | 0, _, _, _ => rfl
  | n+1, a, b, c => by
    show (xr (n+1) a b % 2 + c % 2) % 2 + 2 * xr n (xr (n+1) a b / 2) (c / 2) =
      (a % 2 + xr (n+1) b c % 2) % 2 + 2 * xr n (a / 2) (xr (n+1) b c / 2)
    rw [xr_mod, xr_mod, xr_div, xr_div, xr_assoc n, bx_assoc]

theorem xr_self : ∀ (n a : Nat), xr n a a = 0
  | 0, _ => rfl
  | n+1, a => by
    show (a % 2 + a % 2) % 2 + 2 * xr n (a / 2) (a / 2) = 0
    rw [xr_self n]
    rcases m2 a with h | h <;> rw [h] <;> rfl

theorem xr_zero : ∀ (n a : Nat), a < 2 ^ n → xr n a 0 = a
  | 0, a, h => by
    have : a = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le a)
    rw [this]; rfl
  | n+1, a, h => by
    show (a % 2 + 0 % 2) % 2 + 2 * xr n (a / 2) (0 / 2) = a
    have h2 : a / 2 < 2 ^ n := half_lt (by rw [Nat.mul_comm]; exact h)
    have e0 : (0:Nat) / 2 = 0 := rfl
    rw [e0, xr_zero n (a / 2) h2]
    have e1 : (a % 2 + 0 % 2) % 2 = a % 2 := md2 0 (mod2_lt a)
    rw [e1]; exact dm2 a

theorem zero_xr (n a : Nat) (h : a < 2 ^ n) : xr n 0 a = a := by rw [xr_comm]; exact xr_zero n a h

theorem xr_lt : ∀ (n a b : Nat), xr n a b < 2 ^ n
  | 0, _, _ => Nat.succ_pos 0
  | n+1, a, b => by
    show (a % 2 + b % 2) % 2 + 2 * xr n (a / 2) (b / 2) < 2 ^ n * 2
    have h1 := xr_lt n (a / 2) (b / 2)
    have h2 := mod2_lt (a % 2 + b % 2)
    lin [xr n (a / 2) (b / 2), (a % 2 + b % 2) % 2, 2 ^ n] using h1, h1, h2

/-- The range of low bits is preserved: `a, b < 2^k` implies `xr n a b < 2^k`. -/
theorem xr_lt_pow : ∀ (n k a b : Nat), a < 2 ^ k → b < 2 ^ k → xr n a b < 2 ^ k
  | 0, k, _, _, _, _ => pow2_pos k
  | n+1, 0, a, b, ha, hb => by
    have ea : a = 0 := Nat.le_antisymm (Nat.le_of_lt_succ ha) (Nat.zero_le a)
    have eb : b = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le b)
    rw [ea, eb]
    show (0 % 2 + 0 % 2) % 2 + 2 * xr n 0 0 < 1
    have e : xr n 0 0 = 0 := xr_self n 0
    rw [e]; exact Nat.succ_pos 0
  | n+1, k+1, a, b, ha, hb => by
    show (a % 2 + b % 2) % 2 + 2 * xr n (a / 2) (b / 2) < 2 ^ k * 2
    have ha2 : a / 2 < 2 ^ k := half_lt (by rw [Nat.mul_comm]; exact ha)
    have hb2 : b / 2 < 2 ^ k := half_lt (by rw [Nat.mul_comm]; exact hb)
    have h1 := xr_lt_pow n k (a / 2) (b / 2) ha2 hb2
    have h2 := mod2_lt (a % 2 + b % 2)
    lin [xr n (a / 2) (b / 2), (a % 2 + b % 2) % 2, 2 ^ k] using h1, h1, h2

/-- Linearity of the inner product in the second argument. -/
theorem dp_xr : ∀ (n f a b : Nat), dp n f (xr n a b) = (dp n f a + dp n f b) % 2
  | 0, _, _, _ => rfl
  | n+1, f, a, b => by
    show (f % 2 * (xr (n+1) a b % 2) + dp n (f / 2) (xr (n+1) a b / 2)) % 2 =
      ((f % 2 * (a % 2) + dp n (f / 2) (a / 2)) % 2 + (f % 2 * (b % 2) + dp n (f / 2) (b / 2)) % 2) % 2
    rw [xr_mod, xr_div, dp_xr n]
    rcases m2 f with hf | hf <;> rcases m2 a with ha | ha <;> rcases m2 b with hb | hb <;>
      rcases lt2 (dp_lt2 n (f / 2) (a / 2)) with h1 | h1 <;>
      rcases lt2 (dp_lt2 n (f / 2) (b / 2)) with h2 | h2 <;>
      rw [hf, ha, hb, h1, h2] <;> rfl

/-- Symmetry of the inner product. -/
theorem dp_comm : ∀ (n f x : Nat), dp n f x = dp n x f
  | 0, _, _ => rfl
  | n+1, f, x => by
    show (f % 2 * (x % 2) + dp n (f / 2) (x / 2)) % 2 = (x % 2 * (f % 2) + dp n (x / 2) (f / 2)) % 2
    rw [Nat.mul_comm (f % 2), dp_comm n]

/-- Linearity of the inner product in the first argument. -/
theorem xr_dp (n f g x : Nat) : dp n (xr n f g) x = (dp n f x + dp n g x) % 2 := by
  rw [dp_comm, dp_xr, dp_comm n x f, dp_comm n x g]

theorem dp_zero : ∀ (n f : Nat), dp n f 0 = 0
  | 0, _ => rfl
  | n+1, f => by
    show (f % 2 * (0 % 2) + dp n (f / 2) (0 / 2)) % 2 = 0
    have e : (0:Nat) / 2 = 0 := rfl
    rw [e, dp_zero n]
    rcases m2 f with h | h <;> rw [h] <;> rfl

theorem zero_dp (n x : Nat) : dp n 0 x = 0 := by rw [dp_comm]; exact dp_zero n x

/-! ## 1. Convenient forms for `vx` and `dt` -/

theorem vx_comm (a b : Nat) : vx a b = vx b a := xr_comm 7 a b
theorem vx_assoc (a b c : Nat) : vx (vx a b) c = vx a (vx b c) := xr_assoc 7 a b c
theorem vx_self (a : Nat) : vx a a = 0 := xr_self 7 a
theorem vx_zero {a : Nat} (h : a < 128) : vx a 0 = a := xr_zero 7 a h
theorem zero_vx {a : Nat} (h : a < 128) : vx 0 a = a := zero_xr 7 a h
theorem vx_lt128 (a b : Nat) : vx a b < 128 := xr_lt 7 a b
theorem vx_lt64 {a b : Nat} (ha : a < 64) (hb : b < 64) : vx a b < 64 := xr_lt_pow 7 6 a b ha hb
theorem dt_vx (f a b : Nat) : dt f (vx a b) = (dt f a + dt f b) % 2 := dp_xr 7 f a b
theorem vx_dt (f g x : Nat) : dt (vx f g) x = (dt f x + dt g x) % 2 := xr_dp 7 f g x
theorem dt_lt2 (f x : Nat) : dt f x < 2 := dp_lt2 7 f x
theorem dt_zero (f : Nat) : dt f 0 = 0 := dp_zero 7 f
theorem zero_dt (x : Nat) : dt 0 x = 0 := zero_dp 7 x

/-- Cancellation: `a ⊕ b = a ⊕ c → b = c` (seven bits). -/
theorem vx_cancel {a b c : Nat} (hb : b < 128) (hc : c < 128) (h : vx a b = vx a c) : b = c := by
  have e1 : vx a (vx a b) = vx a (vx a c) := by rw [h]
  rw [← vx_assoc, ← vx_assoc, vx_self, zero_vx hb, zero_vx hc] at e1
  exact e1

theorem vx_cancel_left {a b : Nat} (hb : b < 128) : vx a (vx a b) = b := by
  rw [← vx_assoc, vx_self, zero_vx hb]

theorem vx_eq_zero {a b : Nat} (ha : a < 128) (hb : b < 128) (h : vx a b = 0) : a = b := by
  have e : vx a b = vx a a := by rw [h, vx_self]
  exact (vx_cancel hb ha e).symm

theorem vx_ne_zero {a b : Nat} (ha : a < 128) (hb : b < 128) (h : a ≠ b) : vx a b ≠ 0 :=
  fun e => h (vx_eq_zero ha hb e)

theorem dt_cases (f x : Nat) : dt f x = 0 ∨ dt f x = 1 := lt2 (dt_lt2 f x)

end FanoSections
