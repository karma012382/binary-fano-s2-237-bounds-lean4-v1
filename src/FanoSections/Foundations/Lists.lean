/-
  Bits, lists and counting.
  * division by 2 (`md2`, `dv2`), case split into 0 and 1 (`lt2`)
  * membership `inB`, distinctness `Dist`, counts `cntL` (list) and `cnt` (range), sums `sumN`, `sumL`
  * distinct lists against range counts (`cnt_dist`), exchange of summation (`sum_swap`)
-/
import FanoSections.Foundations.Arithmetic
import FanoSections.Foundations.Naturals

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-! ## 1. Zero, one and division by two -/

theorem lt2 : ∀ {x : Nat}, x < 2 → x = 0 ∨ x = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | k+2, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)

theorem two_pos : 0 < 2 := Nat.succ_pos 1

theorem md2 {d : Nat} (q : Nat) (hd : d < 2) : (d + 2 * q) % 2 = d :=
  mod_unique hd (Nat.add_comm _ _)

theorem dv2 {d : Nat} (q : Nat) (hd : d < 2) : (d + 2 * q) / 2 = q := by
  obtain ⟨r, hr, e⟩ := div_spec (d + 2 * q) 2 two_pos
  exact (quot_unique hd hr ((Nat.add_comm _ _).trans e)).symm

theorem dm2 (x : Nat) : x % 2 + 2 * (x / 2) = x := by
  obtain ⟨r, hr, e⟩ := div_spec x 2 two_pos
  have h := mod_unique hr e
  rw [h, Nat.add_comm]; exact e.symm

theorem mod2_lt (x : Nat) : x % 2 < 2 := Nat.mod_lt x two_pos

theorem m2 (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 := lt2 (mod2_lt x)

/-- The 0/1 value of `b`. -/
def bv : Bool → Nat
  | true => 1
  | false => 0

theorem bv_le : ∀ b : Bool, bv b ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

/-! ## 2. Lists -/

/-- Membership of a number in a list. -/
def inB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => Nat.beq x y || inB x l

/-- The entries are pairwise different. -/
def Dist : List Nat → Prop
  | [] => True
  | a :: l => inB a l = false ∧ Dist l

def distB : List Nat → Bool
  | [] => true
  | a :: l => !inB a l && distB l

theorem or_true_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem or_false_split {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact ⟨rfl, h⟩

theorem beq_self : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | n+1 => beq_self n

theorem beq_false_of_ne {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases e : Nat.beq x y with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem inB_cons_self (x : Nat) (l : List Nat) : inB x (x :: l) = true := by
  show (Nat.beq x x || inB x l) = true
  rw [beq_self]; rfl

theorem inB_cons_of {x y : Nat} {l : List Nat} (h : inB x l = true) : inB x (y :: l) = true := by
  show (Nat.beq x y || inB x l) = true
  rw [h]; cases Nat.beq x y <;> rfl

theorem inB_cons_cases {x y : Nat} {l : List Nat} (h : inB x (y :: l) = true) :
    x = y ∨ inB x l = true := by
  cases or_true_split h with
  | inl h => exact Or.inl (Nat.eq_of_beq_eq_true h)
  | inr h => exact Or.inr h

theorem not_inB_cons {x y : Nat} {l : List Nat} (h : inB x (y :: l) = false) : x ≠ y ∧ inB x l = false := by
  have h' := or_false_split h
  exact ⟨Nat.ne_of_beq_eq_false h'.1, h'.2⟩

theorem distB_sound : ∀ {l : List Nat}, distB l = true → Dist l
  | [], _ => trivial
  | a :: l, h => by
    have h' := and_true_split h
    refine ⟨?_, distB_sound h'.2⟩
    cases e : inB a l with
    | false => rfl
    | true => rw [e] at h'; exact Bool.noConfusion h'.1

/-- The number of positions of the list at which `p` holds. -/
def cntL {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => bv (p a) + cntL p l

/-- The sum of `f` over a list. -/
def sumL {α : Type} (g : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => g a + sumL g l

theorem cntL_le {α : Type} (p : α → Bool) : ∀ l : List α, cntL p l ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    show bv (p a) + cntL p l ≤ l.length + 1
    rw [Nat.add_comm]; exact Nat.add_le_add (cntL_le p l) (bv_le _)

theorem cntL_congr {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ a, a ∈ l → p a = q a) → cntL p l = cntL q l
  | [], _ => rfl
  | a :: l, h => by
    show bv (p a) + cntL p l = bv (q a) + cntL q l
    rw [h a (List.Mem.head l), cntL_congr l (fun b hb => h b (List.Mem.tail a hb))]

/-- Split the count of `p` by `q`. -/
theorem cntL_split {α : Type} (p q : α → Bool) : ∀ l : List α,
    cntL p l = cntL (fun a => p a && q a) l + cntL (fun a => p a && !q a) l
  | [] => rfl
  | a :: l => by
    show bv (p a) + cntL p l = (bv (p a && q a) + cntL _ l) + (bv (p a && !q a) + cntL _ l)
    rw [cntL_split p q l]
    have e : bv (p a) = bv (p a && q a) + bv (p a && !q a) := by
      cases p a <;> cases q a <;> rfl
    rw [e]; nring [bv (p a && q a), bv (p a && !q a), cntL (fun a => p a && q a) l, cntL (fun a => p a && !q a) l]

theorem cntL_mono {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ a, a ∈ l → p a = true → q a = true) →
    cntL p l ≤ cntL q l
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    show bv (p a) + cntL p l ≤ bv (q a) + cntL q l
    refine Nat.add_le_add ?_ (cntL_mono l (fun b hb => h b (List.Mem.tail a hb)))
    cases e : p a with
    | false => exact Nat.zero_le _
    | true => rw [h a (List.Mem.head l) e]; exact Nat.le_refl _

theorem cntL_map {α β : Type} (p : β → Bool) (f : α → β) : ∀ l : List α,
    cntL p (l.map f) = cntL (fun a => p (f a)) l
  | [] => rfl
  | a :: l => by
    show bv (p (f a)) + cntL p (l.map f) = bv (p (f a)) + cntL _ l
    rw [cntL_map p f l]

theorem cntL_pos {α : Type} {p : α → Bool} : ∀ {l : List α}, 0 < cntL p l → ∃ a, a ∈ l ∧ p a = true
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: l, h => by
    cases e : p a with
    | true => exact ⟨a, List.Mem.head l, e⟩
    | false =>
      have h' : 0 < cntL p l := by
        have : bv (p a) + cntL p l = cntL p l := by rw [e]; exact Nat.zero_add _
        show 0 < cntL p l
        rw [← this]; exact h
      obtain ⟨b, hb, hp⟩ := cntL_pos h'
      exact ⟨b, List.Mem.tail a hb, hp⟩

theorem cntL_zero {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a, a ∈ l → p a = false) → cntL p l = 0
  | [], _ => rfl
  | a :: l, h => by
    show bv (p a) + cntL p l = 0
    rw [h a (List.Mem.head l), cntL_zero (fun b hb => h b (List.Mem.tail a hb))]; rfl

theorem cntL_full {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a, a ∈ l → p a = true) → cntL p l = l.length
  | [], _ => rfl
  | a :: l, h => by
    show bv (p a) + cntL p l = l.length + 1
    rw [h a (List.Mem.head l), cntL_full (fun b hb => h b (List.Mem.tail a hb))]
    exact Nat.add_comm 1 _

/-! ## 3. Range counts -/

/-- The number of `x < n` with `p x`. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt p n + bv (p n)

def sumN (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN g n + g n

theorem cnt_congr {p q : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = q x) → cnt p n = cnt q n
  | 0, _ => rfl
  | n+1, h => by
    show cnt p n + bv (p n) = cnt q n + bv (q n)
    rw [cnt_congr (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

theorem cnt_mono {p q : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = true → q x = true) → cnt p n ≤ cnt q n
  | 0, _ => Nat.le_refl 0
  | n+1, h => by
    refine Nat.add_le_add (cnt_mono (fun x hx => h x (Nat.lt_succ_of_lt hx))) ?_
    cases e : p n with
    | false => exact Nat.zero_le _
    | true => rw [h n (Nat.lt_succ_self n) e]; exact Nat.le_refl _

theorem cnt_split (p q : Nat → Bool) : ∀ n,
    cnt p n = cnt (fun a => p a && q a) n + cnt (fun a => p a && !q a) n
  | 0 => rfl
  | n+1 => by
    show cnt p n + bv (p n) = (cnt _ n + bv (p n && q n)) + (cnt _ n + bv (p n && !q n))
    rw [cnt_split p q n]
    have e : bv (p n) = bv (p n && q n) + bv (p n && !q n) := by
      cases p n <;> cases q n <;> rfl
    rw [e]; nring [bv (p n && q n), bv (p n && !q n), cnt (fun a => p a && q a) n, cnt (fun a => p a && !q a) n]

theorem cnt_zero {p : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = false) → cnt p n = 0
  | 0, _ => rfl
  | n+1, h => by
    show cnt p n + bv (p n) = 0
    rw [cnt_zero (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]; rfl

/-- Exactly one point. -/
theorem cnt_single (x : Nat) (q : Nat → Bool) : ∀ {n : Nat}, x < n →
    cnt (fun y => Nat.beq y x && q y) n = bv (q x)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n+1, h => by
    show cnt _ n + bv (Nat.beq n x && q n) = bv (q x)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      have h0 : cnt (fun y => Nat.beq y x && q y) n = 0 :=
        cnt_zero (fun y hy => by
          have hne : Nat.beq y x = false := beq_false_of_ne (fun e' => by
            rw [e', e] at hy; exact Nat.lt_irrefl n hy)
          rw [hne]; rfl)
      rw [h0, ← e, beq_self]; exact Nat.zero_add _
    | inr l =>
      have hne : Nat.beq n x = false := beq_false_of_ne (fun e' => by
        rw [e'] at l; exact Nat.lt_irrefl x l)
      rw [cnt_single x q l, hne]; rfl

/-- Additivity for disjoint predicates. -/
theorem cnt_or {p q : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = true → q x = false) →
    cnt (fun x => p x || q x) n = cnt p n + cnt q n
  | 0, _ => rfl
  | n+1, h => by
    show cnt _ n + bv (p n || q n) = (cnt p n + bv (p n)) + (cnt q n + bv (q n))
    rw [cnt_or (fun x hx => h x (Nat.lt_succ_of_lt hx))]
    have e : bv (p n || q n) = bv (p n) + bv (q n) := by
      cases ep : p n with
      | false => cases q n <;> rfl
      | true => rw [h n (Nat.lt_succ_self n) ep]; rfl
    rw [e]; nring [cnt p n, cnt q n, bv (p n), bv (q n)]

/-- For a list of distinct numbers the range count equals the list count. -/
theorem cnt_dist (q : Nat → Bool) {n : Nat} : ∀ {l : List Nat}, Dist l → (∀ x, inB x l = true → x < n) →
    cnt (fun x => inB x l && q x) n = cntL q l
  | [], _, _ => cnt_zero (fun _ _ => rfl)
  | a :: l, hd, hl => by
    have ha : a < n := hl a (inB_cons_self a l)
    have hl' : ∀ x, inB x l = true → x < n := fun x hx => hl x (inB_cons_of hx)
    have e1 : cnt (fun x => inB x (a :: l) && q x) n =
        cnt (fun x => (Nat.beq x a && q x) || (inB x l && q x)) n := by
      refine cnt_congr (fun x _ => ?_)
      show ((Nat.beq x a || inB x l) && q x) = ((Nat.beq x a && q x) || (inB x l && q x))
      cases Nat.beq x a <;> cases inB x l <;> cases q x <;> rfl
    rw [e1, cnt_or, cnt_single a q ha, cnt_dist q hd.2 hl']
    · rfl
    · intro x _ hx
      have hx' := and_true_split hx
      have ex : x = a := Nat.eq_of_beq_eq_true hx'.1
      rw [ex, hd.1]; rfl

/-! ## 4. Sums -/

theorem sumN_add (f g : Nat → Nat) : ∀ n, sumN (fun x => f x + g x) n = sumN f n + sumN g n
  | 0 => rfl
  | n+1 => by
    show sumN _ n + (f n + g n) = (sumN f n + f n) + (sumN g n + g n)
    rw [sumN_add f g n]; nring [sumN f n, sumN g n, f n, g n]

theorem sumN_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ x, x < n → f x = g x) → sumN f n = sumN g n
  | 0, _ => rfl
  | n+1, h => by
    show sumN f n + f n = sumN g n + g n
    rw [sumN_congr (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

theorem sumN_zero : ∀ n, sumN (fun _ => 0) n = 0
  | 0 => rfl
  | n+1 => by show sumN _ n + 0 = 0; rw [sumN_zero n]

theorem sumN_bv (p : Nat → Bool) : ∀ n, sumN (fun x => bv (p x)) n = cnt p n
  | 0 => rfl
  | n+1 => by show sumN _ n + _ = cnt p n + _; rw [sumN_bv p n]

theorem sumN_const_mul (c : Nat) (f : Nat → Nat) : ∀ n, sumN (fun x => c * f x) n = c * sumN f n
  | 0 => (Nat.mul_zero c).symm
  | n+1 => by show sumN _ n + c * f n = c * (sumN f n + f n); rw [sumN_const_mul c f n, Nat.mul_add]

theorem sumL_const {α : Type} (c : Nat) : ∀ l : List α, sumL (fun _ => c) l = c * l.length
  | [] => (Nat.mul_zero c).symm
  | a :: l => by
    show c + sumL _ l = c * (l.length + 1)
    rw [sumL_const c l, Nat.mul_succ, Nat.add_comm]

theorem sumL_congr {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ a, a ∈ l → f a = g a) → sumL f l = sumL g l
  | [], _ => rfl
  | a :: l, h => by
    show f a + sumL f l = g a + sumL g l
    rw [h a (List.Mem.head l), sumL_congr l (fun b hb => h b (List.Mem.tail a hb))]

/-- Exchange of summation: `Σ_{x<n} #{B∈K : r x B} = Σ_{B∈K} #{x<n : r x B}`. -/
theorem sum_swap {α : Type} (r : Nat → α → Bool) (n : Nat) : ∀ K : List α,
    sumN (fun x => cntL (r x) K) n = sumL (fun B => cnt (fun x => r x B) n) K
  | [] => sumN_zero n
  | B :: K => by
    show sumN (fun x => bv (r x B) + cntL (r x) K) n = cnt (fun x => r x B) n + sumL _ K
    rw [sumN_add, sumN_bv, sum_swap r n K]

end FanoSections
