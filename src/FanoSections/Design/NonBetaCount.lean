/-
  Non-β five-dimensional subspaces: at least 2032 under the hypothesis `SB1`.
  * A five-dimensional subspace of F₂⁷ is `ker x ∩ ker y`; the canonical pair `1 ≤ x < y < x⊕y`
    consists of the two smallest nonzero elements of its annihilator, and there are 2667 such pairs.
  * `Beta5 D x y` : some point `P` of `ker x ∩ ker y` lies on every block contained in it (`beta5B_iff`).
  * Counting: the ordered β pairs are 6 times the canonical ones, and each hyperplane `x` carries at most
    2·(number of β-flats of its section) ≤ 30 ordered β pairs.
-/
import FanoSections.Design.NonAlphaCount

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-! ## 1. Double sums -/

theorem sumL_rng (g : Nat → Nat) : ∀ n, sumL g (rng n) = sumN g n
  | 0 => rfl
  | n+1 => by
    show g n + sumL g (rng n) = sumN g n + g n
    rw [sumL_rng g n, Nat.add_comm]

theorem swap_rect (r : Nat → Nat → Bool) (n m : Nat) :
    sumN (fun a => cnt (fun b => r a b) m) n = sumN (fun b => cnt (fun a => r a b) n) m := by
  have sw : sumN (fun x => cntL (r x) (rng m)) n = sumL (fun B => cnt (fun x => r x B) n) (rng m) :=
    sum_swap r n (rng m)
  rw [sumL_rng] at sw
  rw [← sw]
  exact sumN_congr (fun a _ => (cnt_rng (r a) m).symm)

theorem sumN_mono {f g : Nat → Nat} : ∀ {n : Nat}, (∀ x, x < n → f x ≤ g x) → sumN f n ≤ sumN g n
  | 0, _ => Nat.le_refl 0
  | n+1, h => Nat.add_le_add (sumN_mono (fun x hx => h x (Nat.lt_succ_of_lt hx))) (h n (Nat.lt_succ_self n))

theorem sumN6 (f1 f2 f3 f4 f5 f6 : Nat → Nat) (n : Nat) :
    sumN (fun y => f1 y + f2 y + f3 y + f4 y + f5 y + f6 y) n =
      sumN f1 n + sumN f2 n + sumN f3 n + sumN f4 n + sumN f5 n + sumN f6 n := by
  rw [sumN_add, sumN_add, sumN_add, sumN_add, sumN_add]

theorem cnt_six {p q1 q2 q3 q4 q5 q6 : Nat → Bool} {n : Nat}
    (h : ∀ y, y < n → bv (p y) = bv (q1 y) + bv (q2 y) + bv (q3 y) + bv (q4 y) + bv (q5 y) + bv (q6 y)) :
    cnt p n = cnt q1 n + cnt q2 n + cnt q3 n + cnt q4 n + cnt q5 n + cnt q6 n := by
  rw [← sumN_bv p n, sumN_congr h, sumN6, sumN_bv, sumN_bv, sumN_bv, sumN_bv, sumN_bv, sumN_bv]

/-- The 128 × 128 double sum. -/
def DS (f : Nat → Nat → Bool) : Nat := sumN (fun x => cnt (fun y => f x y) 128) 128

theorem DS_swap (f : Nat → Nat → Bool) : DS f = DS (fun x y => f y x) := swap_rect f 128 128

theorem DS_congr {f g : Nat → Nat → Bool} (h : ∀ x y, x < 128 → y < 128 → f x y = g x y) : DS f = DS g :=
  sumN_congr (fun x hx => cnt_congr (fun y hy => h x y hx hy))

theorem rng_of_lt : ∀ {n x : Nat}, x < n → inB x (rng n) = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, x, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [e]; exact inB_cons_self n (rng n)
    | inr l => exact inB_cons_of (rng_of_lt l)

/-- `y ↦ x ⊕ y` permutes `0..127`. -/
theorem cnt_reindex (x : Nat) (f : Nat → Bool) :
    cnt (fun y => f (vx x y)) 128 = cnt f 128 := by
  rw [← cnt_rng, ← cnt_rng, ← cntL_map f (vx x) (rng 128)]
  refine cntL_eq_of_same (N := 128) (dist_map (rng_dist 128) (fun a b ha hb e =>
    vx_cancel (rng_lt ha) (rng_lt hb) e)) (rng_dist 128) (fun z hz => ?_) (fun z hz => rng_lt hz)
    (fun z => ?_) f
  · obtain ⟨y, _, ey⟩ := inB_map hz
    rw [← ey]; exact vx_lt128 x y
  · cases e : inB z (rng 128) with
    | true =>
      have zl := rng_lt e
      have := inB_map_of (f := vx x) (rng_of_lt (vx_lt128 x z) : inB (vx x z) (rng 128) = true)
      rw [vx_cancel_left zl] at this; exact this
    | false =>
      cases e2 : inB z ((rng 128).map (vx x)) with
      | false => rfl
      | true =>
        obtain ⟨y, _, ey⟩ := inB_map e2
        have := rng_of_lt (n := 128) (show z < 128 by rw [← ey]; exact vx_lt128 x y)
        rw [e] at this; exact this.symm

theorem DS_reindex (f : Nat → Nat → Bool) : DS f = DS (fun x y => f x (vx x y)) :=
  sumN_congr (fun x _ => (cnt_reindex x (f x)).symm)

/-! ## 2. Search and functionals -/

def findN (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cond (p n) n (findN p n)

theorem findN_spec {p : Nat → Bool} : ∀ {n : Nat}, anyN p n = true → findN p n < n ∧ p (findN p n) = true
  | 0, h => nomatch h
  | n+1, h => by
    show cond (p n) n (findN p n) < n + 1 ∧ p (cond (p n) n (findN p n)) = true
    cases e : p n with
    | true => exact ⟨Nat.lt_succ_self n, e⟩
    | false =>
      have h' : anyN p n = true := by
        cases or_true_split (show (anyN p n || p n) = true from h) with
        | inl a => exact a
        | inr b => rw [e] at b; exact absurd b (by decide)
      have r := findN_spec h'
      exact ⟨Nat.lt_succ_of_lt r.1, r.2⟩

theorem not_true_eq {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd h (by decide)

theorem anyN_congr {p q : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → p x = q x) → anyN p n = anyN q n
  | 0, _ => rfl
  | n+1, h => by
    show (anyN p n || p n) = (anyN q n || q n)
    rw [anyN_congr (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

theorem fun_ext128_all : allN (fun h => Nat.beq h 0 ||
    anyN (fun z => Nat.beq (dt h z) 1) 128) 128 = true := by decide +kernel

theorem fun_ext128 {f g : Nat} (hf : f < 128) (hg : g < 128) (h : ∀ z, z < 128 → dt f z = dt g z) :
    f = g := by
  have h0 : ∀ z, z < 128 → dt (vx f g) z = 0 := fun z hz => by
    rw [vx_dt, h z hz]; rcases dt_cases g z with e | e <;> rw [e] <;> rfl
  have c := allN_sound fun_ext128_all (vx f g) (vx_lt128 f g)
  cases e : Nat.beq (vx f g) 0 with
  | true => exact vx_eq_zero hf hg (Nat.eq_of_beq_eq_true e)
  | false =>
    rw [e] at c
    obtain ⟨z, hz, ez⟩ := anyN_sound (or_l_false c (fun a => absurd a (by decide)))
    rw [h0 z hz] at ez; exact absurd ez (by decide)

theorem pow_jb_all : allN (fun h => Nat.beq h 0 || Nat.ble (2 ^ jb h + 1) 128) 128 = true := by
  decide +kernel

theorem dt_vx0 {x y z : Nat} (h : dt x z = 0) : dt (vx x y) z = dt y z := by
  rw [vx_dt, h]; rcases dt_cases y z with e | e <;> rw [e] <;> rfl

/-- A functional vanishing on `ker x` is `0` or `x`. -/
theorem vanish_ker {x g : Nat} (x1 : 1 ≤ x) (x2 : x < 128) (g2 : g < 128)
    (hv : ∀ u, u < 64 → dt g (Eh x u) = 0) : g = 0 ∨ g = x := by
  have hk : ∀ z, z < 128 → dt x z = 0 → dt g z = 0 := fun z hz hxz => by
    rw [← ED x1 x2 hz hxz]; exact hv _ (Dh_lt x1 x2 hz)
  have ex : dt x (2 ^ jb x) = 1 := (h_parts x1 x2).2.2.2.1
  have el : 2 ^ jb x < 128 := by
    have c := allN_sound pow_jb_all x x2
    rw [ne0_of_pos x1] at c
    exact Nat.le_of_ble_eq_true (or_l_false c (fun a => absurd a (by decide)))
  have step : ∀ z, z < 128 → dt x z = 1 → dt g z = dt g (2 ^ jb x) := fun z hz hxz => by
    have k0 : dt x (vx z (2 ^ jb x)) = 0 := by rw [dt_vx, hxz, ex] <;> rfl
    have k1 := hk _ (vx_lt128 _ _) k0
    rw [dt_vx] at k1
    rcases dt_cases g z with a | a <;> rcases dt_cases g (2 ^ jb x) with b | b <;> rw [a, b] at k1 <;>
      rw [a, b] <;> first | rfl | exact absurd k1 (by decide)
  rcases dt_cases g (2 ^ jb x) with ge | ge
  · refine Or.inl (fun_ext128 g2 (by decide) (fun z hz => ?_))
    rw [zero_dt]
    rcases dt_cases x z with xz | xz
    · exact hk z hz xz
    · rw [step z hz xz, ge]
  · refine Or.inr (fun_ext128 g2 x2 (fun z hz => ?_))
    rcases dt_cases x z with xz | xz
    · rw [xz]; exact hk z hz xz
    · rw [xz, step z hz xz, ge]

theorem cnt_beq_le1 (a : Nat) : ∀ n, cnt (fun y => Nat.beq y a) n ≤ 1
  | 0 => Nat.zero_le 1
  | n+1 => by
    cases Nat.lt_or_ge a (n+1) with
    | inl h =>
      have e := cnt_single a (fun _ => true) h
      rw [cnt_congr (n := n+1) (fun y _ => and_true_r (Nat.beq y a))] at e
      rw [e]; exact Nat.le_refl 1
    | inr h =>
      rw [cnt_zero (fun y hy => beq_false_of_ne (fun e => by
        rw [e] at hy; exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le hy h)))]
      exact Nat.zero_le 1

theorem cnt_or_le (p q : Nat → Bool) : ∀ n, cnt (fun y => p y || q y) n ≤ cnt p n + cnt q n
  | 0 => Nat.le_refl 0
  | n+1 => by
    show cnt (fun y => p y || q y) n + bv (p n || q n) ≤ (cnt p n + bv (p n)) + (cnt q n + bv (q n))
    have ih := cnt_or_le p q n
    have e : bv (p n || q n) ≤ bv (p n) + bv (q n) := by cases p n <;> cases q n <;> decide
    lin [cnt (fun y => p y || q y) n, bv (p n || q n), cnt p n, bv (p n), cnt q n, bv (q n)] using ih, e

/-- Fibres: at most two `y` have `resF x y = k`. -/
theorem fiber2 {x : Nat} (x1 : 1 ≤ x) (x2 : x < 128) (k : Nat) :
    cnt (fun y => Nat.beq k (resF x y)) 128 ≤ 2 := by
  have mem : ∀ y, y < 128 → Nat.beq k (resF x y) = true →
      (Nat.beq y (liftF x k) || Nat.beq y (vx (liftF x k) x)) = true := by
    intro y hy e
    have ek := Nat.eq_of_beq_eq_true e
    have hv : ∀ u, u < 64 → dt (vx y (liftF x k)) (Eh x u) = 0 := fun u hu => by
      rw [vx_dt, liftF_dt, DE x1 x2 hu, ← resF_dt, ← ek]
      rcases dt_cases k u with d | d <;> rw [d] <;> rfl
    rcases vanish_ker x1 x2 (vx_lt128 _ _) hv with h0 | h0
    · have hy' := vx_eq_zero hy (liftF_lt x k) h0
      rw [hy', beq_self] <;> rfl
    · have h1 : vx (liftF x k) y = x := (vx_comm y (liftF x k)).symm.trans h0
      have h2 := congrArg (vx (liftF x k)) h1
      rw [vx_cancel_left hy] at h2
      rw [h2, beq_self]
      exact or_r rfl
  have m1 : cnt (fun y => Nat.beq k (resF x y)) 128 ≤
      cnt (fun y => Nat.beq y (liftF x k) || Nat.beq y (vx (liftF x k) x)) 128 := cnt_mono mem
  have m2 := cnt_or_le (fun y => Nat.beq y (liftF x k)) (fun y => Nat.beq y (vx (liftF x k) x)) 128
  have b1 := cnt_beq_le1 (liftF x k) 128
  have b2 := cnt_beq_le1 (vx (liftF x k) x) 128
  exact Nat.le_trans m1 (Nat.le_trans m2 (Nat.add_le_add b1 b2))

/-! ## 3. 2b. Boolean rearrangements (atoms are kept as variables) -/

theorem bswap23 (a b c d : Bool) : (((a && b) && c) && d) = (((a && c) && b) && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem bimpl_comm (A B c : Bool) : (!(A && B) || c) = (!(B && A) || c) := by
  cases A <;> cases B <;> cases c <;> rfl

theorem bff4 (a c1 d1 c2 d2 : Bool) : (((a && false) && c1) && d1) = (((a && false) && c2) && d2) := by
  cases a <;> rfl

theorem bimpl_f (A B c : Bool) : (!(false && A) || c) = (!(false && B) || c) := rfl

theorem bswap_ab (a b c β : Bool) : (!a && ((!b && !c) && β)) = (!b && ((!a && !c) && β)) := by
  cases a <;> cases b <;> cases c <;> cases β <;> rfl

theorem bswap_bc (a b c β : Bool) : (!a && ((!c && !b) && β)) = (!a && ((!b && !c) && β)) := by
  cases a <;> cases b <;> cases c <;> cases β <;> rfl

theorem bool6 (b q1 q2 q3 q4 q5 q6 : Bool) (h : b = true → bv q1 + bv q2 + bv q3 + bv q4 + bv q5 + bv q6 = 1) :
    bv b = bv (b && q1) + bv (b && q2) + bv (b && q3) + bv (b && q4) + bv (b && q5) + bv (b && q6) := by
  cases b with
  | false => rfl
  | true => exact (h rfl).symm

theorem bcanon (bx by0 byx β l1 l2 : Bool) (h1 : l1 = true → by0 = false) (h2 : l1 = true → byx = false) :
    ((!bx && ((!by0 && !byx) && β)) && (l1 && l2)) = ((!bx && (l1 && l2)) && β) := by
  cases l1 with
  | false => cases bx <;> cases by0 <;> cases byx <;> cases β <;> rfl
  | true =>
    rw [h1 rfl, h2 rfl]
    cases bx <;> cases β <;> cases l2 <;> rfl

/-! ## 4. β five-dimensional subspaces -/

/-- The test for one point `P` of `ker x ∩ ker y`. -/
def b5P (D : List (List Nat)) (x y P : Nat) : Bool :=
  !Nat.beq P 0 && Nat.beq (dt x P) 0 && Nat.beq (dt y P) 0 &&
    allL (fun B => !(inKerB x B && inKerB y B) || inB P B) D

def beta5B (D : List (List Nat)) (x y : Nat) : Bool := anyN (b5P D x y) 128

/-- `ker x ∩ ker y` is a β-flat: it contains a point `P` lying on every block inside it. -/
def Beta5 (D : List (List Nat)) (x y : Nat) : Prop :=
  ∃ P, 1 ≤ P ∧ P < 128 ∧ dt x P = 0 ∧ dt y P = 0 ∧
    ∀ B, B ∈ D → InKer x B → InKer y B → inB P B = true

theorem beta5B_sound {D : List (List Nat)} {x y : Nat} (h : beta5B D x y = true) : Beta5 D x y := by
  obtain ⟨P, hP, e⟩ := anyN_sound h
  have a1 := and_true_split e
  have a2 := and_true_split a1.1
  have a3 := and_true_split a2.1
  refine ⟨P, Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (not_true_eq a3.1)), hP,
    Nat.eq_of_beq_eq_true a3.2, Nat.eq_of_beq_eq_true a2.2, fun B hB kx ky => ?_⟩
  have t : (!(inKerB x B && inKerB y B) || inB P B) = true := allL_sound a1.2 B hB
  rw [inKerB_iff.mpr kx, inKerB_iff.mpr ky] at t
  exact or_l_false t (fun a => absurd a (by decide))

theorem beta5B_complete {D : List (List Nat)} {x y : Nat} (h : Beta5 D x y) : beta5B D x y = true := by
  obtain ⟨P, P1, P2, hx, hy, hB⟩ := h
  refine anyN_of P2 ?_
  have hall : allL (fun B => !(inKerB x B && inKerB y B) || inB P B) D = true := allL_of (fun B hBD => by
    show (!(inKerB x B && inKerB y B) || inB P B) = true
    cases e1 : inKerB x B with
    | false => rfl
    | true => cases e2 : inKerB y B with
      | false => rfl
      | true => exact or_r (hB B hBD (inKerB_iff.mp e1) (inKerB_iff.mp e2)))
  show (!Nat.beq P 0 && Nat.beq (dt x P) 0 && Nat.beq (dt y P) 0 &&
    allL (fun B => !(inKerB x B && inKerB y B) || inB P B) D) = true
  rw [ne0_of_pos P1, hx, hy, hall] <;> rfl

theorem beta5B_iff {D : List (List Nat)} {x y : Nat} : beta5B D x y = true ↔ Beta5 D x y :=
  ⟨beta5B_sound, beta5B_complete⟩

theorem beta5B_comm (D : List (List Nat)) (x y : Nat) : beta5B D x y = beta5B D y x :=
  anyN_congr (fun P _ => by
    show (!Nat.beq P 0 && Nat.beq (dt x P) 0 && Nat.beq (dt y P) 0 &&
      allL (fun B => !(inKerB x B && inKerB y B) || inB P B) D) =
      (!Nat.beq P 0 && Nat.beq (dt y P) 0 && Nat.beq (dt x P) 0 &&
      allL (fun B => !(inKerB y B && inKerB x B) || inB P B) D)
    rw [allL_congr D (fun B _ => bimpl_comm (inKerB x B) (inKerB y B) (inB P B))]
    exact bswap23 _ _ _ _)

theorem inKerB_vx {x y : Nat} {B : List Nat} (hx : InKer x B) : inKerB (vx x y) B = inKerB y B :=
  allL_congr B (fun z hz => by
    show Nat.beq (dt (vx x y) z) 0 = Nat.beq (dt y z) 0
    rw [dt_vx0 (hx z (inB_of_mem hz))])

theorem beta5B_vx (D : List (List Nat)) (x y : Nat) : beta5B D x (vx x y) = beta5B D x y :=
  anyN_congr (fun P _ => by
    show (!Nat.beq P 0 && Nat.beq (dt x P) 0 && Nat.beq (dt (vx x y) P) 0 &&
      allL (fun B => !(inKerB x B && inKerB (vx x y) B) || inB P B) D) =
      (!Nat.beq P 0 && Nat.beq (dt x P) 0 && Nat.beq (dt y P) 0 &&
      allL (fun B => !(inKerB x B && inKerB y B) || inB P B) D)
    cases ex : Nat.beq (dt x P) 0 with
    | false => exact bff4 _ _ _ _ _
    | true =>
      rw [dt_vx0 (Nat.eq_of_beq_eq_true ex)]
      rw [allL_congr D (fun B _ => by
        show (!(inKerB x B && inKerB (vx x y) B) || inB P B) = (!(inKerB x B && inKerB y B) || inB P B)
        cases ek : inKerB x B with
        | false => exact bimpl_f _ _ _
        | true => rw [inKerB_vx (inKerB_iff.mp ek)])])

/-! ## 5. At most 30 ordered β pairs for each hyperplane -/

/-- The β-flat test in the section. -/
def betaFB (K : List (List Nat)) (k : Nat) : Bool := !Nat.beq k 0 && anyN (focalB K k) 64

theorem flats15 (H1 : SB1) {K : List (List Nat)} (hK : IsSection K) : cnt (betaFB K) 64 ≤ 15 := by
  have hd : Dist (filtL (betaFB K) (rng 64)) := dist_filtL _ (rng_dist 64)
  have spec : ∀ k, inB k (filtL (betaFB K) (rng 64)) = true → Focal K k (findN (focalB K k) 64) :=
    fun k hk => focalB_iff.mp (findN_spec (and_true_split (inB_filtL hk).2).2).2
  have hd2 : Dist ((filtL (betaFB K) (rng 64)).map (fun k => findN (focalB K k) 64)) :=
    dist_map hd (fun a b ha hb e => focal_unique_f hK (spec a ha) (by rw [e]; exact spec b hb))
  have hf : ∀ u, inB u ((filtL (betaFB K) (rng 64)).map (fun k => findN (focalB K k) 64)) = true →
      IsFocus K u := fun u hu => by
    obtain ⟨k, hk, e⟩ := inB_map hu
    exact ⟨k, e ▸ spec k hk⟩
  have L := H1 K hK _ hd2 hf
  rw [length_map', filtL_length, cnt_rng] at L
  exact L

/-- The test for ordered β pairs with first entry `x`. -/
def Qf (D : List (List Nat)) (x y : Nat) : Bool := !Nat.beq y 0 && !Nat.beq y x && beta5B D x y

theorem flat_of_beta {D : List (List Nat)} (hD : IsDesign D) {x y : Nat} (x1 : 1 ≤ x) (x2 : x < 128)
    (y2 : y < 128) (hQ : Qf D x y = true) : betaFB (restrict D x) (resF x y) = true := by
  have a := and_true_split hQ
  have a2 := and_true_split a.1
  have y0 : y ≠ 0 := Nat.ne_of_beq_eq_false (not_true_eq a2.1)
  have yx : y ≠ x := Nat.ne_of_beq_eq_false (not_true_eq a2.2)
  obtain ⟨P, P1, P2, hxP, _, hB⟩ := beta5B_sound a.2
  have k0 : resF x y ≠ 0 := fun e => by
    have hv : ∀ u, u < 64 → dt y (Eh x u) = 0 := fun u _ => by rw [← resF_dt, e, zero_dt]
    rcases vanish_ker x1 x2 y2 hv with h | h
    · exact y0 h
    · exact yx h
  have P0 : P ≠ 0 := fun e => by rw [e] at P1; exact Nat.lt_irrefl 0 P1
  have foc : Focal (restrict D x) (resF x y) (Dh x P) := by
    refine ⟨Nat.pos_of_ne_zero k0, resF_lt x y, Nat.pos_of_ne_zero (Dh_ne0 x1 x2 P2 hxP P0),
      Dh_lt x1 x2 P2, fun E' hE' hk => ?_⟩
    obtain ⟨E, hE, ek, e⟩ := mem_restrict hE'
    subst e
    have kyE : InKer y E := fun z hz => by
      have r := (hD.1 E hE).2.2.1 z hz
      have kz : dt x z = 0 := inKerB_iff.mp ek z hz
      rw [← ED x1 x2 r.2 kz, ← resF_dt]
      exact hk _ (inB_map_of hz)
    exact inB_map_of (hB E hE (inKerB_iff.mp ek) kyE)
  show (!Nat.beq (resF x y) 0 && anyN (focalB (restrict D x) (resF x y)) 64) = true
  rw [beq_false_of_ne k0, anyN_of (Dh_lt x1 x2 P2) (focalB_iff.mpr foc)] <;> rfl

theorem arith30 {X Y : Nat} (s4 : X ≤ 2 * Y) (f15 : Y ≤ 15) : X ≤ 30 := by
  lin [X, Y] using s4, f15, f15

/-- Under `SB1`, the hyperplane `x` lies in at most 30 ordered β pairs `(x, y)`. -/
theorem fib_bound (H1 : SB1) {D : List (List Nat)} (hD : IsDesign D) {x : Nat} (x1 : 1 ≤ x)
    (x2 : x < 128) : cnt (Qf D x) 128 ≤ 30 := by
  have f15 := flats15 H1 (restrict_sec hD x1 x2)
  have s1 : cnt (Qf D x) 128 = sumN (fun y => cnt (fun k => Nat.beq k (resF x y) && Qf D x y) 64) 128 := by
    rw [← sumN_bv]
    exact sumN_congr (fun y _ => (cnt_single (resF x y) (fun _ => Qf D x y) (resF_lt x y)).symm)
  have s2 : sumN (fun y => cnt (fun k => Nat.beq k (resF x y) && Qf D x y) 64) 128 =
      sumN (fun k => cnt (fun y => Nat.beq k (resF x y) && Qf D x y) 128) 64 :=
    swap_rect (fun y k => Nat.beq k (resF x y) && Qf D x y) 128 64
  have s3 : ∀ k, k < 64 → cnt (fun y => Nat.beq k (resF x y) && Qf D x y) 128 ≤
      2 * bv (betaFB (restrict D x) k) := fun k hk => by
    cases e : betaFB (restrict D x) k with
    | false =>
      rw [cnt_zero (fun y hy => by
        cases e1 : Nat.beq k (resF x y) with
        | false => rfl
        | true =>
          cases e2 : Qf D x y with
          | false => rfl
          | true =>
            have := flat_of_beta hD x1 x2 hy e2
            rw [← Nat.eq_of_beq_eq_true e1, e] at this; exact absurd this (by decide))]
      exact Nat.zero_le _
    | true =>
      exact Nat.le_trans (cnt_mono (fun y _ hy => (and_true_split hy).1)) (fiber2 x1 x2 k)
  have s4 : sumN (fun k => cnt (fun y => Nat.beq k (resF x y) && Qf D x y) 128) 64 ≤
      sumN (fun k => 2 * bv (betaFB (restrict D x) k)) 64 := sumN_mono s3
  rw [sumN_const_mul, sumN_bv] at s4
  exact Nat.le_trans (Nat.le_of_eq (s1.trans s2)) (arith30 s4 f15)

/-! ## 6. Ordered and canonical pairs -/

/-- The ordered pair `(x, y)` gives a β-flat. -/
def Fp (D : List (List Nat)) (x y : Nat) : Bool := !Nat.beq x 0 && Qf D x y

def Ord3 (a b c : Nat) : Bool := Nat.ble (a + 1) b && Nat.ble (b + 1) c

def o1 (x y : Nat) : Bool := Ord3 x y (vx x y)
def o2 (x y : Nat) : Bool := Ord3 x (vx x y) y
def o3 (x y : Nat) : Bool := Ord3 y x (vx x y)
def o4 (x y : Nat) : Bool := Ord3 y (vx x y) x
def o5 (x y : Nat) : Bool := Ord3 (vx x y) x y
def o6 (x y : Nat) : Bool := Ord3 (vx x y) y x

theorem six_all : allN (fun x => allN (fun y => Nat.beq x 0 || Nat.beq y 0 || Nat.beq y x ||
    Nat.beq (bv (o1 x y) + bv (o2 x y) + bv (o3 x y) + bv (o4 x y) + bv (o5 x y) + bv (o6 x y)) 1) 128) 128
      = true := by decide +kernel

theorem six_one {x y : Nat} (x1 : 1 ≤ x) (x2 : x < 128) (y1 : 1 ≤ y) (y2 : y < 128) (ne : y ≠ x) :
    bv (o1 x y) + bv (o2 x y) + bv (o3 x y) + bv (o4 x y) + bv (o5 x y) + bv (o6 x y) = 1 := by
  have c := allN_sound (allN_sound six_all x x2) y y2
  rw [ne0_of_pos x1, ne0_of_pos y1, beq_false_of_ne ne] at c
  exact Nat.eq_of_beq_eq_true (or_l_false c (fun a => absurd a (by decide)))

/-- Canonical pairs: `1 ≤ x < y < x⊕y`. -/
def canon (x y : Nat) : Bool := !Nat.beq x 0 && o1 x y

def SS (D : List (List Nat)) (o : Nat → Nat → Bool) : Nat := DS (fun x y => Fp D x y && o x y)

theorem beq_comm' (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases e : Nat.beq a b with
  | true => have := Nat.eq_of_beq_eq_true e; subst this; exact (beq_self a).symm
  | false => exact (beq_false_of_ne (fun h => Nat.ne_of_beq_eq_false e h.symm)).symm

theorem Fp_comm (D : List (List Nat)) (x y : Nat) : Fp D x y = Fp D y x := by
  show (!Nat.beq x 0 && (!Nat.beq y 0 && !Nat.beq y x && beta5B D x y)) =
    (!Nat.beq y 0 && (!Nat.beq x 0 && !Nat.beq x y && beta5B D y x))
  rw [beq_comm' x y, beta5B_comm D y x]
  exact bswap_ab _ _ _ _

theorem beq_vx0 {x y : Nat} (x2 : x < 128) (y2 : y < 128) : Nat.beq (vx x y) 0 = Nat.beq y x := by
  cases e : Nat.beq y x with
  | true => rw [Nat.eq_of_beq_eq_true e, vx_self]; rfl
  | false => exact beq_false_of_ne (vx_ne_zero x2 y2 (fun h => Nat.ne_of_beq_eq_false e h.symm))

theorem beq_vxx {x y : Nat} (x2 : x < 128) (y2 : y < 128) : Nat.beq (vx x y) x = Nat.beq y 0 := by
  cases e : Nat.beq y 0 with
  | true => rw [Nat.eq_of_beq_eq_true e, vx_zero x2, beq_self]
  | false =>
    exact beq_false_of_ne (fun h => Nat.ne_of_beq_eq_false e
      (vx_cancel y2 (by decide : 0 < 128) (h.trans (vx_zero x2).symm)))

theorem Fp_vx (D : List (List Nat)) {x y : Nat} (x2 : x < 128) (y2 : y < 128) :
    Fp D x (vx x y) = Fp D x y := by
  show (!Nat.beq x 0 && (!Nat.beq (vx x y) 0 && !Nat.beq (vx x y) x && beta5B D x (vx x y))) =
    (!Nat.beq x 0 && (!Nat.beq y 0 && !Nat.beq y x && beta5B D x y))
  rw [beq_vx0 x2 y2, beq_vxx x2 y2, beta5B_vx]
  exact bswap_bc _ _ _ _

theorem decomp6 (D : List (List Nat)) :
    DS (Fp D) = SS D o1 + SS D o2 + SS D o3 + SS D o4 + SS D o5 + SS D o6 := by
  have per : ∀ x, x < 128 → cnt (fun y => Fp D x y) 128 =
      cnt (fun y => Fp D x y && o1 x y) 128 + cnt (fun y => Fp D x y && o2 x y) 128 +
      cnt (fun y => Fp D x y && o3 x y) 128 + cnt (fun y => Fp D x y && o4 x y) 128 +
      cnt (fun y => Fp D x y && o5 x y) 128 + cnt (fun y => Fp D x y && o6 x y) 128 := fun x hx =>
    cnt_six (fun y hy => bool6 (Fp D x y) (o1 x y) (o2 x y) (o3 x y) (o4 x y) (o5 x y) (o6 x y)
      (fun eF => by
        have a := and_true_split eF
        have b := and_true_split a.2
        have c := and_true_split b.1
        have x1 : 1 ≤ x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (not_true_eq a.1))
        have y1 : 1 ≤ y := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (not_true_eq c.1))
        have yx : y ≠ x := Nat.ne_of_beq_eq_false (not_true_eq c.2)
        exact six_one x1 hx y1 hy yx))
  show sumN (fun x => cnt (fun y => Fp D x y) 128) 128 = _
  rw [sumN_congr per, sumN6]
  rfl

theorem e2 (D : List (List Nat)) : SS D o2 = SS D o1 :=
  (DS_reindex (fun x y => Fp D x y && o2 x y)).trans (DS_congr (fun x y hx hy => by
    show (Fp D x (vx x y) && Ord3 x (vx x (vx x y)) (vx x y)) = (Fp D x y && Ord3 x y (vx x y))
    rw [Fp_vx D hx hy, vx_cancel_left hy]))

theorem e3 (D : List (List Nat)) : SS D o3 = SS D o1 :=
  (DS_swap (fun x y => Fp D x y && o3 x y)).trans (DS_congr (fun x y _ _ => by
    show (Fp D y x && Ord3 x y (vx y x)) = (Fp D x y && Ord3 x y (vx x y))
    rw [Fp_comm D y x, vx_comm y x]))

theorem e4 (D : List (List Nat)) : SS D o4 = SS D o2 :=
  (DS_swap (fun x y => Fp D x y && o4 x y)).trans (DS_congr (fun x y _ _ => by
    show (Fp D y x && Ord3 x (vx y x) y) = (Fp D x y && Ord3 x (vx x y) y)
    rw [Fp_comm D y x, vx_comm y x]))

theorem e5 (D : List (List Nat)) : SS D o5 = SS D o3 :=
  (DS_reindex (fun x y => Fp D x y && o5 x y)).trans (DS_congr (fun x y hx hy => by
    show (Fp D x (vx x y) && Ord3 (vx x (vx x y)) x (vx x y)) = (Fp D x y && Ord3 y x (vx x y))
    rw [Fp_vx D hx hy, vx_cancel_left hy]))

theorem e6 (D : List (List Nat)) : SS D o6 = SS D o5 :=
  (DS_swap (fun x y => Fp D x y && o6 x y)).trans (DS_congr (fun x y _ _ => by
    show (Fp D y x && Ord3 (vx y x) x y) = (Fp D x y && Ord3 (vx x y) x y)
    rw [Fp_comm D y x, vx_comm y x]))

theorem SS1_canon (D : List (List Nat)) : SS D o1 = DS (fun x y => canon x y && beta5B D x y) :=
  DS_congr (fun x y _ _ => by
    show (!Nat.beq x 0 && (!Nat.beq y 0 && !Nat.beq y x && beta5B D x y) &&
      (Nat.ble (x + 1) y && Nat.ble (y + 1) (vx x y))) =
      (!Nat.beq x 0 && (Nat.ble (x + 1) y && Nat.ble (y + 1) (vx x y)) && beta5B D x y)
    exact bcanon _ _ _ _ _ _
      (fun e => beq_false_of_ne (fun h => by
        have lt := Nat.le_of_ble_eq_true e; rw [h] at lt; exact Nat.not_lt_zero x lt))
      (fun e => beq_false_of_ne (fun h => by
        have lt := Nat.le_of_ble_eq_true e; rw [h] at lt; exact Nat.lt_irrefl x lt)))

theorem canon_total : DS canon = 2667 := by decide +kernel

theorem canon_split (D : List (List Nat)) : DS canon =
    DS (fun x y => canon x y && beta5B D x y) + DS (fun x y => canon x y && !beta5B D x y) := by
  show sumN (fun x => cnt (fun y => canon x y) 128) 128 = _
  rw [sumN_congr (fun x _ => cnt_split (canon x) (beta5B D x) 128), sumN_add]
  rfl

theorem arith2032 {CB NB : Nat} (h1 : 2667 = CB + NB) (h2 : 6 * CB ≤ 3810) : 2032 ≤ NB := by
  cases Nat.lt_or_ge NB 2032 with
  | inr h => exact h
  | inl h =>
    have a : CB + NB < CB + 2032 := Nat.add_lt_add_left h CB
    rw [← h1] at a
    have b : 636 ≤ CB := by
      cases Nat.lt_or_ge CB 636 with
      | inr g => exact g
      | inl g =>
        have c : CB + 2032 ≤ 635 + 2032 := Nat.add_le_add_right (Nat.le_of_lt_succ g) 2032
        exact absurd (Nat.lt_of_lt_of_le a c) (Nat.lt_irrefl 2667)
    exact absurd (Nat.le_trans (Nat.mul_le_mul_left 6 b) h2) (by decide)

/-- **Conditional on `SB1`.** In a binary q-Fano plane at least 2032 five-dimensional subspaces, counted by
    canonical pairs, are not β-flats. -/
theorem nonbeta_ge_2032 (H1 : SB1) {D : List (List Nat)} (hD : IsDesign D) :
    2032 ≤ DS (fun x y => canon x y && !beta5B D x y) := by
  have T : DS (Fp D) ≤ 3810 := by
    have m : DS (Fp D) ≤ sumN (fun x => 30 * bv (!Nat.beq x 0)) 128 := sumN_mono (fun x hx => by
      cases e : Nat.beq x 0 with
      | true =>
        rw [cnt_zero (fun y _ => by show (!Nat.beq x 0 && Qf D x y) = false; rw [e]; rfl)]
        exact Nat.zero_le _
      | false =>
        have x1 : 1 ≤ x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e)
        have c : cnt (fun y => Fp D x y) 128 = cnt (Qf D x) 128 := cnt_congr (fun y _ => by
          show (!Nat.beq x 0 && Qf D x y) = Qf D x y
          rw [e]; rfl)
        exact Nat.le_trans (Nat.le_of_eq c) (fib_bound H1 hD x1 hx))
    rw [sumN_const_mul, sumN_bv, cnt127] at m
    exact m
  have d := decomp6 D
  rw [e6, e5, e4, e3, e2, SS1_canon] at d
  have h6 : 6 * DS (fun x y => canon x y && beta5B D x y) ≤ 3810 := by
    have : 6 * DS (fun x y => canon x y && beta5B D x y) = DS (Fp D) := by
      rw [d]
      exact Nat.le_antisymm (by lin [DS (fun x y => canon x y && beta5B D x y)])
        (by lin [DS (fun x y => canon x y && beta5B D x y)])
    rw [this]; exact T
  have sp := canon_split D
  rw [canon_total] at sp
  exact arith2032 sp h6

end FanoSections
