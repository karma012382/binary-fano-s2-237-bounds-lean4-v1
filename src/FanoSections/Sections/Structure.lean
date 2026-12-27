/-
  The structure of abstract sections (parts of Kurz, Lemma 3.2), for every section.
  * `sec_len` : 45 blocks
  * `sec_ker5` : every five-dimensional subspace `ker f` contains exactly 5 blocks
  * `focal_iff` : `ker f` is a β-flat with focal point `P` iff all blocks through `P` lie in `ker f`
  * `focal_cover` : then every point of `ker f \ {0, P}` lies on exactly one block through `P`
  * `focal_unique_f`, `focal_unique_P` : a point belongs to at most one β-flat, and a β-flat to one focal point
-/
import FanoSections.Sections.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

theorem cntL_zero_inv {α : Type} {p : α → Bool} : ∀ {l : List α}, cntL p l = 0 → ∀ a, a ∈ l → p a = false
  | [], _, _, h => nomatch h
  | b :: l, h, a, ha => by
    have h1 : bv (p b) + cntL p l = 0 := h
    have hb : bv (p b) = 0 := Nat.eq_zero_of_le_zero (h1 ▸ Nat.le_add_right _ _)
    have hl : cntL p l = 0 := Nat.eq_zero_of_le_zero (h1 ▸ Nat.le_add_left _ _)
    cases ha with
    | head => cases e : p b with
      | false => rfl
      | true => rw [e] at hb; exact nomatch hb
    | tail _ ha' => exact cntL_zero_inv hl a ha'

theorem and_true_r (b : Bool) : (b && true) = b := by cases b <;> rfl
theorem and_false_r (b : Bool) : (b && false) = false := by cases b <;> rfl

theorem sumL_bv {α : Type} (a b : Nat) (p : α → Bool) : ∀ l : List α,
    sumL (fun B => a + b * bv (p B)) l = a * l.length + b * cntL p l
  | [] => rfl
  | B :: l => by
    show (a + b * bv (p B)) + sumL _ l = a * (l.length + 1) + b * (bv (p B) + cntL p l)
    rw [sumL_bv a b p l]; nring [a, b, bv (p B), l.length, cntL p l]

theorem sumN_le_cnt {g : Nat → Nat} {p : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → g x ≤ bv (p x)) →
    sumN g n ≤ cnt p n
  | 0, _ => Nat.le_refl 0
  | n+1, h => Nat.add_le_add (sumN_le_cnt (fun x hx => h x (Nat.lt_succ_of_lt hx))) (h n (Nat.lt_succ_self n))

/-- Terms bounded by indicators with equal sums are equal. -/
theorem sumN_eq_cnt {g : Nat → Nat} {p : Nat → Bool} : ∀ {n : Nat}, (∀ x, x < n → g x ≤ bv (p x)) →
    sumN g n = cnt p n → ∀ x, x < n → g x = bv (p x)
  | 0, _, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | n+1, h, he, x, hx => by
    have h1 := sumN_le_cnt (n := n) (fun y hy => h y (Nat.lt_succ_of_lt hy))
    have h2 := h n (Nat.lt_succ_self n)
    have he' : sumN g n + g n = cnt p n + bv (p n) := he
    have e1 : sumN g n = cnt p n := Nat.le_antisymm h1 (by lin [sumN g n, g n, cnt p n, bv (p n)] using he'.symm, h2)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl e => rw [e]; exact Nat.le_antisymm h2 (by lin [sumN g n, g n, cnt p n, bv (p n)] using he'.symm, h1)
    | inr l => exact sumN_eq_cnt (fun y hy => h y (Nat.lt_succ_of_lt hy)) e1 x l

theorem cnt_nz64 : cnt (fun x => !Nat.beq x 0) 64 = 63 := by decide +kernel

theorem plane_no0 {B : List Nat} (hB : IsPlane 64 B) : inB 0 B = false := by
  cases e : inB 0 B with
  | false => rfl
  | true => have := (hB.2.2.1 0 e).1; exact absurd this (Nat.lt_irrefl 0)

theorem plane_cnt7 {B : List Nat} (hB : IsPlane 64 B) : cnt (fun x => inB x B) 64 = 7 := by
  have h := cnt_dist (n := 64) (fun _ => true) hB.2.1 (fun x hx => (hB.2.2.1 x hx).2)
  rw [cntL_full (fun _ _ => rfl), hB.1] at h
  rw [← h]; exact cnt_congr (fun x _ => (and_true_r _).symm)

/-- A section has 45 blocks. -/
theorem sec_len {K : List (List Nat)} (hK : IsSection K) : K.length = 45 := by
  have sw := sum_swap (fun x B => inB x B) 64 K
  have lhs : sumN (fun x => cntL (inB x) K) 64 = sumN (fun x => 5 * bv (!Nat.beq x 0)) 64 :=
    sumN_congr (fun x hx => by
      cases e : Nat.beq x 0 with
      | true =>
        have ex := Nat.eq_of_beq_eq_true e
        rw [ex]
        exact cntL_zero (fun B hB => plane_no0 (hK.1 B hB))
      | false =>
        have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e)
        rw [hK.2.1 x hx1 hx]; rfl)
  rw [lhs, sumN_const_mul, sumN_bv, cnt_nz64] at sw
  have rhs : sumL (fun B => cnt (fun x => inB x B) 64) K = sumL (fun _ => 7) K :=
    sumL_congr K (fun B hB => plane_cnt7 (hK.1 B hB))
  rw [rhs, sumL_const] at sw
  exact (nmul_left_cancel (Nat.succ_pos 6) (sw.symm.trans (rfl : 5 * 63 = 7 * 45)))

/-- Containment of a plane in `ker f` against its number of kernel points. -/
theorem plane_ker_bv {B : List Nat} (hB : IsPlane 64 B) (f : Nat) :
    cntL (fun x => Nat.beq (dt f x) 0) B = 3 + 4 * bv (inKerB f B) := by
  rcases plane_ker (Nat.le_of_ble_eq_true rfl) hB f with ⟨h1, h2⟩ | ⟨⟨x, hx, h1⟩, h2⟩
  · rw [h2, (inKerB_iff.mpr h1)]; rfl
  · have e : inKerB f B = false := by
      cases e' : inKerB f B with
      | false => rfl
      | true => have := inKerB_iff.mp e' x hx; rw [this] at h1; exact nomatch h1
    rw [h2, e]; rfl

/-- Every five-dimensional subspace contains 5 blocks. -/
theorem sec_ker5 {K : List (List Nat)} (hK : IsSection K) {f : Nat} (h1 : 1 ≤ f) (h2 : f < 64) :
    cntL (inKerB f) K = 5 := by
  let c : Nat → Bool := fun x => !Nat.beq x 0 && Nat.beq (dt f x) 0
  have sw := sum_swap (fun x B => inB x B && c x) 64 K
  have lhs : sumN (fun x => cntL (fun B => inB x B && c x) K) 64 = sumN (fun x => 5 * bv (c x)) 64 :=
    sumN_congr (fun x hx => by
      cases e : c x with
      | false => exact cntL_zero (fun B _ => and_false_r _)
      | true =>
        have e' := and_true_split e
        have hx0 : Nat.beq x 0 = false := by
          cases e2 : Nat.beq x 0 with
          | false => rfl
          | true => rw [e2] at e'; exact nomatch e'.1
        have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hx0)
        rw [cntL_congr K (fun B _ => and_true_r _), hK.2.1 x hx1 hx]; rfl)
  rw [lhs, sumN_const_mul, sumN_bv] at sw
  have kc : cnt c 64 = 31 := kerCount h1 h2
  rw [kc] at sw
  have rhs : sumL (fun B => cnt (fun x => inB x B && c x) 64) K =
      sumL (fun B => 3 + 4 * bv (inKerB f B)) K :=
    sumL_congr K (fun B hB => by
      have hP := hK.1 B hB
      rw [cnt_dist c hP.2.1 (fun x hx => (hP.2.2.1 x hx).2), ← plane_ker_bv hP f]
      exact cntL_congr B (fun x hx => by
        have h0 : Nat.beq x 0 = false := by
          cases e : Nat.beq x 0 with
          | false => rfl
          | true =>
            have := (hP.2.2.1 x (inB_of_mem hx)).1
            rw [Nat.eq_of_beq_eq_true e] at this; exact absurd this (Nat.lt_irrefl 0)
        show (!Nat.beq x 0 && Nat.beq (dt f x) 0) = Nat.beq (dt f x) 0
        rw [h0]; rfl))
  rw [rhs, sumL_bv, sec_len hK] at sw
  have e : 4 * cntL (inKerB f) K = 4 * 5 := Nat.le_antisymm
    (by lin [cntL (inKerB f) K] using sw.symm) (by lin [cntL (inKerB f) K] using sw)
  exact nmul_left_cancel (Nat.succ_pos 3) e

/-- All blocks in `ker f` pass through `P` iff all blocks through `P` lie in `ker f`. -/
theorem focal_iff {K : List (List Nat)} (hK : IsSection K) {f P : Nat} (hf1 : 1 ≤ f) (hf2 : f < 64)
    (hP1 : 1 ≤ P) (hP2 : P < 64) :
    (∀ B, B ∈ K → InKer f B → inB P B = true) ↔ (∀ B, B ∈ K → inB P B = true → InKer f B) := by
  have dP := hK.2.1 P hP1 hP2
  have k5 := sec_ker5 hK hf1 hf2
  constructor
  · intro h
    have sp := cntL_split (inB P) (inKerB f) K
    have e1 : cntL (fun B => inB P B && inKerB f B) K = cntL (inKerB f) K :=
      cntL_congr K (fun B hB => by
        cases e : inKerB f B with
        | false => exact and_false_r _
        | true => rw [h B hB (inKerB_iff.mp e)]; rfl)
    rw [e1, dP, k5] at sp
    have z : cntL (fun B => inB P B && !inKerB f B) K = 0 :=
      Nat.eq_zero_of_le_zero (by lin [cntL (fun B => inB P B && !inKerB f B) K] using sp.symm)
    intro B hB hPB
    have := cntL_zero_inv z B hB
    rw [hPB] at this
    cases e : inKerB f B with
    | true => exact inKerB_iff.mp e
    | false => rw [e] at this; exact nomatch this
  · intro h
    have sp := cntL_split (inKerB f) (inB P) K
    have e1 : cntL (fun B => inKerB f B && inB P B) K = cntL (inB P) K :=
      cntL_congr K (fun B hB => by
        cases e : inB P B with
        | false => exact and_false_r _
        | true => rw [inKerB_iff.mpr (h B hB e)]; rfl)
    rw [e1, dP, k5] at sp
    have z : cntL (fun B => inKerB f B && !inB P B) K = 0 :=
      Nat.eq_zero_of_le_zero (by lin [cntL (fun B => inKerB f B && !inB P B) K] using sp.symm)
    intro B hB hk
    have := cntL_zero_inv z B hB
    rw [inKerB_iff.mpr hk] at this
    cases e : inB P B with
    | true => rfl
    | false => rw [e] at this; exact nomatch this

theorem focal_blocks {K : List (List Nat)} (hK : IsSection K) {f P : Nat} (h : Focal K f P) :
    ∀ B, B ∈ K → inB P B = true → InKer f B :=
  (focal_iff hK h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h.2.2.2.2

/-- A focal point lies in its β-flat. -/
theorem focal_P_ker {K : List (List Nat)} (hK : IsSection K) {f P : Nat} (h : Focal K f P) : dt f P = 0 := by
  have dP := hK.2.1 P h.2.2.1 h.2.2.2.1
  have pos : 0 < cntL (inB P) K := by rw [dP]; exact Nat.succ_pos 4
  obtain ⟨B, hB, hPB⟩ := cntL_pos pos
  exact focal_blocks hK h B hB hPB P hPB

theorem cntL_single {r : Nat → Bool} {P : Nat} : ∀ {B : List Nat}, Dist B → inB P B = true →
    cntL (fun x => Nat.beq x P && r x) B = bv (r P)
  | [], _, h => nomatch h
  | y :: B, hd, h => by
    show bv (Nat.beq y P && r y) + cntL _ B = bv (r P)
    cases inB_cons_cases h with
    | inl e =>
      subst e
      rw [beq_self]
      have z : cntL (fun x => Nat.beq x P && r x) B = 0 := cntL_zero (fun x hx => by
        have hne : Nat.beq x P = false := beq_false_of_ne (fun e' => by
          have h1 := hd.1
          rw [e'] at hx; rw [inB_of_mem hx] at h1; exact nomatch h1)
        rw [hne]; rfl)
      rw [z]; cases r P <;> rfl
    | inr h' =>
      have hne : Nat.beq y P = false := beq_false_of_ne (fun e' => by
        have h1 := hd.1
        rw [e', h'] at h1; exact nomatch h1)
      rw [hne, cntL_single hd.2 h']; exact Nat.zero_add _

/-- The five blocks through a focal point `P` cover `ker f \ {0, P}` exactly once. -/
theorem focal_cover {K : List (List Nat)} (hK : IsSection K) {f P : Nat} (h : Focal K f P) :
    ∀ y, y < 64 → y ≠ 0 → y ≠ P → dt f y = 0 → cntL (fun B => inB P B && inB y B) K = 1 := by
  have hPk := focal_P_ker hK h
  have hfb := focal_blocks hK h
  have dP := hK.2.1 P h.2.2.1 h.2.2.2.1
  let c : Nat → Bool := fun y => (!Nat.beq y 0 && Nat.beq (dt f y) 0) && !Nat.beq y P
  -- the count for `c` is 30
  have c30 : cnt c 64 = 30 := by
    have sp := cnt_split (fun y => !Nat.beq y 0 && Nat.beq (dt f y) 0) (fun y => Nat.beq y P) 64
    rw [kerCount h.1 h.2.1] at sp
    have e1 : cnt (fun y => (!Nat.beq y 0 && Nat.beq (dt f y) 0) && Nat.beq y P) 64 =
        cnt (fun y => Nat.beq y P && (!Nat.beq y 0 && Nat.beq (dt f y) 0)) 64 :=
      cnt_congr (fun y _ => by cases Nat.beq y P <;> cases (!Nat.beq y 0 && Nat.beq (dt f y) 0) <;> rfl)
    rw [e1, cnt_single P _ h.2.2.2.1] at sp
    have hP0 : Nat.beq P 0 = false := beq_false_of_ne (fun e => by
      have := h.2.2.1; rw [e] at this; exact Nat.lt_irrefl 0 this)
    rw [hP0, hPk] at sp
    exact (nadd_left_cancel (sp.symm.trans (rfl : 31 = 1 + 30)))
  let g : Nat → Nat := fun y => cntL (fun B => (inB P B && inB y B) && c y) K
  have gle : ∀ y, y < 64 → g y ≤ bv (c y) := fun y _ => by
    show cntL (fun B => (inB P B && inB y B) && c y) K ≤ bv (c y)
    cases e : c y with
    | false => rw [cntL_zero (fun B _ => and_false_r _)]; exact Nat.le_refl 0
    | true =>
      rw [cntL_congr K (fun B _ => and_true_r _)]
      have e' := and_true_split e
      have hyP : y ≠ P := fun e2 => by rw [e2, beq_self] at e'; exact nomatch e'.2
      have := lf_count hK.2.2 (Ne.symm hyP)
      exact this
  have sw := sum_swap (fun y B => (inB P B && inB y B) && c y) 64 K
  have rhs : sumL (fun B => cnt (fun y => (inB P B && inB y B) && c y) 64) K =
      sumL (fun B => 0 + 6 * bv (inB P B)) K :=
    sumL_congr K (fun B hB => by
      have hPl := hK.1 B hB
      cases e : inB P B with
      | false =>
        show cnt _ 64 = 0 + 6 * 0
        exact cnt_zero (fun y _ => rfl)
      | true =>
        have e2 : cnt (fun y => (true && inB y B) && c y) 64 = cnt (fun y => inB y B && c y) 64 :=
          cnt_congr (fun y _ => rfl)
        rw [e2, cnt_dist c hPl.2.1 (fun x hx => (hPl.2.2.1 x hx).2)]
        have e3 : cntL c B = cntL (fun y => !Nat.beq y P) B := cntL_congr B (fun y hy => by
          have hy' := inB_of_mem hy
          have hy0 : Nat.beq y 0 = false := beq_false_of_ne (fun e4 => by
            have := (hPl.2.2.1 y hy').1; rw [e4] at this; exact Nat.lt_irrefl 0 this)
          have hyk : dt f y = 0 := hfb B hB e y hy'
          show ((!Nat.beq y 0 && Nat.beq (dt f y) 0) && !Nat.beq y P) = !Nat.beq y P
          rw [hy0, hyk]; rfl)
        rw [e3]
        have sp := cntL_split (fun _ => true) (fun y => Nat.beq y P) B
        rw [cntL_full (fun _ _ => rfl), hPl.1] at sp
        have e5 : cntL (fun y => true && Nat.beq y P) B = 1 :=
          (cntL_congr B (fun y _ => by cases Nat.beq y P <;> rfl)).trans
            (cntL_single (r := fun _ => true) hPl.2.1 e)
        have e6 : cntL (fun y => true && !Nat.beq y P) B = cntL (fun y => !Nat.beq y P) B :=
          cntL_congr B (fun y _ => by cases Nat.beq y P <;> rfl)
        rw [e5, e6] at sp
        show _ = 0 + 6 * 1
        exact (nadd_left_cancel (sp.symm.trans (rfl : 7 = 1 + 6))))
  rw [rhs, sumL_bv, dP, Nat.zero_mul, Nat.zero_add] at sw
  have sw' : sumN g 64 = cnt c 64 := by rw [c30]; exact sw
  have eq := sumN_eq_cnt gle sw'
  intro y hy hy0 hyP hyk
  have hc : c y = true := by
    show ((!Nat.beq y 0 && Nat.beq (dt f y) 0) && !Nat.beq y P) = true
    rw [beq_false_of_ne hy0, hyk, beq_false_of_ne hyP]; rfl
  have := eq y hy
  have e7 : g y = cntL (fun B => inB P B && inB y B) K := by
    show cntL (fun B => (inB P B && inB y B) && c y) K = _
    rw [hc]; exact cntL_congr K (fun B _ => and_true_r _)
  rw [← e7, this, hc]; rfl

/-- A point is the focal point of at most one β-flat. -/
theorem focal_unique_f {K : List (List Nat)} (hK : IsSection K) {f g P : Nat}
    (hf : Focal K f P) (hg : Focal K g P) : f = g := by
  have side : ∀ {f g : Nat}, Focal K f P → Focal K g P → ∀ y, y < 64 → dt f y = 0 → dt g y = 0 := by
    intro f g hf hg y hy hfy
    cases Nat.eq_zero_or_pos y with
    | inl e => rw [e]; exact dt_zero g
    | inr pos =>
      cases Nat.decEq y P with
      | isTrue e => rw [e]; exact focal_P_ker hK hg
      | isFalse ne =>
        have c1 := focal_cover hK hf y hy (Nat.ne_of_gt pos) ne hfy
        have : 0 < cntL (fun B => inB P B && inB y B) K := by rw [c1]; exact Nat.succ_pos 0
        obtain ⟨B, hB, hb⟩ := cntL_pos this
        have hb' := and_true_split hb
        exact focal_blocks hK hg B hB hb'.1 y hb'.2
  refine fun_ext hf.2.1 hg.2.1 (fun y hy => ?_)
  rcases dt_cases f y with e | e
  · rw [e, side hf hg y hy e]
  · rcases dt_cases g y with e' | e'
    · rw [side hg hf y hy e'] at e; exact nomatch e
    · rw [e, e']

/-- A β-flat has one focal point. -/
theorem focal_unique_P {K : List (List Nat)} (hK : IsSection K) {f P Q : Nat}
    (hP : Focal K f P) (hQ : Focal K f Q) : P = Q := by
  cases Nat.decEq P Q with
  | isTrue e => exact e
  | isFalse ne =>
    have l1 := lf_count hK.2.2 ne
    have m := cntL_mono (p := inKerB f) (q := fun B => inB P B && inB Q B) K (fun B hB hk => by
      rw [hP.2.2.2.2 B hB (inKerB_iff.mp hk), hQ.2.2.2.2 B hB (inKerB_iff.mp hk)]; rfl)
    rw [sec_ker5 hK hP.1 hP.2.1] at m
    have hf : False := by lin [cntL (fun B => inB P B && inB Q B) K] using m, l1
    exact hf.elim

end FanoSections
