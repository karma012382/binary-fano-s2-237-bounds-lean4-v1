/-
  Binary q-Fano planes S₂(2,3,7) and their hyperplane sections.
  * `IsDesign D` : the members of `D` are planes of F₂⁷ and two different points (that is, one
    two-dimensional subspace) lie on exactly one block.
  * `IsAlpha D P` : whenever the five-dimensional subspace `ker g ∩ ker h` contains two different blocks
    through `P`, it contains at least five blocks through `P` (the derived spread at `P` is geometric).
  * Every point lies on 21 blocks, and on 5 blocks inside any hyperplane containing it.
  * `restrict D h` : the blocks inside `ker h` in the coordinates of F₂⁶, an abstract section
    (`restrict_sec`).
-/
import FanoSections.Design.HyperplaneCoordinates
import FanoSections.Sections.Structure

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-- A binary q-Fano plane: the blocks are planes of F₂⁷ and two different points lie on exactly one block. -/
def IsDesign (D : List (List Nat)) : Prop :=
  (∀ B, B ∈ D → IsPlane 128 B) ∧
  (∀ x y, 1 ≤ x → x < 128 → 1 ≤ y → y < 128 → x ≠ y → cntL (fun B => inB x B && inB y B) D = 1)

/-- An α-point: every five-dimensional subspace containing two different blocks through `P` contains at
    least five blocks through `P`. -/
def IsAlpha (D : List (List Nat)) (P : Nat) : Prop :=
  1 ≤ P ∧ P < 128 ∧
  ∀ B C, B ∈ D → C ∈ D → inB P B = true → inB P C = true → B ≠ C →
    ∀ g h, 1 ≤ g → g < 128 → 1 ≤ h → h < 128 → g ≠ h →
      InKer g B → InKer g C → InKer h B → InKer h C →
      5 ≤ cntL (fun E => inB P E && inKerB g E && inKerB h E) D

/-- The section by the hyperplane `ker h` in the coordinates of F₂⁶. -/
def restrict (D : List (List Nat)) (h : Nat) : List (List Nat) :=
  (filtL (inKerB h) D).map (fun B => B.map (Dh h))

/-! ## 1. List tools -/

theorem cntL_filtL {α : Type} (p q : α → Bool) : ∀ l : List α,
    cntL q (filtL p l) = cntL (fun a => p a && q a) l
  | [] => rfl
  | a :: l => by
    show cntL q (if p a = true then a :: filtL p l else filtL p l) = bv (p a && q a) + cntL _ l
    cases e : p a with
    | true => show bv (q a) + cntL q (filtL p l) = bv (true && q a) + _; rw [cntL_filtL p q l]; rfl
    | false => show cntL q (filtL p l) = bv (false && q a) + _; rw [cntL_filtL p q l]; exact (Nat.zero_add _).symm

theorem inB_map {f : Nat → Nat} : ∀ {l : List Nat} {y : Nat}, inB y (l.map f) = true → ∃ x, inB x l = true ∧ f x = y
  | [], _, h => nomatch h
  | x :: l, y, h => by
    cases inB_cons_cases h with
    | inl e => exact ⟨x, inB_cons_self x l, e.symm⟩
    | inr h' => obtain ⟨z, hz, e⟩ := inB_map h'; exact ⟨z, inB_cons_of hz, e⟩

theorem inB_map_of {f : Nat → Nat} : ∀ {l : List Nat} {x : Nat}, inB x l = true → inB (f x) (l.map f) = true
  | [], _, h => nomatch h
  | z :: l, x, h => by
    cases inB_cons_cases h with
    | inl e => rw [e]; exact inB_cons_self _ _
    | inr h' => exact inB_cons_of (inB_map_of h')

theorem dist_map {f : Nat → Nat} : ∀ {l : List Nat}, Dist l →
    (∀ x y, inB x l = true → inB y l = true → f x = f y → x = y) → Dist (l.map f)
  | [], _, _ => trivial
  | x :: l, hd, hi => by
    refine ⟨?_, dist_map hd.2 (fun a b ha hb e => hi a b (inB_cons_of ha) (inB_cons_of hb) e)⟩
    cases e : inB (f x) (l.map f) with
    | false => rfl
    | true =>
      obtain ⟨z, hz, ez⟩ := inB_map e
      have := hi z x (inB_cons_of hz) (inB_cons_self x l) ez
      rw [this] at hz
      have h1 : inB x l = false := hd.1
      rw [hz] at h1; exact h1

theorem length_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [length_map' f l]

theorem mem_map' {α β : Type} {f : α → β} : ∀ {l : List α} {b : β}, b ∈ l.map f → ∃ a, a ∈ l ∧ f a = b
  | [], _, h => nomatch h
  | a :: l, b, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head l, rfl⟩
    | tail _ h' => obtain ⟨c, hc, e⟩ := mem_map' h'; exact ⟨c, List.Mem.tail a hc, e⟩

theorem cntL_pos_of {α : Type} {p : α → Bool} : ∀ {K : List α} {C : α}, C ∈ K → p C = true → 1 ≤ cntL p K
  | [], _, h, _ => nomatch h
  | a :: K, C, h, hp => by
    cases h with
    | head => show 1 ≤ bv (p _) + cntL p K; rw [hp]; exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (cntL_pos_of h' hp) (Nat.le_add_left _ _)

theorem lin_absurd1 {X : Nat} (h3 : 1 + X ≤ 1) (h2 : 1 ≤ X) : False := by lin [X] using h3, h2

/-- Pair counts at most 1 imply that no line is repeated. -/
theorem lf_of_count : ∀ {K : List (List Nat)},
    (∀ x y, x ≠ y → cntL (fun B => inB x B && inB y B) K ≤ 1) → LineFree K
  | [], _ => trivial
  | B :: K, h => by
    refine ⟨fun C hC x y hx hy hxC hyC => ?_, lf_of_count (fun x y hxy => Nat.le_trans
      (Nat.le_add_left _ _) (h x y hxy))⟩
    cases Nat.decEq x y with
    | isTrue e => exact e
    | isFalse ne =>
      have h2 := cntL_pos_of (p := fun B => inB x B && inB y B) hC
        (by show (inB x C && inB y C) = true; rw [hxC, hyC] <;> rfl)
      have h3 : bv (inB x B && inB y B) + cntL (fun B => inB x B && inB y B) K ≤ 1 := h x y ne
      rw [hx, hy] at h3
      exact (lin_absurd1 h3 h2).elim

theorem allL_map {α β : Type} (p : β → Bool) (f : α → β) : ∀ l : List α,
    allL p (l.map f) = allL (fun a => p (f a)) l
  | [] => rfl
  | a :: l => by
    show (p (f a) && allL p (l.map f)) = (p (f a) && allL _ l)
    rw [allL_map p f l]

theorem allL_congr {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ a, a ∈ l → p a = q a) →
    allL p l = allL q l
  | [], _ => rfl
  | a :: l, h => by
    show (p a && allL p l) = (q a && allL q l)
    rw [h a (List.Mem.head l), allL_congr l (fun b hb => h b (List.Mem.tail a hb))]

theorem filtL_length {α : Type} (p : α → Bool) : ∀ l : List α, (filtL p l).length = cntL p l
  | [] => rfl
  | a :: l => by
    show (if p a = true then a :: filtL p l else filtL p l).length = bv (p a) + cntL p l
    cases e : p a with
    | true => show (filtL p l).length + 1 = 1 + cntL p l; rw [filtL_length p l, Nat.add_comm]
    | false => show (filtL p l).length = 0 + cntL p l; rw [filtL_length p l, Nat.zero_add]

theorem inB_filtL {p : Nat → Bool} {l : List Nat} {x : Nat} (h : inB x (filtL p l) = true) :
    inB x l = true ∧ p x = true := by
  have := mem_filtL.mp (inB_true_iff_mem h)
  exact ⟨inB_of_mem this.1, this.2⟩

theorem dist_filtL (p : Nat → Bool) : ∀ {l : List Nat}, Dist l → Dist (filtL p l)
  | [], _ => trivial
  | a :: l, hd => by
    show Dist (if p a = true then a :: filtL p l else filtL p l)
    cases e : p a with
    | true =>
      refine ⟨?_, dist_filtL p hd.2⟩
      cases e2 : inB a (filtL p l) with
      | false => rfl
      | true => have := (inB_filtL e2).1; rw [hd.1] at this; exact this.symm
    | false => exact dist_filtL p hd.2

/-- In a list of distinct numbers one value occurs at most once. -/
theorem cnt_eq_le1 {B : List Nat} (hd : Dist B) (a : Nat) (p : Nat → Bool) :
    cntL (fun y => p y && Nat.beq y a) B ≤ 1 := by
  cases e : inB a B with
  | true =>
    have m : cntL (fun y => p y && Nat.beq y a) B ≤ cntL (fun y => Nat.beq y a && true) B :=
      cntL_mono B (fun y _ hy => by
        have := (and_true_split hy).2
        show (Nat.beq y a && true) = true
        rw [this] <;> rfl)
    rw [cntL_single hd e] at m
    exact m
  | false =>
    rw [cntL_zero (fun y hy => by
      cases eb : Nat.beq y a with
      | false => exact and_false_r _
      | true =>
        have ey := Nat.eq_of_beq_eq_true eb
        rw [ey] at hy; rw [inB_of_mem hy] at e; exact nomatch e)]
    exact Nat.zero_le 1

/-- Excluding one value lowers the count by at most one. -/
theorem cnt_avoid {B : List Nat} (hd : Dist B) (a : Nat) (p : Nat → Bool) :
    cntL p B ≤ cntL (fun y => p y && !Nat.beq y a) B + 1 := by
  have sp := cntL_split p (fun y => Nat.beq y a) B
  have h1 := cnt_eq_le1 hd a p
  lin [cntL p B, cntL (fun y => p y && Nat.beq y a) B, cntL (fun y => p y && !Nat.beq y a) B]
    using sp, h1

/-! ## 2. Planes of F₂⁷ -/

theorem plane128_no0 {B : List Nat} (hB : IsPlane 128 B) : inB 0 B = false := by
  cases e : inB 0 B with
  | false => rfl
  | true => have := (hB.2.2.1 0 e).1; exact absurd this (Nat.lt_irrefl 0)

theorem plane128_cnt7 {B : List Nat} (hB : IsPlane 128 B) : cnt (fun x => inB x B) 128 = 7 := by
  have h := cnt_dist (n := 128) (fun _ => true) hB.2.1 (fun x hx => (hB.2.2.1 x hx).2)
  rw [cntL_full (fun _ _ => rfl), hB.1] at h
  rw [← h]; exact cnt_congr (fun x _ => (and_true_r _).symm)

theorem plane_ker_bv128 {B : List Nat} (hB : IsPlane 128 B) (f : Nat) :
    cntL (fun x => Nat.beq (dt f x) 0) B = 3 + 4 * bv (inKerB f B) := by
  rcases plane_ker (Nat.le_refl 128) hB f with ⟨h1, h2⟩ | ⟨⟨x, hx, h1⟩, h2⟩
  · rw [h2, (inKerB_iff.mpr h1)]; rfl
  · have e : inKerB f B = false := by
      cases e' : inKerB f B with
      | false => rfl
      | true => have := inKerB_iff.mp e' x hx; rw [this] at h1; exact nomatch h1
    rw [h2, e]; rfl

/-- A point `P` of a plane can be taken as a generator. -/
theorem plane_span_at {B : List Nat} (hB : IsPlane 128 B) {P : Nat} (hP : inB P B = true) :
    ∃ b c, inB b B = true ∧ inB c B = true ∧ b ≠ P ∧ (∀ x, inB x B = inB x (span3 P b c)) := by
  have hd := hB.2.1
  have c7 : cntL (fun _ => true) B = 7 := (cntL_full (fun _ _ => rfl)).trans hB.1
  have a1 := cnt_avoid hd P (fun _ => true)
  rw [c7] at a1
  obtain ⟨b, hb, hb'⟩ := cntL_pos (p := fun y => true && !Nat.beq y P) (l := B)
    (by lin [cntL (fun y => true && !Nat.beq y P) B] using a1)
  have bP : b ≠ P := Nat.ne_of_beq_eq_false (by
    cases e : Nat.beq b P with
    | false => rfl
    | true => rw [e] at hb'; exact absurd hb' (by decide))
  have a2 := cnt_avoid hd b (fun y => true && !Nat.beq y P)
  have a3 := cnt_avoid hd (vx P b) (fun y => (true && !Nat.beq y P) && !Nat.beq y b)
  obtain ⟨c, hc, hc'⟩ := cntL_pos (p := fun y => ((true && !Nat.beq y P) && !Nat.beq y b) && !Nat.beq y (vx P b))
    (l := B) (by
      lin [cntL (fun y => true && !Nat.beq y P) B, cntL (fun y => (true && !Nat.beq y P) && !Nat.beq y b) B,
        cntL (fun y => ((true && !Nat.beq y P) && !Nat.beq y b) && !Nat.beq y (vx P b)) B] using a1, a2, a3)
  have t := and_true_split hc'
  have t2 := and_true_split t.1
  have t3 := and_true_split t2.1
  have ne_of : ∀ {u v : Nat}, (!Nat.beq u v) = true → u ≠ v := fun {u v} h => Nat.ne_of_beq_eq_false (by
    cases e : Nat.beq u v with
    | false => rfl
    | true => rw [e] at h; exact absurd h (by decide))
  have hb_B : inB b B = true := inB_of_mem hb
  have hc_B : inB c B = true := inB_of_mem hc
  have g := plane_gen (Nat.le_refl 128) hB P b c hP hb_B hc_B (fun e => bP e.symm) (ne_of t3.2) (ne_of t2.2) (ne_of t.2)
  exact ⟨b, c, hb_B, hc_B, bP, g.2.2.2.2⟩

/-- A functional vanishing on the generators vanishes on the plane. -/
theorem ker_of_gens {B : List Nat} {a b c g : Nat} (hm : ∀ x, inB x B = inB x (span3 a b c))
    (ha : dt g a = 0) (hb : dt g b = 0) (hc : dt g c = 0) : InKer g B := fun y hy => by
  rcases span3_ker g a b c with ⟨_, _, _, h7⟩ | ⟨h1, _⟩
  · have hall := cntL_full_inv (l := span3 a b c) h7
    rw [hm] at hy
    exact Nat.eq_of_beq_eq_true (hall y (inB_true_iff_mem hy))
  · rcases h1 with e | e | e
    · rw [ha] at e; exact absurd e (by decide)
    · rw [hb] at e; exact absurd e (by decide)
    · rw [hc] at e; exact absurd e (by decide)

/-! ## 3. Constants counted by the kernel -/

theorem cnt126_all : allN (fun x => Nat.beq x 0 ||
    Nat.beq (cnt (fun y => !Nat.beq y 0 && !Nat.beq y x) 128) 126) 128 = true := by decide +kernel

theorem cnt63_all : allN (fun h => Nat.beq h 0 ||
    Nat.beq (cnt (fun y => !Nat.beq y 0 && Nat.beq (dt h y) 0) 128) 63) 128 = true := by decide +kernel

theorem ne0_of_pos {x : Nat} (h : 1 ≤ x) : Nat.beq x 0 = false :=
  beq_false_of_ne (fun e => by rw [e] at h; exact Nat.lt_irrefl 0 h)

theorem cnt126 {x : Nat} (h1 : 1 ≤ x) (h2 : x < 128) :
    cnt (fun y => !Nat.beq y 0 && !Nat.beq y x) 128 = 126 := by
  have := allN_sound cnt126_all x h2
  rw [ne0_of_pos h1] at this
  exact Nat.eq_of_beq_eq_true this

theorem cnt63 {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) :
    cnt (fun y => !Nat.beq y 0 && Nat.beq (dt h y) 0) 128 = 63 := by
  have := allN_sound cnt63_all h h2
  rw [ne0_of_pos h1] at this
  exact Nat.eq_of_beq_eq_true this

theorem cnt62 {h x : Nat} (h1 : 1 ≤ h) (h2 : h < 128) (x1 : 1 ≤ x) (x2 : x < 128) (hx : dt h x = 0) :
    cnt (fun y => !Nat.beq y 0 && (!Nat.beq y x && Nat.beq (dt h y) 0)) 128 = 62 := by
  have sp := cnt_split (fun y => !Nat.beq y 0 && Nat.beq (dt h y) 0) (fun y => Nat.beq y x) 128
  rw [cnt63 h1 h2] at sp
  have s1 : cnt (fun y => (!Nat.beq y 0 && Nat.beq (dt h y) 0) && Nat.beq y x) 128 = 1 := by
    have e := cnt_single x (fun y => !Nat.beq y 0 && Nat.beq (dt h y) 0) x2
    rw [ne0_of_pos x1, hx] at e
    exact (cnt_congr (fun y _ => by
      cases Nat.beq y 0 <;> cases Nat.beq (dt h y) 0 <;> cases Nat.beq y x <;> rfl)).trans e
  rw [s1] at sp
  have s2 : cnt (fun y => !Nat.beq y 0 && (!Nat.beq y x && Nat.beq (dt h y) 0)) 128 =
      cnt (fun y => (!Nat.beq y 0 && Nat.beq (dt h y) 0) && !Nat.beq y x) 128 :=
    cnt_congr (fun y _ => by
      cases Nat.beq y 0 <;> cases Nat.beq (dt h y) 0 <;> cases Nat.beq y x <;> rfl)
  rw [s2]
  exact Nat.le_antisymm
    (by lin [cnt (fun y => (!Nat.beq y 0 && Nat.beq (dt h y) 0) && !Nat.beq y x) 128] using sp.symm)
    (by lin [cnt (fun y => (!Nat.beq y 0 && Nat.beq (dt h y) 0) && !Nat.beq y x) 128] using sp)

/-! ## 4. 21 blocks through a point, 5 of them in a hyperplane -/

theorem sumL_bv2 {α : Type} (a b : Nat) (p q : α → Bool) : ∀ l : List α,
    sumL (fun B => a * bv (p B) + b * bv (q B)) l = a * cntL p l + b * cntL q l
  | [] => rfl
  | B :: l => by
    show (a * bv (p B) + b * bv (q B)) + sumL _ l = a * (bv (p B) + cntL p l) + b * (bv (q B) + cntL q l)
    rw [sumL_bv2 a b p q l]
    nring [a, b, bv (p B), bv (q B), cntL p l, cntL q l]

theorem design_deg21 {D : List (List Nat)} (hD : IsDesign D) {x : Nat} (h1 : 1 ≤ x) (h2 : x < 128) :
    cntL (inB x) D = 21 := by
  have sw := sum_swap (fun y B => inB x B && (inB y B && !Nat.beq y x)) 128 D
  have lhs : sumN (fun y => cntL (fun B => inB x B && (inB y B && !Nat.beq y x)) D) 128 =
      sumN (fun y => bv (!Nat.beq y 0 && !Nat.beq y x)) 128 := sumN_congr (fun y hy => by
    cases e0 : Nat.beq y 0 with
    | true =>
      have ey := Nat.eq_of_beq_eq_true e0
      subst ey
      exact cntL_zero (fun B hB => by
        show (inB x B && (inB 0 B && !Nat.beq 0 x)) = false
        rw [plane128_no0 (hD.1 B hB)]; exact and_false_r _)
    | false =>
      cases ex : Nat.beq y x with
      | true => exact cntL_zero (fun B _ => by cases inB x B <;> cases inB y B <;> rfl)
      | false =>
        have yne : x ≠ y := fun e => by rw [e, beq_self] at ex; exact nomatch ex
        have y1 : 1 ≤ y := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e0)
        exact (cntL_congr D (fun B _ => by cases inB x B <;> cases inB y B <;> rfl)).trans
          (hD.2 x y h1 h2 y1 hy yne))
  rw [lhs, sumN_bv, cnt126 h1 h2] at sw
  have rhs : sumL (fun B => cnt (fun y => inB x B && (inB y B && !Nat.beq y x)) 128) D =
      sumL (fun B => 0 + 6 * bv (inB x B)) D := sumL_congr D (fun B hB => by
    have hP := hD.1 B hB
    cases e : inB x B with
    | false => exact cnt_zero (fun _ _ => rfl)
    | true =>
      show cnt (fun y => inB y B && !Nat.beq y x) 128 = 6
      have sp := cnt_split (fun y => inB y B) (fun y => Nat.beq y x) 128
      rw [plane128_cnt7 hP] at sp
      have s1 : cnt (fun y => inB y B && Nat.beq y x) 128 = 1 := by
        have e1 := cnt_single x (fun y => inB y B) h2
        rw [e] at e1
        exact (cnt_congr (fun y _ => by cases inB y B <;> cases Nat.beq y x <;> rfl)).trans e1
      rw [s1] at sp
      exact Nat.le_antisymm (by lin [cnt (fun y => inB y B && !Nat.beq y x) 128] using sp.symm)
        (by lin [cnt (fun y => inB y B && !Nat.beq y x) 128] using sp))
  rw [rhs, sumL_bv, Nat.zero_mul, Nat.zero_add] at sw
  exact nmul_left_cancel (by decide : 0 < 6) (sw.symm.trans (rfl : 126 = 6 * 21))

theorem design_hdeg5 {D : List (List Nat)} (hD : IsDesign D) {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128)
    {x : Nat} (x1 : 1 ≤ x) (x2 : x < 128) (hx : dt h x = 0) :
    cntL (fun B => inB x B && inKerB h B) D = 5 := by
  have sw := sum_swap (fun y B => inB x B && (inB y B && (!Nat.beq y x && Nat.beq (dt h y) 0))) 128 D
  have lhs : sumN (fun y => cntL (fun B => inB x B && (inB y B && (!Nat.beq y x && Nat.beq (dt h y) 0))) D) 128 =
      sumN (fun y => bv (!Nat.beq y 0 && (!Nat.beq y x && Nat.beq (dt h y) 0))) 128 := sumN_congr (fun y hy => by
    cases e0 : Nat.beq y 0 with
    | true =>
      have ey := Nat.eq_of_beq_eq_true e0
      subst ey
      exact cntL_zero (fun B hB => by
        show (inB x B && (inB 0 B && (!Nat.beq 0 x && Nat.beq (dt h 0) 0))) = false
        rw [plane128_no0 (hD.1 B hB)]; exact and_false_r _)
    | false =>
      cases ex : Nat.beq y x with
      | true => exact cntL_zero (fun B _ => by cases inB x B <;> cases inB y B <;> rfl)
      | false =>
        cases ek : Nat.beq (dt h y) 0 with
        | false => exact cntL_zero (fun B _ => by cases inB x B <;> cases inB y B <;> rfl)
        | true =>
          have yne : x ≠ y := fun e => by rw [e, beq_self] at ex; exact nomatch ex
          have y1 : 1 ≤ y := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e0)
          exact (cntL_congr D (fun B _ => by cases inB x B <;> cases inB y B <;> rfl)).trans
            (hD.2 x y x1 x2 y1 hy yne))
  rw [lhs, sumN_bv, cnt62 h1 h2 x1 x2 hx] at sw
  have rhs : sumL (fun B => cnt (fun y => inB x B && (inB y B && (!Nat.beq y x && Nat.beq (dt h y) 0))) 128) D =
      sumL (fun B => 2 * bv (inB x B) + 4 * bv (inB x B && inKerB h B)) D := sumL_congr D (fun B hB => by
    have hP := hD.1 B hB
    cases e : inB x B with
    | false => exact cnt_zero (fun _ _ => rfl)
    | true =>
      show cnt (fun y => inB y B && (!Nat.beq y x && Nat.beq (dt h y) 0)) 128 = 2 * 1 + 4 * bv (inKerB h B)
      have cd := cnt_dist (n := 128) (fun y => !Nat.beq y x && Nat.beq (dt h y) 0) hP.2.1
        (fun z hz => (hP.2.2.1 z hz).2)
      rw [cd]
      have sp := cntL_split (fun y => Nat.beq (dt h y) 0) (fun y => Nat.beq y x) B
      rw [plane_ker_bv128 hP h] at sp
      have s1 : cntL (fun y => Nat.beq (dt h y) 0 && Nat.beq y x) B = 1 := by
        have e1 := cntL_single (r := fun y => Nat.beq (dt h y) 0) hP.2.1 e
        rw [hx] at e1
        exact (cntL_congr B (fun y _ => by cases Nat.beq (dt h y) 0 <;> cases Nat.beq y x <;> rfl)).trans e1
      rw [s1] at sp
      have s2 : cntL (fun y => !Nat.beq y x && Nat.beq (dt h y) 0) B =
          cntL (fun y => Nat.beq (dt h y) 0 && !Nat.beq y x) B :=
        cntL_congr B (fun y _ => by cases Nat.beq (dt h y) 0 <;> cases Nat.beq y x <;> rfl)
      rw [s2]
      exact Nat.le_antisymm
        (by lin [cntL (fun y => Nat.beq (dt h y) 0 && !Nat.beq y x) B, bv (inKerB h B)] using sp.symm)
        (by lin [cntL (fun y => Nat.beq (dt h y) 0 && !Nat.beq y x) B, bv (inKerB h B)] using sp))
  rw [rhs, sumL_bv2, design_deg21 hD x1 x2] at sw
  have e4 : 4 * cntL (fun B => inB x B && inKerB h B) D = 4 * 5 := Nat.le_antisymm
    (by lin [cntL (fun B => inB x B && inKerB h B) D] using sw.symm)
    (by lin [cntL (fun B => inB x B && inKerB h B) D] using sw)
  exact nmul_left_cancel (by decide : 0 < 4) e4

/-! ## 5. A hyperplane section of a design is an abstract section -/

theorem mem_restrict {D : List (List Nat)} {h : Nat} {B' : List Nat} (hB' : B' ∈ restrict D h) :
    ∃ B, B ∈ D ∧ inKerB h B = true ∧ B' = B.map (Dh h) := by
  obtain ⟨B, hB, e⟩ := mem_map' hB'
  have := mem_filtL.mp hB
  exact ⟨B, this.1, this.2, e.symm⟩

theorem inB_res {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {B : List Nat} (hB : IsPlane 128 B)
    (hk : inKerB h B = true) {u : Nat} (hu : inB u (B.map (Dh h)) = true) :
    1 ≤ u ∧ u < 64 ∧ inB (Eh h u) B = true := by
  obtain ⟨x, hx, e⟩ := inB_map hu
  have r := hB.2.2.1 x hx
  have kx : dt h x = 0 := inKerB_iff.mp hk x hx
  subst e
  refine ⟨Nat.pos_of_ne_zero (Dh_ne0 h1 h2 r.2 kx (fun e0 => by rw [e0] at r; exact Nat.lt_irrefl 0 r.1)),
    Dh_lt h1 h2 r.2, ?_⟩
  rw [ED h1 h2 r.2 kx]; exact hx

theorem inB_res_eq {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {B : List Nat} (hB : IsPlane 128 B)
    (hk : inKerB h B = true) {u : Nat} (hu : u < 64) : inB u (B.map (Dh h)) = inB (Eh h u) B := by
  cases e : inB (Eh h u) B with
  | true => have := inB_map_of (f := Dh h) e; rw [DE h1 h2 hu] at this; exact this
  | false =>
    cases e2 : inB u (B.map (Dh h)) with
    | false => rfl
    | true => have t := (inB_res h1 h2 hB hk e2).2.2; rw [e] at t; exact t.symm

theorem restrict_plane {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {B : List Nat} (hB : IsPlane 128 B)
    (hk : inKerB h B = true) : IsPlane 64 (B.map (Dh h)) := by
  have r := hB.2.2.1
  have k : ∀ x, inB x B = true → dt h x = 0 := inKerB_iff.mp hk
  refine ⟨(length_map' _ B).trans hB.1, dist_map hB.2.1 (fun x y hx hy e =>
    Dh_inj h1 h2 (r x hx).2 (r y hy).2 (k x hx) (k y hy) e), fun u hu =>
    ⟨(inB_res h1 h2 hB hk hu).1, (inB_res h1 h2 hB hk hu).2.1⟩, fun u v hu hv huv => ?_⟩
  obtain ⟨x, hx, ex⟩ := inB_map hu
  obtain ⟨y, hy, ey⟩ := inB_map hv
  have hxy : x ≠ y := fun e => huv (by rw [← ex, ← ey, e])
  have := inB_map_of (f := Dh h) (hB.2.2.2 x y hx hy hxy)
  rw [Dh_vx h1 h2, ex, ey] at this; exact this

theorem restrict_cnt (D : List (List Nat)) (h : Nat) (p : List Nat → Bool) :
    cntL p (restrict D h) = cntL (fun B => inKerB h B && p (B.map (Dh h))) D := by
  show cntL p ((filtL (inKerB h) D).map (fun B => B.map (Dh h))) = _
  exact (cntL_map p (fun B => B.map (Dh h)) (filtL (inKerB h) D)).trans
    (cntL_filtL (inKerB h) (fun B => p (B.map (Dh h))) D)

/-- The hyperplane sections of a design are abstract sections in the sense of Kurz, Definition 3.1. -/
theorem restrict_sec {D : List (List Nat)} (hD : IsDesign D) {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) :
    IsSection (restrict D h) := by
  refine ⟨fun B' hB' => ?_, fun u u1 u2 => ?_, lf_of_count (fun u v huv => ?_)⟩
  · obtain ⟨B, hB, hk, e⟩ := mem_restrict hB'
    rw [e]; exact restrict_plane h1 h2 (hD.1 B hB) hk
  · rw [restrict_cnt]
    have e : cntL (fun B => inKerB h B && inB u (B.map (Dh h))) D =
        cntL (fun B => inB (Eh h u) B && inKerB h B) D := cntL_congr D (fun B hB => by
      cases ek : inKerB h B with
      | false => cases inB (Eh h u) B <;> rfl
      | true => rw [inB_res_eq h1 h2 (hD.1 B hB) ek u2]; cases inB (Eh h u) B <;> rfl)
    rw [e]
    exact design_hdeg5 hD h1 h2 (Nat.pos_of_ne_zero (Eh_ne0 h1 h2 u2 (fun e0 => by
      rw [e0] at u1; exact Nat.lt_irrefl 0 u1))) (Eh_lt h u) (Eh_ker h1 h2 u)
  · rw [restrict_cnt]
    cases Nat.eq_zero_or_pos (cntL (fun B => inKerB h B && (inB u (B.map (Dh h)) && inB v (B.map (Dh h)))) D) with
    | inl z => rw [z]; exact Nat.zero_le 1
    | inr pos =>
      obtain ⟨B0, hB0, hp0⟩ := cntL_pos pos
      have a0 := and_true_split hp0
      have a1 := and_true_split a0.2
      have ru := inB_res h1 h2 (hD.1 B0 hB0) a0.1 a1.1
      have rv := inB_res h1 h2 (hD.1 B0 hB0) a0.1 a1.2
      have ne : Eh h u ≠ Eh h v := fun e => huv (by rw [← DE h1 h2 ru.2.1, e, DE h1 h2 rv.2.1])
      have pr := hD.2 (Eh h u) (Eh h v) (Nat.pos_of_ne_zero (Eh_ne0 h1 h2 ru.2.1 (fun e0 => by
        have := ru.1; rw [e0] at this; exact Nat.lt_irrefl 0 this))) (Eh_lt h u)
        (Nat.pos_of_ne_zero (Eh_ne0 h1 h2 rv.2.1 (fun e0 => by
        have := rv.1; rw [e0] at this; exact Nat.lt_irrefl 0 this))) (Eh_lt h v) ne
      rw [← pr]
      exact cntL_mono D (fun B hB hp => by
        have b0 := and_true_split hp
        have b1 := and_true_split b0.2
        show (inB (Eh h u) B && inB (Eh h v) B) = true
        rw [(inB_res h1 h2 (hD.1 B hB) b0.1 b1.1).2.2, (inB_res h1 h2 (hD.1 B hB) b0.1 b1.2).2.2] <;> rfl)

/-! ## 6. Finding a nonzero functional by the pigeonhole principle -/

theorem anyN_false {p : Nat → Bool} : ∀ {n : Nat}, anyN p n = false → ∀ x, x < n → p x = false
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n+1, h, x, hx => by
    have h' := or_false_split h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl e => rw [e]; exact h'.2
    | inr lt => exact anyN_false h'.1 x lt

theorem digit2 {a b c d : Nat} (ha : a < 2) (hc : c < 2) (e : a + 2 * b = c + 2 * d) : a = c ∧ b = d := by
  have m1 := md2 b ha
  have m2' := md2 d hc
  have q1 := dv2 b ha
  have q2 := dv2 d hc
  rw [e] at m1 q1
  exact ⟨m1.symm.trans m2', q1.symm.trans q2⟩

/-- The pattern of values on five vectors. -/
def pat5 (v1 v2 v3 v4 v5 k : Nat) : Nat :=
  dt k v1 + 2 * (dt k v2 + 2 * (dt k v3 + 2 * (dt k v4 + 2 * dt k v5)))

theorem pat5_lt (v1 v2 v3 v4 v5 k : Nat) : pat5 v1 v2 v3 v4 v5 k < 32 := by
  have d1 := dt_lt2 k v1
  have d2 := dt_lt2 k v2
  have d3 := dt_lt2 k v3
  have d4 := dt_lt2 k v4
  have d5 := dt_lt2 k v5
  have b4 : dt k v4 + 2 * dt k v5 < 4 := by lin [dt k v4, dt k v5] using d4, d5, d5
  have b3 : dt k v3 + 2 * (dt k v4 + 2 * dt k v5) < 8 := by
    lin [dt k v3, dt k v4, dt k v5] using d3, b4, b4
  have b2 : dt k v2 + 2 * (dt k v3 + 2 * (dt k v4 + 2 * dt k v5)) < 16 := by
    lin [dt k v2, dt k v3, dt k v4, dt k v5] using d2, b3, b3
  show dt k v1 + 2 * (dt k v2 + 2 * (dt k v3 + 2 * (dt k v4 + 2 * dt k v5))) < 32
  lin [dt k v1, dt k v2, dt k v3, dt k v4, dt k v5] using d1, b2, b2

theorem pat5_eq {v1 v2 v3 v4 v5 i j : Nat} (e : pat5 v1 v2 v3 v4 v5 i = pat5 v1 v2 v3 v4 v5 j) :
    dt i v1 = dt j v1 ∧ dt i v2 = dt j v2 ∧ dt i v3 = dt j v3 ∧ dt i v4 = dt j v4 ∧ dt i v5 = dt j v5 := by
  have r1 := digit2 (dt_lt2 i v1) (dt_lt2 j v1) e
  have r2 := digit2 (dt_lt2 i v2) (dt_lt2 j v2) r1.2
  have r3 := digit2 (dt_lt2 i v3) (dt_lt2 j v3) r2.2
  have r4 := digit2 (dt_lt2 i v4) (dt_lt2 j v4) r3.2
  exact ⟨r1.1, r2.1, r3.1, r4.1, r4.2⟩

theorem dt_same {i j v : Nat} (e : dt i v = dt j v) : dt (vx i j) v = 0 := by
  rw [vx_dt, e]; rcases dt_cases j v with e' | e' <;> rw [e'] <;> rfl

/-- Five vectors of F₂⁶ are killed by some nonzero functional. -/
theorem kill5 (v1 v2 v3 v4 v5 : Nat) : ∃ k, 1 ≤ k ∧ k < 64 ∧
    dt k v1 = 0 ∧ dt k v2 = 0 ∧ dt k v3 = 0 ∧ dt k v4 = 0 ∧ dt k v5 = 0 := by
  cases e : anyN (fun i => anyN (fun j => !Nat.beq i j &&
      Nat.beq (pat5 v1 v2 v3 v4 v5 i) (pat5 v1 v2 v3 v4 v5 j)) 64) 64 with
  | true =>
    obtain ⟨i, hi, e1⟩ := anyN_sound e
    obtain ⟨j, hj, e2⟩ := anyN_sound e1
    have a := and_true_split e2
    have ij : i ≠ j := Nat.ne_of_beq_eq_false (by
      cases e3 : Nat.beq i j with
      | false => rfl
      | true => have := a.1; rw [e3] at this; exact absurd this (by decide))
    have pe := pat5_eq (Nat.eq_of_beq_eq_true a.2)
    refine ⟨vx i j, Nat.pos_of_ne_zero (vx_ne_zero (Nat.lt_trans hi (by decide)) (Nat.lt_trans hj (by decide)) ij),
      vx_lt64 hi hj, dt_same pe.1, dt_same pe.2.1, dt_same pe.2.2.1, dt_same pe.2.2.2.1, dt_same pe.2.2.2.2⟩
  | false =>
    have inj : ∀ i j, i < 64 → j < 64 → pat5 v1 v2 v3 v4 v5 i = pat5 v1 v2 v3 v4 v5 j → i = j := by
      intro i j hi hj pe
      have f1 := anyN_false (anyN_false e i hi) j hj
      rw [pe, beq_self] at f1
      cases e3 : Nat.beq i j with
      | true => exact Nat.eq_of_beq_eq_true e3
      | false => rw [e3] at f1; exact absurd f1 (by decide)
    have := pigeon (n := 32) (m := 64) (fun i => ⟨pat5 v1 v2 v3 v4 v5 i.val, pat5_lt _ _ _ _ _ _⟩)
      (fun i j h => Fin.eq_of_val_eq (inj i.val j.val i.isLt j.isLt (congrArg Fin.val h)))
    exact absurd this (by decide)

/-- A nonzero functional takes the value 1. -/
theorem nz_wit {k : Nat} (k1 : 1 ≤ k) (k2 : k < 64) : ∃ w, w < 64 ∧ dt k w = 1 := by
  have c := allN_sound fun_ext_all k k2
  rw [ne0_of_pos k1] at c
  obtain ⟨w, hw, ew⟩ := anyN_sound c
  exact ⟨w, hw, Nat.eq_of_beq_eq_true ew⟩

/-- The lift of a nonzero functional on `ker h` is neither `0` nor `h`. -/
theorem lift_props {h k : Nat} (h1 : 1 ≤ h) (h2 : h < 128) (k1 : 1 ≤ k) (k2 : k < 64) :
    1 ≤ liftF h k ∧ liftF h k < 128 ∧ liftF h k ≠ h ∧ ∀ x, dt (liftF h k) x = dt k (Dh h x) := by
  obtain ⟨w, hw, dw⟩ := nz_wit k1 k2
  have t : dt (liftF h k) (Eh h w) = 1 := by rw [liftF_dt, DE h1 h2 hw]; exact dw
  refine ⟨Nat.pos_of_ne_zero (fun e => ?_), liftF_lt h k, fun e => ?_, liftF_dt h k⟩
  · rw [e, zero_dt] at t; exact absurd t (by decide)
  · rw [e, Eh_ker h1 h2] at t; exact absurd t (by decide)

/-! ## 7. An α-point is a focal point of every section through it -/

theorem split_zero {A B1 B2 : Nat} (sp : A = B1 + B2) (s5 : A = 5) (t1 : 5 ≤ B1) : B2 = 0 :=
  Nat.eq_zero_of_le_zero (by lin [A, B1, B2] using sp.symm, s5, t1)

theorem pos_of_split {A X Y Z : Nat} (sp : A = X + Y) (c5 : A = 5) (mo : X ≤ Z) (pr : Z = 1) : 0 < Y := by
  lin [A, X, Y, Z] using sp, c5.symm, mo, pr

/-- Another block through `P` inside `ker h` that avoids `b`. -/
theorem other_block {D : List (List Nat)} (hD : IsDesign D) {h P b : Nat} (h1 : 1 ≤ h) (h2 : h < 128)
    (P1 : 1 ≤ P) (P2 : P < 128) (hPh : dt h P = 0) {B : List Nat} (hBD : B ∈ D)
    (hb : inB b B = true) (hbP : b ≠ P) :
    ∃ C, C ∈ D ∧ inB P C = true ∧ inKerB h C = true ∧ inB b C = false := by
  have c5 := design_hdeg5 hD h1 h2 P1 P2 hPh
  have sp := cntL_split (fun E => inB P E && inKerB h E) (inB b) D
  have hb' := (hD.1 B hBD).2.2.1 b hb
  have pr := hD.2 P b P1 P2 hb'.1 hb'.2 (fun e => hbP e.symm)
  have mo : cntL (fun E => (inB P E && inKerB h E) && inB b E) D ≤ cntL (fun B => inB P B && inB b B) D :=
    cntL_mono D (fun E _ hE => by
      have a := and_true_split hE
      have a2 := and_true_split a.1
      show (inB P E && inB b E) = true
      rw [a2.1, a.2] <;> rfl)
  obtain ⟨C, hC, hp⟩ := cntL_pos (pos_of_split sp c5 mo pr)
  have a := and_true_split hp
  have a2 := and_true_split a.1
  refine ⟨C, hC, a2.1, a2.2, ?_⟩
  cases e : inB b C with
  | false => rfl
  | true => have := a.2; rw [e] at this; exact absurd this (by decide)

theorem inKerB_lift (h k : Nat) (E : List Nat) : inKerB k (E.map (Dh h)) = inKerB (liftF h k) E := by
  show allL _ (E.map (Dh h)) = allL _ E
  rw [allL_map]
  exact allL_congr E (fun y _ => by
    show Nat.beq (dt k (Dh h y)) 0 = Nat.beq (dt (liftF h k) y) 0
    rw [liftF_dt])

/-- An α-point `P` is a focal point of every hyperplane section containing it (the concluding part of Kurz,
    Lemma 2.2(c)). -/
theorem alpha_focus {D : List (List Nat)} (hD : IsDesign D) {P h : Nat} (hP : IsAlpha D P)
    (h1 : 1 ≤ h) (h2 : h < 128) (hPh : dt h P = 0) : IsFocus (restrict D h) (Dh h P) := by
  obtain ⟨P1, P2, hA⟩ := hP
  have c5 := design_hdeg5 hD h1 h2 P1 P2 hPh
  obtain ⟨B, hBD, hBp⟩ := cntL_pos (p := fun B => inB P B && inKerB h B) (l := D)
    (by rw [c5]; exact Nat.succ_pos 4)
  have hB := hD.1 B hBD
  have hPB := (and_true_split hBp).1
  have hBk := (and_true_split hBp).2
  obtain ⟨b, c, hb, _, hbP, hmB⟩ := plane_span_at hB hPB
  obtain ⟨C, hCD, hPC, hCk, hbC⟩ := other_block hD h1 h2 P1 P2 hPh hBD hb hbP
  have hC := hD.1 C hCD
  obtain ⟨b', c', _, _, _, hmC⟩ := plane_span_at hC hPC
  have hBC : B ≠ C := fun e => by rw [e] at hb; rw [hb] at hbC; exact nomatch hbC
  obtain ⟨k, k1, k2, z1, z2, z3, z4, z5⟩ := kill5 (Dh h P) (Dh h b) (Dh h c) (Dh h b') (Dh h c')
  obtain ⟨g1, g2, gh, gdt⟩ := lift_props h1 h2 k1 k2
  have kB : InKer (liftF h k) B := ker_of_gens hmB (by rw [gdt]; exact z1) (by rw [gdt]; exact z2)
    (by rw [gdt]; exact z3)
  have kC : InKer (liftF h k) C := ker_of_gens hmC (by rw [gdt]; exact z1) (by rw [gdt]; exact z4)
    (by rw [gdt]; exact z5)
  have a5 := hA B C hBD hCD hPB hPC hBC (liftF h k) h g1 g2 h1 h2 gh kB kC
    (inKerB_iff.mp hBk) (inKerB_iff.mp hCk)
  have K := restrict_sec hD h1 h2
  have tr : cntL (fun E' => inKerB k E' && inB (Dh h P) E') (restrict D h) =
      cntL (fun E => inB P E && inKerB (liftF h k) E && inKerB h E) D := by
    rw [restrict_cnt]
    exact cntL_congr D (fun E hE => by
      show (inKerB h E && (inKerB k (E.map (Dh h)) && inB (Dh h P) (E.map (Dh h)))) =
        (inB P E && inKerB (liftF h k) E && inKerB h E)
      cases ek : inKerB h E with
      | false => cases inB P E <;> cases inKerB (liftF h k) E <;> rfl
      | true =>
        rw [inKerB_lift, inB_res_eq h1 h2 (hD.1 E hE) ek (Dh_lt h1 h2 P2), ED h1 h2 P2 hPh]
        cases inB P E <;> cases inKerB (liftF h k) E <;> rfl)
  have s5 := sec_ker5 K k1 k2
  have sp := cntL_split (inKerB k) (inB (Dh h P)) (restrict D h)
  have t1 : 5 ≤ cntL (fun E' => inKerB k E' && inB (Dh h P) E') (restrict D h) :=
    Nat.le_trans a5 (Nat.le_of_eq tr.symm)
  have z := split_zero sp s5 t1
  have P0 : P ≠ 0 := fun e => by rw [e] at P1; exact Nat.lt_irrefl 0 P1
  refine ⟨k, k1, k2, Nat.pos_of_ne_zero (Dh_ne0 h1 h2 P2 hPh P0), Dh_lt h1 h2 P2, fun E' hE' hk => ?_⟩
  have t := cntL_zero_inv z E' hE'
  rw [inKerB_iff.mpr hk] at t
  cases e : inB (Dh h P) E' with
  | true => rfl
  | false => rw [e] at t; exact absurd t (by decide)

end FanoSections
