/-
  Planes: the three-dimensional subspaces, given by their seven nonzero points.
  * `IsPlane N B` : `B` has seven different points `1 ≤ x < N` and the sum of two different points of `B`
    belongs to `B` (`N = 64` for F₂⁶, `N = 128` for F₂⁷; with the zero vector this is a subspace of size 8).
  * `plane_span` : there are generators `a, b, c` such that `B` consists of the seven points `span3 a b c`.
  * `plane_ker` : 7 or 3 of the seven points lie in the kernel of a functional `f`.
-/
import FanoSections.Geometry.XorNormalForm

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-- Closed under sums of two different points. -/
def Closed (B : List Nat) : Prop :=
  ∀ x y, inB x B = true → inB y B = true → x ≠ y → inB (vx x y) B = true

/-- All points lie in the range `1 ≤ x < N`. -/
def InRange (N : Nat) (B : List Nat) : Prop := ∀ x, inB x B = true → 1 ≤ x ∧ x < N

/-- A plane, given by its seven nonzero points. -/
def IsPlane (N : Nat) (B : List Nat) : Prop :=
  B.length = 7 ∧ Dist B ∧ InRange N B ∧ Closed B

/-- The seven points spanned by three generators. -/
def span3 (a b c : Nat) : List Nat := [a, b, vx a b, c, vx a c, vx b c, vx (vx a b) c]

/-- Linear independence of three vectors. -/
def Indep (a b c : Nat) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ c ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ vx a b

theorem inB_false_of {x : Nat} : ∀ {l : List Nat}, (∀ y, inB y l = true → y ≠ x) → inB x l = false
  | [], _ => rfl
  | y :: l, h => by
    show (Nat.beq x y || inB x l) = false
    have h1 : Nat.beq x y = false := beq_false_of_ne (fun e => h y (inB_cons_self y l) e.symm)
    rw [h1, inB_false_of (fun z hz => h z (inB_cons_of hz))]; rfl

theorem inB_true_iff_mem : ∀ {x : Nat} {l : List Nat}, inB x l = true → x ∈ l
  | _, [], h => Bool.noConfusion h
  | x, y :: l, h => by
    cases inB_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head l
    | inr h' => exact List.Mem.tail y (inB_true_iff_mem h')

theorem inB_of_mem : ∀ {x : Nat} {l : List Nat}, x ∈ l → inB x l = true
  | _, _, List.Mem.head l => inB_cons_self _ l
  | _, _, List.Mem.tail _ h => inB_cons_of (inB_of_mem h)

/-- `x` differs from every entry of the list. -/
def allNe (x : Nat) : List Nat → Prop
  | [] => True
  | y :: l => x ≠ y ∧ allNe x l

theorem allNe_sound {x : Nat} : ∀ {l : List Nat}, allNe x l → ∀ y, inB y l = true → y ≠ x
  | [], _, _, h => Bool.noConfusion h
  | z :: l, h, y, hy => by
    cases inB_cons_cases hy with
    | inl e => rw [e]; exact fun e' => h.1 e'.symm
    | inr hy' => exact allNe_sound h.2 y hy'

/-- The seven points are different. -/
theorem span3_dist {a b c : Nat} (ha : a < 128) (hb : b < 128) (hc : c < 128) (h : Indep a b c) :
    Dist (span3 a b c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hl : allLt [a, b, c] := ⟨ha, hb, hc, trivial⟩
  -- turn each equality into a contradiction
  have ne : ∀ {x y : Nat}, x < 128 → y < 128 → (vx x y ≠ 0) → x ≠ y := fun hx hy h e => by
    rw [e, vx_self] at h; exact h rfl
  have Lab : vx a b < 128 := vx_lt128 _ _
  have Lac : vx a c < 128 := vx_lt128 _ _
  have Lbc : vx b c < 128 := vx_lt128 _ _
  have Labc : vx (vx a b) c < 128 := vx_lt128 _ _
  -- the sum of each pair is a nonzero combination of the generators
  have nab : vx a b ≠ 0 := vx_ne_zero ha hb h3
  have nac : vx a c ≠ 0 := vx_ne_zero ha hc (fun e => h5 e.symm)
  have nbc : vx b c ≠ 0 := vx_ne_zero hb hc (fun e => h6 e.symm)
  have nabc : vx (vx a b) c ≠ 0 := vx_ne_zero Lab hc (fun e => h7 e.symm)
  have d1 : a ≠ vx a b := ne ha Lab (by
    have e : vx a (vx a b) = b := by xnorm [a, b] using ⟨ha, hb, trivial⟩
    rw [e]; exact h2)
  have d2 : b ≠ vx a b := ne hb Lab (by
    have e : vx b (vx a b) = a := by xnorm [a, b] using ⟨ha, hb, trivial⟩
    rw [e]; exact h1)
  have d3 : a ≠ vx a c := ne ha Lac (by
    have e : vx a (vx a c) = c := by xnorm [a, c] using ⟨ha, hc, trivial⟩
    rw [e]; exact h4)
  have d4 : b ≠ vx a c := ne hb Lac (by
    have e : vx b (vx a c) = vx c (vx a b) := by xnorm [a, b, c] using hl
    rw [e]; exact vx_ne_zero hc Lab h7)
  have d5 : vx a b ≠ vx a c := ne Lab Lac (by
    have e : vx (vx a b) (vx a c) = vx b c := by xnorm [a, b, c] using hl
    rw [e]; exact nbc)
  have d6 : c ≠ vx a c := ne hc Lac (by
    have e : vx c (vx a c) = a := by xnorm [a, c] using ⟨ha, hc, trivial⟩
    rw [e]; exact h1)
  have d7 : a ≠ vx b c := ne ha Lbc (by
    have e : vx a (vx b c) = vx c (vx a b) := by xnorm [a, b, c] using hl
    rw [e]; exact vx_ne_zero hc Lab h7)
  have d8 : b ≠ vx b c := ne hb Lbc (by
    have e : vx b (vx b c) = c := by xnorm [b, c] using ⟨hb, hc, trivial⟩
    rw [e]; exact h4)
  have d9 : vx a b ≠ vx b c := ne Lab Lbc (by
    have e : vx (vx a b) (vx b c) = vx a c := by xnorm [a, b, c] using hl
    rw [e]; exact nac)
  have d10 : c ≠ vx b c := ne hc Lbc (by
    have e : vx c (vx b c) = b := by xnorm [b, c] using ⟨hb, hc, trivial⟩
    rw [e]; exact h2)
  have d11 : vx a c ≠ vx b c := ne Lac Lbc (by
    have e : vx (vx a c) (vx b c) = vx a b := by xnorm [a, b, c] using hl
    rw [e]; exact nab)
  have d12 : a ≠ vx (vx a b) c := ne ha Labc (by
    have e : vx a (vx (vx a b) c) = vx b c := by xnorm [a, b, c] using hl
    rw [e]; exact nbc)
  have d13 : b ≠ vx (vx a b) c := ne hb Labc (by
    have e : vx b (vx (vx a b) c) = vx a c := by xnorm [a, b, c] using hl
    rw [e]; exact nac)
  have d14 : vx a b ≠ vx (vx a b) c := ne Lab Labc (by
    have e : vx (vx a b) (vx (vx a b) c) = c := by xnorm [a, b, c] using hl
    rw [e]; exact h4)
  have d15 : c ≠ vx (vx a b) c := ne hc Labc (by
    have e : vx c (vx (vx a b) c) = vx a b := by xnorm [a, b, c] using hl
    rw [e]; exact nab)
  have d16 : vx a c ≠ vx (vx a b) c := ne Lac Labc (by
    have e : vx (vx a c) (vx (vx a b) c) = b := by xnorm [a, b, c] using hl
    rw [e]; exact h2)
  have d17 : vx b c ≠ vx (vx a b) c := ne Lbc Labc (by
    have e : vx (vx b c) (vx (vx a b) c) = a := by xnorm [a, b, c] using hl
    rw [e]; exact h1)
  have d18 : a ≠ c := fun e => h5 e.symm
  have d19 : b ≠ c := fun e => h6 e.symm
  have d20 : vx a b ≠ c := fun e => h7 e.symm
  exact ⟨inB_false_of (allNe_sound ⟨h3, d1, d18, d3, d7, d12, trivial⟩),
    inB_false_of (allNe_sound ⟨d2, d19, d4, d8, d13, trivial⟩),
    inB_false_of (allNe_sound ⟨d20, d5, d9, d14, trivial⟩),
    inB_false_of (allNe_sound ⟨d6, d10, d15, trivial⟩),
    inB_false_of (allNe_sound ⟨d11, d16, trivial⟩),
    inB_false_of (allNe_sound ⟨d17, trivial⟩), rfl, trivial⟩

theorem cnt_pos_of {p : Nat → Bool} : ∀ {n x : Nat}, x < n → p x = true → 0 < cnt p n
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, x, h, hp => by
    show 0 < cnt p n + bv (p n)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [← e, hp]; exact Nat.succ_pos _
    | inr l => exact Nat.lt_of_lt_of_le (cnt_pos_of l hp) (Nat.le_add_right _ _)

theorem cntL_eq_of_same {N : Nat} {B S : List Nat} (hdB : Dist B) (hdS : Dist S)
    (hrB : ∀ x, inB x B = true → x < N) (hrS : ∀ x, inB x S = true → x < N)
    (hmem : ∀ x, inB x B = inB x S) (q : Nat → Bool) : cntL q B = cntL q S := by
  rw [← cnt_dist q hdB hrB, ← cnt_dist q hdS hrS]
  exact cnt_congr (fun x _ => by rw [hmem x])

theorem cntL_full_inv {α : Type} {p : α → Bool} : ∀ {l : List α}, cntL p l = l.length → ∀ a, a ∈ l → p a = true
  | [], _, _, h => nomatch h
  | a :: l, h, b, hb => by
    have h1 : bv (p a) + cntL p l = l.length + 1 := h
    have h2 := cntL_le p l
    have h3 := bv_le (p a)
    have h4 : cntL p l = l.length := by
      cases Nat.lt_or_ge (cntL p l) l.length with
      | inl l' => have hf : False := by lin [bv (p a), cntL p l, l.length] using h1.symm, l', h3
                  exact hf.elim
      | inr g => exact Nat.le_antisymm h2 g
    cases hb with
    | head => cases e : p a with
      | true => rfl
      | false =>
        rw [e, h4] at h1
        have h5 : l.length = l.length + 1 := (Nat.zero_add _).symm.trans h1
        exact absurd h5.symm (Nat.succ_ne_self _)
    | tail _ hb' => exact cntL_full_inv h4 b hb'

theorem len7 {l : List Nat} (h : l.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, l = [b0, b1, b2, b3, b4, b5, b6] := by
  cases l with
  | nil => exact absurd h (by decide : ¬ (0 = 7))
  | cons b0 l => cases l with
  | nil => exact absurd h (by decide : ¬ (1 = 7))
  | cons b1 l => cases l with
  | nil => exact absurd h (by decide : ¬ (2 = 7))
  | cons b2 l => cases l with
  | nil => exact absurd h (by decide : ¬ (3 = 7))
  | cons b3 l => cases l with
  | nil => exact absurd h (by decide : ¬ (4 = 7))
  | cons b4 l => cases l with
  | nil => exact absurd h (by decide : ¬ (5 = 7))
  | cons b5 l => cases l with
  | nil => exact absurd h (by decide : ¬ (6 = 7))
  | cons b6 l => cases l with
  | nil => exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩
  | cons b7 l =>
    have h' : l.length + 8 = 7 := h
    exact absurd h' (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 7 < 8) (Nat.le_add_left 8 l.length)))

/-- Three independent elements of a plane generate it. -/
theorem plane_gen {N : Nat} (hN : N ≤ 128) {B : List Nat} (hB : IsPlane N B) (a b c : Nat)
    (ha : inB a B = true) (hb : inB b B = true) (hc' : inB c B = true) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hcab : c ≠ vx a b) :
    a < N ∧ b < N ∧ c < N ∧ Indep a b c ∧ (∀ x, inB x B = inB x (span3 a b c)) := by
  obtain ⟨hlen, hd, hr, hc⟩ := hB
  have ra := hr a ha
  have rb := hr b hb
  have rc := hr c hc'
  have a0 : a ≠ 0 := fun e => by rw [e] at ra; exact Nat.lt_irrefl 0 ra.1
  have b0 : b ≠ 0 := fun e => by rw [e] at rb; exact Nat.lt_irrefl 0 rb.1
  have c0 : c ≠ 0 := fun e => by rw [e] at rc; exact Nat.lt_irrefl 0 rc.1
  have hI : Indep a b c := ⟨a0, b0, hab, c0, hca, hcb, hcab⟩
  have ha8 : a < 128 := Nat.lt_of_lt_of_le ra.2 hN
  have hb8 : b < 128 := Nat.lt_of_lt_of_le rb.2 hN
  have hc8 : c < 128 := Nat.lt_of_lt_of_le rc.2 hN
  have mab : inB (vx a b) B = true := hc a b ha hb hab
  have sub : ∀ x, inB x (span3 a b c) = true → inB x B = true := by
    intro x hx
    have l7 : x = vx (vx a b) c → inB x B = true := fun e => by
      rw [e]; exact hc _ c mab hc' (fun e' => hcab e'.symm)
    cases inB_cons_cases hx with
    | inl e => rw [e]; exact ha
    | inr hx => cases inB_cons_cases hx with
    | inl e => rw [e]; exact hb
    | inr hx => cases inB_cons_cases hx with
    | inl e => rw [e]; exact mab
    | inr hx => cases inB_cons_cases hx with
    | inl e => rw [e]; exact hc'
    | inr hx => cases inB_cons_cases hx with
    | inl e => rw [e]; exact hc a c ha hc' (fun e' => hca e'.symm)
    | inr hx => cases inB_cons_cases hx with
    | inl e => rw [e]; exact hc b c hb hc' (fun e' => hcb e'.symm)
    | inr hx => cases inB_cons_cases hx with
    | inl e => exact l7 e
    | inr hx => exact Bool.noConfusion hx
  have hdS := span3_dist ha8 hb8 hc8 hI
  have hrS : ∀ x, inB x (span3 a b c) = true → x < N := fun x hx => (hr x (sub x hx)).2
  have hrB : ∀ x, inB x B = true → x < N := fun x hx => (hr x hx).2
  have cB := cnt_dist (fun _ => true) hd hrB
  have cS := cnt_dist (fun _ => true) hdS hrS
  rw [cntL_full (fun _ _ => rfl), hlen] at cB
  rw [cntL_full (fun _ _ => rfl)] at cS
  have sp := cnt_split (fun x => inB x B && true) (fun x => inB x (span3 a b c)) N
  have mo : cnt (fun x => inB x (span3 a b c) && true) N ≤
      cnt (fun x => (inB x B && true) && inB x (span3 a b c)) N := cnt_mono (fun x _ hx => by
    have hx' := (and_true_split hx).1
    rw [sub x hx', hx']; rfl)
  have z : cnt (fun x => (inB x B && true) && !inB x (span3 a b c)) N = 0 := by
    have cS7 : cnt (fun x => inB x (span3 a b c) && true) N = 7 := cS
    rw [cB] at sp
    rw [cS7] at mo
    cases Nat.eq_zero_or_pos (cnt (fun x => (inB x B && true) && !inB x (span3 a b c)) N) with
    | inl e => exact e
    | inr pos =>
      have hf : False := by
        lin [cnt (fun x => (inB x B && true) && inB x (span3 a b c)) N,
          cnt (fun x => (inB x B && true) && !inB x (span3 a b c)) N] using sp.symm, mo, pos
      exact hf.elim
  refine ⟨ra.2, rb.2, rc.2, hI, fun x => ?_⟩
  cases eS : inB x (span3 a b c) with
  | true => exact sub x eS
  | false =>
    cases eB : inB x B with
    | false => rfl
    | true =>
      have hx := (hr x eB).2
      have pos := cnt_pos_of (p := fun x => (inB x B && true) && !inB x (span3 a b c)) hx
        (by rw [eB, eS]; rfl)
      rw [z] at pos; exact absurd pos (Nat.lt_irrefl 0)

/-- Structure theorem: a plane consists of the seven points spanned by three generators. -/
theorem plane_span {N : Nat} (hN : N ≤ 128) {B : List Nat} (hB : IsPlane N B) :
    ∃ a b c, a < N ∧ b < N ∧ c < N ∧ Indep a b c ∧ (∀ x, inB x B = inB x (span3 a b c)) := by
  have key : ∀ a b c, inB a B = true → inB b B = true → inB c B = true → a ≠ b →
      c ≠ a → c ≠ b → c ≠ vx a b →
      ∃ a b c, a < N ∧ b < N ∧ c < N ∧ Indep a b c ∧ (∀ x, inB x B = inB x (span3 a b c)) :=
    fun a b c ha hb hc' hab hca hcb hcab => ⟨a, b, c, plane_gen hN hB a b c ha hb hc' hab hca hcb hcab⟩
  obtain ⟨hlen, hd, hr, hc⟩ := hB
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, eB⟩ := len7 hlen
  subst eB
  have m0 : inB b0 [b0, b1, b2, b3, b4, b5, b6] = true := inB_cons_self _ _
  have m1 : inB b1 [b0, b1, b2, b3, b4, b5, b6] = true := inB_cons_of (inB_cons_self _ _)
  have m2' : inB b2 [b0, b1, b2, b3, b4, b5, b6] = true := inB_cons_of (inB_cons_of (inB_cons_self _ _))
  have m3 : inB b3 [b0, b1, b2, b3, b4, b5, b6] = true :=
    inB_cons_of (inB_cons_of (inB_cons_of (inB_cons_self _ _)))
  have d0 := hd.1
  have d1 := hd.2.1
  have d2 := hd.2.2.1
  have n01 := (not_inB_cons d0).1
  have n02 := (not_inB_cons (not_inB_cons d0).2).1
  have n03 := (not_inB_cons (not_inB_cons (not_inB_cons d0).2).2).1
  have n12 := (not_inB_cons d1).1
  have n13 := (not_inB_cons (not_inB_cons d1).2).1
  have n23 := (not_inB_cons d2).1
  cases e : Nat.beq b2 (vx b0 b1) with
  | false =>
    exact key b0 b1 b2 m0 m1 m2' n01 (fun h => n02 h.symm) (fun h => n12 h.symm)
      (Nat.ne_of_beq_eq_false e)
  | true =>
    have e' := Nat.eq_of_beq_eq_true e
    exact key b0 b1 b3 m0 m1 m3 n01 (fun h => n03 h.symm) (fun h => n13 h.symm)
      (fun h => n23 (e'.trans h.symm))

/-- The 0/1 table for the kernel count of seven points. -/
def T7 (u v w : Nat) : Nat :=
  bv (Nat.beq u 0) + (bv (Nat.beq v 0) + (bv (Nat.beq ((u + v) % 2) 0) +
    (bv (Nat.beq w 0) + (bv (Nat.beq ((u + w) % 2) 0) + (bv (Nat.beq ((v + w) % 2) 0) +
    (bv (Nat.beq (((u + v) % 2 + w) % 2) 0) + 0))))))

theorem T7_cases {u v w : Nat} (hu : u < 2) (hv : v < 2) (hw : w < 2) :
    (u = 0 ∧ v = 0 ∧ w = 0 ∧ T7 u v w = 7) ∨ ((u = 1 ∨ v = 1 ∨ w = 1) ∧ T7 u v w = 3) := by
  rcases lt2 hu with h1 | h1 <;> rcases lt2 hv with h2 | h2 <;> rcases lt2 hw with h3 | h3 <;>
    subst h1 <;> subst h2 <;> subst h3
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inr ⟨Or.inl rfl, rfl⟩
  · exact Or.inr ⟨Or.inl rfl, rfl⟩
  · exact Or.inr ⟨Or.inl rfl, rfl⟩
  · exact Or.inr ⟨Or.inl rfl, rfl⟩

/-- The kernel count of the seven points of three generators. -/
theorem span3_ker (f a b c : Nat) :
    (dt f a = 0 ∧ dt f b = 0 ∧ dt f c = 0 ∧ cntL (fun x => Nat.beq (dt f x) 0) (span3 a b c) = 7) ∨
    ((dt f a = 1 ∨ dt f b = 1 ∨ dt f c = 1) ∧ cntL (fun x => Nat.beq (dt f x) 0) (span3 a b c) = 3) := by
  have e4 : dt f (vx (vx a b) c) = ((dt f a + dt f b) % 2 + dt f c) % 2 := by rw [dt_vx, dt_vx]
  have hT : cntL (fun x => Nat.beq (dt f x) 0) (span3 a b c) = T7 (dt f a) (dt f b) (dt f c) := by
    show bv (Nat.beq (dt f a) 0) + (bv (Nat.beq (dt f b) 0) + (bv (Nat.beq (dt f (vx a b)) 0) +
      (bv (Nat.beq (dt f c) 0) + (bv (Nat.beq (dt f (vx a c)) 0) + (bv (Nat.beq (dt f (vx b c)) 0) +
      (bv (Nat.beq (dt f (vx (vx a b) c)) 0) + 0)))))) = _
    rw [e4, dt_vx f a b, dt_vx f a c, dt_vx f b c]; rfl
  rw [hT]
  exact T7_cases (dt_lt2 f a) (dt_lt2 f b) (dt_lt2 f c)

/-- A plane and a hyperplane `ker f`: all seven points or exactly three lie in the kernel. -/
theorem plane_ker {N : Nat} (hN : N ≤ 128) {B : List Nat} (hB : IsPlane N B) (f : Nat) :
    ((∀ x, inB x B = true → dt f x = 0) ∧ cntL (fun x => Nat.beq (dt f x) 0) B = 7) ∨
    ((∃ x, inB x B = true ∧ dt f x = 1) ∧ cntL (fun x => Nat.beq (dt f x) 0) B = 3) := by
  obtain ⟨a, b, c, ha, hb, hc, hI, hm⟩ := plane_span hN hB
  have hd := hB.2.1
  have hrB : ∀ x, inB x B = true → x < N := fun x hx => (hB.2.2.1 x hx).2
  have hrS : ∀ x, inB x (span3 a b c) = true → x < N := fun x hx => by
    rw [← hm x] at hx; exact hrB x hx
  have ha8 : a < 128 := Nat.lt_of_lt_of_le ha hN
  have hb8 : b < 128 := Nat.lt_of_lt_of_le hb hN
  have hc8 : c < 128 := Nat.lt_of_lt_of_le hc hN
  have eq := cntL_eq_of_same hd (span3_dist ha8 hb8 hc8 hI) hrB hrS hm (fun x => Nat.beq (dt f x) 0)
  have ma : inB a B = true := by rw [hm]; exact inB_cons_self _ _
  have mb : inB b B = true := by rw [hm]; exact inB_cons_of (inB_cons_self _ _)
  have mc : inB c B = true := by
    rw [hm]; exact inB_cons_of (inB_cons_of (inB_cons_of (inB_cons_self _ _)))
  rcases span3_ker f a b c with ⟨_, _, _, h7⟩ | ⟨h1, h3⟩
  · refine Or.inl ⟨fun x hx => ?_, eq.trans h7⟩
    have hl : cntL (fun x => Nat.beq (dt f x) 0) B = B.length := by rw [eq, h7, hB.1]
    have := cntL_full_inv hl x (inB_true_iff_mem hx)
    exact Nat.eq_of_beq_eq_true this
  · refine Or.inr ⟨?_, eq.trans h3⟩
    rcases h1 with h | h | h
    · exact ⟨a, ma, h⟩
    · exact ⟨b, mb, h⟩
    · exact ⟨c, mc, h⟩

end FanoSections
