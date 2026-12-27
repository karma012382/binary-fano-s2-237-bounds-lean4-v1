/-
  The transfer from sections to a design: at most 15 α-points under `SB1` and `SB2`.
  * `SB1` and `SB2` (see `Hypotheses.lean`) are propositions about abstract sections.  They enter the
    theorems below as explicit hypotheses; this library does not contain proofs of them.
  * Counting: choose a hyperplane `h*` with the largest number `m` of α-points.  For every other `g` the three
    hyperplanes `h*`, `g`, `h*⊕g` give `n + 2·|A ∩ ker h* ∩ ker g| ≤ 3m`.
  * For `m ≤ 9` a pencil of functionals and the pigeonhole principle give `n ≤ 15`; for `m ≥ 10` the
    hypotheses `SB1` and `SB2` are used.
-/
import FanoSections.Design.Restriction
import FanoSections.Design.Hypotheses

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-- The functional `f` kills the point `P`. -/
def zf (f P : Nat) : Bool := Nat.beq (dt f P) 0

theorem zf_of {k x : Nat} (h : dt k x = 0) : zf k x = true := by
  show Nat.beq (dt k x) 0 = true
  rw [h] <;> rfl

/-! ## 1. Counting tools -/

theorem zo_split (k : Nat) : ∀ l : List Nat,
    cntL (zf k) l + cntL (fun u => Nat.beq (dt k u) 1) l = l.length
  | [] => rfl
  | u :: l => by
    have ih := zo_split k l
    have e : bv (zf k u) + bv (Nat.beq (dt k u) 1) = 1 := by
      show bv (Nat.beq (dt k u) 0) + bv (Nat.beq (dt k u) 1) = 1
      rcases dt_cases k u with d | d <;> rw [d] <;> rfl
    show (bv (zf k u) + cntL (zf k) l) + (bv (Nat.beq (dt k u) 1) + cntL (fun u => Nat.beq (dt k u) 1) l) =
      l.length + 1
    exact Nat.le_antisymm
      (by lin [bv (zf k u), bv (Nat.beq (dt k u) 1), cntL (zf k) l,
        cntL (fun u => Nat.beq (dt k u) 1) l, l.length] using ih, e)
      (by lin [bv (zf k u), bv (Nat.beq (dt k u) 1), cntL (zf k) l,
        cntL (fun u => Nat.beq (dt k u) 1) l, l.length] using ih.symm, e.symm)

/-- The kernels of `h`, `g`, `h⊕g` together count everything once and the common kernel twice more. -/
theorem three_count (h g : Nat) : ∀ l : List Nat,
    cntL (zf h) l + cntL (zf g) l + cntL (zf (vx h g)) l =
      l.length + 2 * cntL (fun P => zf h P && zf g P) l
  | [] => rfl
  | P :: l => by
    have ih := three_count h g l
    have e : bv (zf h P) + bv (zf g P) + bv (zf (vx h g) P) = 1 + 2 * bv (zf h P && zf g P) := by
      show bv (Nat.beq (dt h P) 0) + bv (Nat.beq (dt g P) 0) + bv (Nat.beq (dt (vx h g) P) 0) =
        1 + 2 * bv (Nat.beq (dt h P) 0 && Nat.beq (dt g P) 0)
      rw [vx_dt]
      rcases dt_cases h P with e1 | e1 <;> rcases dt_cases g P with e2 | e2 <;> rw [e1, e2] <;> rfl
    show (bv (zf h P) + cntL (zf h) l) + (bv (zf g P) + cntL (zf g) l) +
        (bv (zf (vx h g) P) + cntL (zf (vx h g)) l) =
      (l.length + 1) + 2 * (bv (zf h P && zf g P) + cntL (fun P => zf h P && zf g P) l)
    exact Nat.le_antisymm
      (by lin [bv (zf h P), bv (zf g P), bv (zf (vx h g) P), bv (zf h P && zf g P), cntL (zf h) l,
        cntL (zf g) l, cntL (zf (vx h g)) l, cntL (fun P => zf h P && zf g P) l, l.length] using ih, e)
      (by lin [bv (zf h P), bv (zf g P), bv (zf (vx h g) P), bv (zf h P && zf g P), cntL (zf h) l,
        cntL (zf g) l, cntL (zf (vx h g)) l, cntL (fun P => zf h P && zf g P) l, l.length]
        using ih.symm, e.symm)

/-- A position where a function on a finite range is largest. -/
theorem argmax (F : Nat → Nat) : ∀ n, ∃ a, a ≤ n ∧ ∀ b, b ≤ n → F b ≤ F a
  | 0 => ⟨0, Nat.le_refl 0, fun b hb => by rw [Nat.eq_zero_of_le_zero hb]; exact Nat.le_refl _⟩
  | n+1 => by
    obtain ⟨a, ha, hm⟩ := argmax F n
    cases Nat.lt_or_ge (F a) (F (n+1)) with
    | inl lt => exact ⟨n+1, Nat.le_refl _, fun b hb => by
        cases Nat.eq_or_lt_of_le hb with
        | inl e => rw [e]; exact Nat.le_refl _
        | inr l => exact Nat.le_trans (hm b (Nat.le_of_lt_succ l)) (Nat.le_of_lt lt)⟩
    | inr ge => exact ⟨a, Nat.le_trans ha (Nat.le_succ n), fun b hb => by
        cases Nat.eq_or_lt_of_le hb with
        | inl e => rw [e]; exact ge
        | inr l => exact hm b (Nat.le_of_lt_succ l)⟩

/-- If the first `r` entries satisfy `p`, the count is at least `min(r, length)`. -/
theorem cnt_prefix {p : Nat → Bool} : ∀ (L : List Nat) (r s : Nat),
    (∀ i, i < r → i < L.length → p (nth L i) = true) → s ≤ r → s ≤ L.length → s ≤ cntL p L
  | [], _, _, _, _, hs => hs
  | _ :: _, _, 0, _, _, _ => Nat.zero_le _
  | _ :: _, 0, s+1, _, hsr, _ => absurd hsr (Nat.not_succ_le_zero s)
  | a :: L, r+1, s+1, h, hsr, hsl => by
    have h0 : p a = true := h 0 (Nat.succ_pos r) (Nat.succ_pos L.length)
    have ih := cnt_prefix L r s (fun i hi hl => h (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hl))
      (Nat.le_of_succ_le_succ hsr) (Nat.le_of_succ_le_succ hsl)
    show s + 1 ≤ bv (p a) + cntL p L
    rw [h0]
    show s + 1 ≤ 1 + cntL p L
    lin [s, cntL p L] using ih

theorem below4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, i < 4 → P i := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i => cases i with
    | zero => exact h1
    | succ i => cases i with
      | zero => exact h2
      | succ i => cases i with
        | zero => exact h3
        | succ i => exact (by lin [i] using hi : False).elim

theorem below5 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, i < 5 → P i := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i => exact below4 (P := fun j => P (j+1)) h1 h2 h3 h4 i (Nat.lt_of_succ_lt_succ hi)

/-- A nonzero functional killing the first five entries (or all of them). -/
theorem kill_first5 (S : List Nat) : ∃ k, 1 ≤ k ∧ k < 64 ∧
    ∀ s, s ≤ 5 → s ≤ S.length → s ≤ cntL (zf k) S := by
  obtain ⟨k, k1, k2, z0, z1, z2, z3, z4⟩ := kill5 (nth S 0) (nth S 1) (nth S 2) (nth S 3) (nth S 4)
  exact ⟨k, k1, k2, fun s hs hl => cnt_prefix S 5 s (fun i hi _ =>
    below5 (P := fun i => zf k (nth S i) = true) (zf_of z0) (zf_of z1) (zf_of z2) (zf_of z3) (zf_of z4)
      i hi) hs hl⟩

/-- Pencil: among at least 9 points some nonzero functional kills at least 6. -/
theorem pencil6 {S : List Nat} (h9 : 9 ≤ S.length) : ∃ k, 1 ≤ k ∧ k < 64 ∧ 6 ≤ cntL (zf k) S := by
  obtain ⟨k1, a1, b1, z0, z1, z2, z3, _⟩ := kill5 (nth S 0) (nth S 1) (nth S 2) (nth S 3) (nth S 3)
  obtain ⟨w, _, dw⟩ := nz_wit a1 b1
  obtain ⟨k2, a2, b2, y0, y1, y2, y3, yw⟩ := kill5 (nth S 0) (nth S 1) (nth S 2) (nth S 3) w
  have ne : k1 ≠ k2 := fun e => by rw [e, yw] at dw; exact absurd dw (by decide)
  have l1 : k1 < 128 := Nat.lt_trans b1 (by decide)
  have l2 : k2 < 128 := Nat.lt_trans b2 (by decide)
  have k3a : 1 ≤ vx k1 k2 := Nat.pos_of_ne_zero (vx_ne_zero l1 l2 ne)
  have k3b : vx k1 k2 < 64 := vx_lt64 b1 b2
  have tc := three_count k1 k2 S
  have both : ∀ {x : Nat}, dt k1 x = 0 → dt k2 x = 0 → (zf k1 x && zf k2 x) = true :=
    fun {x} e1 e2 => by rw [zf_of e1, zf_of e2] <;> rfl
  have c4 : 4 ≤ cntL (fun P => zf k1 P && zf k2 P) S := cnt_prefix S 4 4 (fun i hi _ =>
    below4 (P := fun i => (zf k1 (nth S i) && zf k2 (nth S i)) = true) (both z0 y0) (both z1 y1)
      (both z2 y2) (both z3 y3) i hi) (Nat.le_refl 4) (Nat.le_trans (by decide) h9)
  cases Nat.lt_or_ge (cntL (zf k1) S) 6 with
  | inr g => exact ⟨k1, a1, b1, g⟩
  | inl c1 => cases Nat.lt_or_ge (cntL (zf k2) S) 6 with
    | inr g => exact ⟨k2, a2, b2, g⟩
    | inl c2 => cases Nat.lt_or_ge (cntL (zf (vx k1 k2)) S) 6 with
      | inr g => exact ⟨vx k1 k2, k3a, k3b, g⟩
      | inl c3 =>
        have hf : False := by
          lin [cntL (zf k1) S, cntL (zf k2) S, cntL (zf (vx k1 k2)) S,
            cntL (fun P => zf k1 P && zf k2 P) S, S.length] using tc.symm, c4, c4, h9, c1, c2, c3
        exact hf.elim

/-! ## 2. The counting argument in the section -/

/-- Let `S` be a list of distinct focal points of a section with
    `n + 2·#{entries of S killed by k} ≤ 3|S|` for every nonzero `k`.  Under `SB1` and `SB2`, `n ≤ 15`. -/
theorem final_bound (H1 : SB1) (H2 : SB2) {K : List (List Nat)} (hK : IsSection K) {S : List Nat}
    (hSd : Dist S) (hSf : ∀ u, inB u S = true → IsFocus K u) {n : Nat}
    (JB : ∀ k, 1 ≤ k → k < 64 → n + 2 * cntL (zf k) S ≤ 3 * S.length) : n ≤ 15 := by
  have Hf := H1 K hK S hSd hSf
  obtain ⟨k, k1, k2, hk⟩ := kill_first5 S
  have jb := JB k k1 k2
  cases Nat.lt_or_ge S.length 5 with
  | inl m5 =>
    have c := hk S.length (Nat.le_of_lt m5) (Nat.le_refl _)
    lin [n, cntL (zf k) S, S.length] using jb, c, c, m5
  | inr m5 => cases Nat.lt_or_ge S.length 9 with
    | inl m9 =>
      have c := hk 5 (Nat.le_refl 5) m5
      lin [n, cntL (zf k) S, S.length] using jb, c, c, m9, m9, m9
    | inr m9 => cases Nat.lt_or_ge S.length 10 with
      | inl m10 =>
        obtain ⟨k', k1', k2', c⟩ := pencil6 m9
        have jb' := JB k' k1' k2'
        lin [n, cntL (zf k') S, S.length] using jb', c, c, m10, m10, m10
      | inr m10 =>
        cases e : anyN (fun k => !Nat.beq k 0 && allL (fun u => Nat.beq (dt k u) 0) S) 64 with
        | true =>
          obtain ⟨k', hk', ek⟩ := anyN_sound e
          have a := and_true_split ek
          have k1' : 1 ≤ k' := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (by
            cases e3 : Nat.beq k' 0 with
            | false => rfl
            | true => have := a.1; rw [e3] at this; exact absurd this (by decide)))
          have full : cntL (zf k') S = S.length := cntL_full (fun u hu => allL_sound a.2 u hu)
          have jb' := JB k' k1' hk'
          lin [n, cntL (zf k') S, S.length] using jb', full.symm, full.symm, Hf
        | false =>
          have sp : SpansL S := fun k k1 k2 => by
            have f1 := anyN_false e k k2
            rw [ne0_of_pos k1] at f1
            obtain ⟨u, hu, eu⟩ := allL_false f1
            refine ⟨u, inB_of_mem hu, ?_⟩
            rcases dt_cases k u with d | d
            · rw [d] at eu; exact absurd eu (by decide)
            · exact d
          obtain ⟨m11, k', k1', k2', o2⟩ := H2 K hK S hSd hSf sp m10
          have zo := zo_split k' S
          have jb' := JB k' k1' k2'
          lin [n, cntL (zf k') S, cntL (fun u => Nat.beq (dt k' u) 1) S, S.length]
            using jb', zo.symm, zo.symm, o2, o2, m11

/-! ## 3. α-points of a design -/

/-- The α-points of the hyperplane `h` in section coordinates. -/
theorem image_list {D : List (List Nat)} (hD : IsDesign D) {A : List Nat} (hA : Dist A)
    (hα : ∀ P, inB P A = true → IsAlpha D P) {hs : Nat} (hs1 : 1 ≤ hs) (hs2 : hs < 128) :
    ∃ S : List Nat, Dist S ∧ S.length = cntL (zf hs) A ∧
      (∀ u, inB u S = true → IsFocus (restrict D hs) u) ∧
      (∀ k, cntL (zf k) S = cntL (fun P => zf hs P && zf (liftF hs k) P) A) := by
  refine ⟨(filtL (zf hs) A).map (Dh hs), dist_map (dist_filtL _ hA) (fun x y hx hy e => ?_),
    (length_map' _ _).trans (filtL_length _ _), fun u hu => ?_, fun k => ?_⟩
  · have ax := inB_filtL hx
    have ay := inB_filtL hy
    exact Dh_inj hs1 hs2 (hα x ax.1).2.1 (hα y ay.1).2.1 (Nat.eq_of_beq_eq_true ax.2)
      (Nat.eq_of_beq_eq_true ay.2) e
  · obtain ⟨x, hx, e⟩ := inB_map hu
    have ax := inB_filtL hx
    rw [← e]
    exact alpha_focus hD (hα x ax.1) hs1 hs2 (Nat.eq_of_beq_eq_true ax.2)
  · exact (cntL_map (zf k) (Dh hs) _).trans ((cntL_filtL (zf hs) (fun a => zf k (Dh hs a)) A).trans
      (cntL_congr A (fun P _ => by
        show (zf hs P && Nat.beq (dt k (Dh hs P)) 0) = (zf hs P && Nat.beq (dt (liftF hs k) P) 0)
        rw [liftF_dt])))

/-- Three hyperplanes: `n + 2·|A ∩ ker h* ∩ ker g| ≤ 3m`. -/
theorem jbound {A : List Nat} {hs : Nat} (hs2 : hs < 128)
    (hm : ∀ f, 1 ≤ f → f < 128 → cntL (zf f) A ≤ cntL (zf hs) A) {g : Nat} (g1 : 1 ≤ g) (g2 : g < 128)
    (gne : g ≠ hs) : A.length + 2 * cntL (fun P => zf hs P && zf g P) A ≤ 3 * cntL (zf hs) A := by
  have tc := three_count hs g A
  have m2 := hm g g1 g2
  have m3 := hm (vx hs g) (Nat.pos_of_ne_zero (vx_ne_zero hs2 g2 (fun e => gne e.symm))) (vx_lt128 hs g)
  lin [A.length, cntL (fun P => zf hs P && zf g P) A, cntL (zf hs) A, cntL (zf g) A, cntL (zf (vx hs g)) A]
    using tc.symm, m2, m3

/-- **Conditional on `SB1` and `SB2`.** A binary q-Fano plane has at most 15 different α-points. -/
theorem alpha_le_15 (H1 : SB1) (H2 : SB2) {D : List (List Nat)} (hD : IsDesign D) {A : List Nat}
    (hA : Dist A) (hα : ∀ P, inB P A = true → IsAlpha D P) : A.length ≤ 15 := by
  obtain ⟨a, ha, hmax⟩ := argmax (fun b => cntL (zf (b + 1)) A) 126
  have hm : ∀ f, 1 ≤ f → f < 128 → cntL (zf f) A ≤ cntL (zf (a + 1)) A := fun f f1 f2 => by
    cases f with
    | zero => exact absurd f1 (Nat.lt_irrefl 0)
    | succ f => exact hmax f (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ f2))
  obtain ⟨hs, hs1, hs2, hm'⟩ : ∃ hs, 1 ≤ hs ∧ hs < 128 ∧
      ∀ f, 1 ≤ f → f < 128 → cntL (zf f) A ≤ cntL (zf hs) A :=
    ⟨a + 1, Nat.succ_pos a, Nat.succ_lt_succ (Nat.lt_succ_of_le ha), hm⟩
  obtain ⟨S, hSd, hSl, hSf, hSk⟩ := image_list hD hA hα hs1 hs2
  refine final_bound H1 H2 (restrict_sec hD hs1 hs2) hSd hSf (fun k k1 k2 => ?_)
  obtain ⟨g1, g2, gne, _⟩ := lift_props hs1 hs2 k1 k2
  rw [hSk k, hSl]
  exact jbound hs2 hm' g1 g2 gne

end FanoSections
