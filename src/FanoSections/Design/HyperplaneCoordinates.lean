/-
  Coordinates on a hyperplane `ker h ⊂ F₂⁷` (`h = 1..127`).
  * Let `j` be the lowest bit of `h`.  `Eh h : F₂⁶ → ker h` inserts bit `j` so that `h` vanishes, and
    `Dh h : F₂⁷ → F₂⁶` removes bit `j`.  Both are linear maps `evm` given by lists of columns.
  * Checked by the kernel: `Dh ∘ Eh = id`, `Eh ∘ Dh = id` on `ker h`, `h (Eh u) = 0`.
  * Pullback of functionals: `dt (pullF g cs) u = dt g (evm cs u)`.
-/
import FanoSections.Sections.CheckerTools

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace FanoSections

/-- The lowest set bit (with fuel 7). -/
def lowb : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, h => if h % 2 = 1 then 0 else lowb k (h / 2) + 1

def jb (h : Nat) : Nat := lowb 7 h

/-- The `i`-th unit vector after making room for bit `j`. -/
def eins (j i : Nat) : Nat := if i < j then 2 ^ i else 2 ^ (i + 1)

def ecol (h i : Nat) : Nat := vx (eins (jb h) i) (dt h (eins (jb h) i) * 2 ^ (jb h))

def ecols (h : Nat) : List Nat := [ecol h 0, ecol h 1, ecol h 2, ecol h 3, ecol h 4, ecol h 5]

/-- The `i`-th column of the deletion of bit `j`. -/
def dcJ (j i : Nat) : Nat := if i < j then 2 ^ i else if i = j then 0 else 2 ^ (i - 1)

def dcolsJ (j : Nat) : List Nat := [dcJ j 0, dcJ j 1, dcJ j 2, dcJ j 3, dcJ j 4, dcJ j 5, dcJ j 6]

def dcols (h : Nat) : List Nat := dcolsJ (jb h)

/-- Coordinates `F₂⁶ → ker h`. -/
def Eh (h u : Nat) : Nat := evm (ecols h) u
/-- `F₂⁷ → F₂⁶`: deletion of bit `j`. -/
def Dh (h x : Nat) : Nat := evm (dcols h) x

def allLtB (l : List Nat) : Bool := allL (fun x => Nat.ble (x + 1) 128) l

theorem allLt_of : ∀ {l : List Nat}, allLtB l = true → allLt l
  | [], _ => trivial
  | x :: l, h => by
    have h' := and_true_split h
    exact ⟨Nat.le_of_ble_eq_true h'.1, allLt_of h'.2⟩

/-! ## 1. Pullback of functionals -/

def pullF (g : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => dt g c + 2 * pullF g cs

theorem dt_mul_bit (g c u : Nat) : dt g (c * (u % 2)) = (dt g c * (u % 2)) % 2 := by
  rcases m2 u with e | e <;> rw [e]
  · rw [Nat.mul_zero, Nat.mul_zero, dt_zero]
  · rw [Nat.mul_one, Nat.mul_one]; exact (md2 0 (dt_lt2 g c)).symm

theorem pullF_dp (g : Nat) : ∀ (cs : List Nat) (k u : Nat), cs.length ≤ k →
    dp k (pullF g cs) u = dt g (evm cs u)
  | [], k, u, _ => by show dp k 0 u = dt g 0; rw [zero_dp, dt_zero]
  | c :: cs, 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | c :: cs, k+1, u, hk => by
    show ((dt g c + 2 * pullF g cs) % 2 * (u % 2) + dp k ((dt g c + 2 * pullF g cs) / 2) (u / 2)) % 2 =
      dt g (vx (c * (u % 2)) (evm cs (u / 2)))
    rw [md2 _ (dt_lt2 g c), dv2 _ (dt_lt2 g c), pullF_dp g cs k (u / 2) (Nat.le_of_succ_le_succ hk),
      dt_vx, dt_mul_bit]
    rcases m2 u with e | e <;> rw [e] <;>
      rcases dt_cases g c with e1 | e1 <;> rw [e1] <;>
      rcases dt_cases g (evm cs (u / 2)) with e2 | e2 <;> rw [e2]
    all_goals (try rfl)

theorem pullF_lt (g : Nat) : ∀ cs : List Nat, pullF g cs < 2 ^ cs.length
  | [] => Nat.succ_pos 0
  | c :: cs => by
    show dt g c + 2 * pullF g cs < 2 ^ (cs.length + 1)
    rw [Nat.pow_succ]
    have h1 := pullF_lt g cs
    have h2 := dt_lt2 g c
    lin [dt g c, pullF g cs, 2 ^ cs.length] using h1, h1, h2

/-! ## 2. Composition of column lists -/

theorem evm_mul_bit {dc : List Nat} (c u : Nat) : evm dc (c * (u % 2)) = evm dc c * (u % 2) := by
  rcases m2 u with e | e <;> rw [e]
  · rw [Nat.mul_zero, Nat.mul_zero, evm_zero]
  · rw [Nat.mul_one, Nat.mul_one]

/-- Composition of maps given by columns. -/
theorem evm_comp {dc : List Nat} (hd : allLt dc) (hl : dc.length ≤ 7) :
    ∀ (cs : List Nat) (u : Nat), evm dc (evm cs u) = evm (cs.map (evm dc)) u
  | [], _ => evm_zero _
  | c :: cs, u => by
    show evm dc (vx (c * (u % 2)) (evm cs (u / 2))) = vx (evm dc c * (u % 2)) (evm (cs.map (evm dc)) (u / 2))
    rw [← evm_comp hd hl cs (u / 2), ← evm_mul_bit c u]
    exact evm_xr hd 7 _ _ hl

/-! ## 3. Coordinate facts checked by the kernel -/

def jOK (j : Nat) : Bool :=
  allLtB (dcolsJ j) &&
  allN (fun z => (!Nat.beq (evm (dcolsJ j) z) 0 || Nat.beq z 0 || Nat.beq z (2 ^ j)) &&
    Nat.ble (evm (dcolsJ j) z + 1) 64) 128

theorem jOK_all : allN jOK 7 = true := by decide +kernel

def hOK (h : Nat) : Bool :=
  Nat.ble (jb h + 1) 7 && allLtB (ecols h) && Nat.beq (pullF h (ecols h)) 0 &&
  Nat.beq (dt h (2 ^ jb h)) 1 &&
  Nat.beq (evm (dcols h) (ecol h 0)) 1 && Nat.beq (evm (dcols h) (ecol h 1)) 2 &&
  Nat.beq (evm (dcols h) (ecol h 2)) 4 && Nat.beq (evm (dcols h) (ecol h 3)) 8 &&
  Nat.beq (evm (dcols h) (ecol h 4)) 16 && Nat.beq (evm (dcols h) (ecol h 5)) 32

theorem hOK_all : allN (fun h => Nat.beq h 0 || hOK h) 128 = true := by decide +kernel

theorem id6 : allN (fun u => Nat.beq (evm [1, 2, 4, 8, 16, 32] u) u) 64 = true := by decide +kernel

theorem h_ok {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) : hOK h = true := by
  have := allN_sound hOK_all h h2
  cases or_true_split this with
  | inl e => rw [Nat.eq_of_beq_eq_true e] at h1; exact absurd h1 (Nat.lt_irrefl 0)
  | inr e => exact e

/-- One column of `hOK`. -/
theorem h_parts {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) :
    jb h < 7 ∧ allLt (ecols h) ∧ pullF h (ecols h) = 0 ∧ dt h (2 ^ jb h) = 1 ∧
    (ecols h).map (evm (dcols h)) = [1, 2, 4, 8, 16, 32] := by
  have a := h_ok h1 h2
  have a1 := and_true_split a
  have a2 := and_true_split a1.1
  have a3 := and_true_split a2.1
  have a4 := and_true_split a3.1
  have a5 := and_true_split a4.1
  have a6 := and_true_split a5.1
  have a7 := and_true_split a6.1
  have a8 := and_true_split a7.1
  have a9 := and_true_split a8.1
  refine ⟨Nat.le_of_ble_eq_true a9.1, allLt_of a9.2, Nat.eq_of_beq_eq_true a8.2,
    Nat.eq_of_beq_eq_true a7.2, ?_⟩
  show [evm (dcols h) (ecol h 0), evm (dcols h) (ecol h 1), evm (dcols h) (ecol h 2),
    evm (dcols h) (ecol h 3), evm (dcols h) (ecol h 4), evm (dcols h) (ecol h 5)] = _
  rw [Nat.eq_of_beq_eq_true a6.2, Nat.eq_of_beq_eq_true a5.2, Nat.eq_of_beq_eq_true a4.2,
    Nat.eq_of_beq_eq_true a3.2, Nat.eq_of_beq_eq_true a2.2, Nat.eq_of_beq_eq_true a1.2]

theorem j_parts {j : Nat} (hj : j < 7) : allLt (dcolsJ j) ∧
    ∀ z, z < 128 → (evm (dcolsJ j) z = 0 → z = 0 ∨ z = 2 ^ j) ∧ evm (dcolsJ j) z < 64 := by
  have a := allN_sound jOK_all j hj
  have a1 := and_true_split a
  refine ⟨allLt_of a1.1, fun z hz => ?_⟩
  have b := and_true_split (allN_sound a1.2 z hz)
  refine ⟨fun e => ?_, Nat.le_of_ble_eq_true b.2⟩
  rw [e] at b
  cases or_true_split b.1 with
  | inl c => cases or_true_split c with
    | inl c => exact absurd c (by decide)
    | inr c => exact Or.inl (Nat.eq_of_beq_eq_true c)
  | inr c => exact Or.inr (Nat.eq_of_beq_eq_true c)

theorem dcols_lt {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) : allLt (dcols h) :=
  (j_parts (h_parts h1 h2).1).1

theorem Dh_lt {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {x : Nat} (hx : x < 128) : Dh h x < 64 :=
  ((j_parts (h_parts h1 h2).1).2 x hx).2

theorem Eh_ker {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) (u : Nat) : dt h (Eh h u) = 0 := by
  have := pullF_dp h (ecols h) 7 u (Nat.le_succ 6)
  rw [(h_parts h1 h2).2.2.1, zero_dp] at this
  exact this.symm

theorem DE {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {u : Nat} (hu : u < 64) : Dh h (Eh h u) = u := by
  show evm (dcols h) (evm (ecols h) u) = u
  rw [evm_comp (dcols_lt h1 h2) (Nat.le_refl 7), (h_parts h1 h2).2.2.2.2]
  exact Nat.eq_of_beq_eq_true (allN_sound id6 u hu)

theorem Eh_lt (h u : Nat) : Eh h u < 128 := evm_lt _ _

theorem Dh_vx {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) (x y : Nat) : Dh h (vx x y) = vx (Dh h x) (Dh h y) :=
  evm_xr (dcols_lt h1 h2) 7 x y (Nat.le_refl 7)

/-- `Eh ∘ Dh = id` on `ker h`. -/
theorem ED {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {x : Nat} (hx : x < 128) (hkx : dt h x = 0) :
    Eh h (Dh h x) = x := by
  have hd := DE h1 h2 (Dh_lt h1 h2 hx)
  have e0 : Dh h (vx x (Eh h (Dh h x))) = 0 := by rw [Dh_vx h1 h2, hd, vx_self]
  rcases ((j_parts (h_parts h1 h2).1).2 _ (vx_lt128 x (Eh h (Dh h x)))).1 e0 with e | e
  · exact (vx_eq_zero hx (Eh_lt h (Dh h x)) e).symm
  · exfalso
    have t : dt h (vx x (Eh h (Dh h x))) = 1 := by rw [e]; exact (h_parts h1 h2).2.2.2.1
    rw [dt_vx, hkx, Eh_ker h1 h2] at t
    exact absurd t (by decide)

theorem Eh_zero (h : Nat) : Eh h 0 = 0 := evm_zero _
theorem Dh_zero (h : Nat) : Dh h 0 = 0 := evm_zero _

/-- `Dh` is injective on `ker h`. -/
theorem Dh_inj {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {x y : Nat} (hx : x < 128) (hy : y < 128)
    (hkx : dt h x = 0) (hky : dt h y = 0) (e : Dh h x = Dh h y) : x = y := by
  rw [← ED h1 h2 hx hkx, ← ED h1 h2 hy hky, e]

theorem Dh_ne0 {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {x : Nat} (hx : x < 128) (hkx : dt h x = 0)
    (h0 : x ≠ 0) : Dh h x ≠ 0 := fun e => h0 (by rw [← ED h1 h2 hx hkx, e, Eh_zero])

theorem Eh_ne0 {h : Nat} (h1 : 1 ≤ h) (h2 : h < 128) {u : Nat} (hu : u < 64) (h0 : u ≠ 0) :
    Eh h u ≠ 0 := fun e => h0 (by rw [← DE h1 h2 hu, e, Dh_zero])

/-- The functional pulled back to the coordinates of `ker h`: `g' u = g (Eh u)`. -/
def resF (h g : Nat) : Nat := pullF g (ecols h)
/-- A functional on `F₂⁶` lifted to `F₂⁷`: `g x = g' (Dh x)`. -/
def liftF (h g' : Nat) : Nat := pullF g' (dcols h)

theorem resF_dt (h g u : Nat) : dt (resF h g) u = dt g (Eh h u) :=
  pullF_dp g (ecols h) 7 u (Nat.le_succ 6)

theorem liftF_dt (h g' x : Nat) : dt (liftF h g') x = dt g' (Dh h x) :=
  pullF_dp g' (dcols h) 7 x (Nat.le_refl 7)

theorem resF_lt (h g : Nat) : resF h g < 64 := pullF_lt g (ecols h)
theorem liftF_lt (h g' : Nat) : liftF h g' < 128 := pullF_lt g' (dcols h)

end FanoSections
