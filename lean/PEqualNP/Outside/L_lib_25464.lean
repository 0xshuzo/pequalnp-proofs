import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25464

private abbrev F := ZMod 3
private abbrev V (n : ℕ) := Fin n → F

private def R (z : F) : ℤ := if z = 0 then 1 else if z = 1 then 0 else -1
private def I (z : F) : ℤ := if z = 0 then 0 else if z = 1 then 1 else -1
private def T (z : F) : ℤ := if z = 0 then 2 else -1

private theorem tr_id : ∀ a b : F, T (a-b) =
    2*(R a * R b) - R a * I b - I a * R b + 2*(I a * I b) := by decide

private theorem triple : ∀ a h : F, h ≠ 0 → T a + T (a+h) + T (a+h+h) = 0 := by decide

private theorem corr {n : ℕ} (b : V n → F) :
    (∑ a, ∑ c, T (b a - b c)) =
      2*((∑ a, R (b a))*(∑ a, R (b a)) - (∑ a, R (b a))*(∑ a, I (b a)) +
      (∑ a, I (b a))*(∑ a, I (b a))) := by
  simp only [tr_id, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private def bad {n : ℕ} (adj : Fin n → Fin n → Bool) (c : V n) : F :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => e.1 < e.2 ∧ adj e.1 e.2 = true ∧ c e.1 = c e.2)).card : ℕ)

private def lap {n : ℕ} (adj : Fin n → Fin n → Bool) (x : V n) (u : Fin n) : F :=
  ∑ v, if adj u v then x u - x v else 0

private def dot {n : ℕ} (x y : V n) : F := ∑ u, x u * y u

private theorem dot_add {n : ℕ} (x y z : V n) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private def edges {n : ℕ} (adj : Fin n → Fin n → Bool) (x y : V n) : F :=
  ∑ u, ∑ v, if u < v ∧ adj u v = true then (x u - x v)*(y u - y v) else 0

private theorem upper_sum {n : ℕ} (f : Fin n → Fin n → F) (diag : ∀ u, f u u = 0) :
    (∑ u, ∑ v, if u < v then f u v + f v u else 0) = ∑ u, ∑ v, f u v := by
  have split (u v) : (if u < v then f u v + f v u else 0) =
      (if u < v then f u v else 0) + (if u < v then f v u else 0) := by split <;> simp_all
  simp_rw [split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if u < v then f v u else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp [diag]
  · simp [h, not_lt_of_gt h]

private theorem edges_dot {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (x y : V n) : edges adj x y = dot y (lap adj x) := by
  let f := fun u v => if adj u v then y u * (x u - x v) else (0 : F)
  have eq (u v) : (if u < v ∧ adj u v = true then (x u-x v)*(y u-y v) else 0) =
      (if u < v then f u v + f v u else 0) := by
    unfold f
    rw [← hs u v]
    by_cases huv : u < v <;> cases he : adj u v <;> simp [huv]; ring
  unfold edges dot lap
  simp_rw [eq]
  rw [upper_sum f (by intro u; simp [f])]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [f, mul_ite, mul_zero]

private theorem indicator : ∀ a b c d : F,
    (if a+c=b+d then (1:F) else 0) - (if a=b then 1 else 0) =
      -((c-d)*(c-d)) - 2*((c-d)*(a-b)) := by decide

private theorem bad_sum {n : ℕ} (adj : Fin n → Fin n → Bool) (x : V n) :
    bad adj x = ∑ u, ∑ v, if u<v ∧ adj u v = true ∧ x u=x v then 1 else 0 := by
  unfold bad
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]

private theorem diff {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (x y : V n) : bad adj (y+x) - bad adj y = -dot x (lap adj x) - 2*dot y (lap adj x) := by
  rw [← edges_dot adj hs x x, ← edges_dot adj hs x y, bad_sum, bad_sum]
  unfold edges
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : u<v ∧ adj u v = true
  · simpa [h.1, h.2] using indicator (y u) (y v) (x u) (x v)
  · have no (z : V n) : ¬ (u<v ∧ adj u v = true ∧ z u=z v) := fun e => h ⟨e.1,e.2.1⟩
    simp only [ite_eq_right (no _), ite_eq_right h, mul_zero, neg_zero, sub_zero]

private theorem shift {n : ℕ} (f : V n → ℤ) (a : V n) : (∑ y, f (y+a)) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem vanish {n : ℕ} (z : V n) (c : F) (hz : ¬∀ u, z u=0) :
    (∑ y, T (c-2*dot y z)) = 0 := by
  classical
  obtain ⟨u,hu⟩ := not_forall.mp hz
  let e : V n := fun v => if u=v then 1 else 0
  have de : dot e z = z u := by simp [dot,e,ite_mul]
  let h := -2*z u
  have hn : h ≠ 0 := mul_ne_zero (by decide) hu
  let f := fun y : V n => T (c-2*dot y z)
  have step (y : V n) : c-2*dot (y+e) z = c-2*dot y z+h := by rw [dot_add, de]; dsimp [h]; ring
  have three (y : V n) : f y + f (y+e) + f ((y+e)+e) = 0 := by
    simpa only [f, step] using triple (c-2*dot y z) h hn
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => three y)
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at sum
  rw [show (∑ y, f (y+e+e)) = ∑ y, f (y+e) from shift (fun y => f (y+e)) e, shift f e] at sum
  change (∑ y, f y) = 0
  omega

private theorem lap_add {n : ℕ} (adj : Fin n → Fin n → Bool) (x y : V n) (u : Fin n) :
    lap adj (x+y) u = lap adj x u + lap adj y u := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp_all; ring

private theorem lap_neg {n : ℕ} (adj : Fin n → Fin n → Bool) (x : V n) (u : Fin n) :
    lap adj (-x) u = -lap adj x u := by
  unfold lap
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp_all; ring

private def ker {n : ℕ} (adj : Fin n → Fin n → Bool) : AddSubgroup (V n) := by
  refine { carrier := {x | ∀ u, lap adj x u = 0}, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }
  · intro x y hx hy u
    rw [lap_add, hx u, hy u, add_zero]
  · simp [lap]
  · intro x hx u
    rw [lap_neg, hx u, neg_zero]

private theorem cardV (n : ℕ) : Fintype.card (V n) = 3^n := by
  simp [V, F, ZMod.card]

private theorem count {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∃ d ≤ n, ((Finset.univ : Finset (V n)).filter (fun x => ∀ u, lap adj x u = 0)).card = 3^d := by
  classical
  have hd := (ker adj).card_addSubgroup_dvd_card
  change Nat.card {x : V n // ∀ u, lap adj x u = 0} ∣ Nat.card (V n) at hd
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, cardV] at hd
  rw [Fintype.card_subtype] at hd
  exact (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd

private theorem total {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u) :
    (∑ a, ∑ c, T (bad adj a - bad adj c)) =
     2*(3:ℤ)^n * (((Finset.univ : Finset (V n)).filter (fun x => ∀ u, lap adj x u=0)).card : ℕ) := by
  classical
  have inner (x : V n) : (∑ y, T (bad adj (y+x) - bad adj y)) =
      (2*(3:ℤ)^n) * (if ∀ u, lap adj x u=0 then 1 else 0) := by
    simp_rw [diff adj hs]
    by_cases hz : ∀ u, lap adj x u=0
    · simp [hz,dot,T,mul_comm]
    · simp [hz, vanish (lap adj x) (-dot x (lap adj x)) hz]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c, ∑ x, T (bad adj (c+x) - bad adj c) := by
      apply Finset.sum_congr rfl
      intro c _
      simpa only [add_comm c] using (shift (fun a => T (bad adj a - bad adj c)) c).symm
    _ = ∑ x, ∑ c, T (bad adj (c+x) - bad adj c) := Finset.sum_comm
    _ = _ := by simp_rw [inner]; rw [← Finset.mul_sum, Finset.sum_boole]

end PEqualNP.Outside.L_lib_25464

theorem PEqualNP.Outside.L_lib_25464 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let chiRe (z : ZMod 3) : ℤ :=
    if z = (0 : ZMod 3) then (1 : ℤ) else if z = (1 : ZMod 3) then (0 : ℤ) else (-1 : ℤ)
  let chiIm (z : ZMod 3) : ℤ :=
    if z = (0 : ZMod 3) then (0 : ℤ) else if z = (1 : ZMod 3) then (1 : ℤ) else (-1 : ℤ)
  let bad (c : Fin n → ZMod 3) : ℕ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true ∧ c e.1 = c e.2)).card
  let SRe : ℤ :=
    (Finset.univ : Finset (Fin n → ZMod 3)).sum (fun c => chiRe ((bad c : ℕ) : ZMod 3))
  let SIm : ℤ :=
    (Finset.univ : Finset (Fin n → ZMod 3)).sum (fun c => chiIm ((bad c : ℕ) : ZMod 3))
  let K : ℕ :=
    ((Finset.univ : Finset (Fin n → ZMod 3)).filter
      (fun x : Fin n → ZMod 3 => ∀ u : Fin n,
        (Finset.univ : Finset (Fin n)).sum
          (fun v : Fin n => if adj u v = true then x u - x v else (0 : ZMod 3)) = 0)).card
  SRe * SRe - SRe * SIm + SIm * SIm = (3 : ℤ) ^ n * (K : ℤ) ∧ ∃ d : ℕ, d ≤ n ∧ K = 3 ^ d := by
  intro n adj hs _
  dsimp only
  constructor
  · have h := (PEqualNP.Outside.L_lib_25464.corr (PEqualNP.Outside.L_lib_25464.bad adj)).symm.trans
      (PEqualNP.Outside.L_lib_25464.total adj hs)
    change (∑ a, PEqualNP.Outside.L_lib_25464.R (PEqualNP.Outside.L_lib_25464.bad adj a)) *
      (∑ a, PEqualNP.Outside.L_lib_25464.R (PEqualNP.Outside.L_lib_25464.bad adj a)) -
      (∑ a, PEqualNP.Outside.L_lib_25464.R (PEqualNP.Outside.L_lib_25464.bad adj a)) *
      (∑ a, PEqualNP.Outside.L_lib_25464.I (PEqualNP.Outside.L_lib_25464.bad adj a)) +
      (∑ a, PEqualNP.Outside.L_lib_25464.I (PEqualNP.Outside.L_lib_25464.bad adj a)) *
      (∑ a, PEqualNP.Outside.L_lib_25464.I (PEqualNP.Outside.L_lib_25464.bad adj a)) =
      (3:ℤ)^n * (((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => ∀ u, PEqualNP.Outside.L_lib_25464.lap adj x u=0)).card : ℕ)
    linarith only [h]
  · exact PEqualNP.Outside.L_lib_25464.count adj
