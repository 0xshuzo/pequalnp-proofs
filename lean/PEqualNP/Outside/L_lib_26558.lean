import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26558_aux

def ok (N : List (List ℕ)) (n a b : ℕ) (P Q : List Bool) : Bool :=
  P.getD a false && Q.getD b false &&
  (List.range n).all (fun v => !(P.getD v false && Q.getD v false)) &&
  (List.range n).all (fun v => !P.getD v false || (N.getD v []).any (fun w => P.getD w false)) &&
  (List.range n).all (fun v => !Q.getD v false || (N.getD v []).any (fun w => Q.getD w false))

def lists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (lists k).flatMap (fun l => [false :: l, true :: l])

theorem mem_lists : ∀ (k : ℕ) (l : List Bool), l.length = k → l ∈ lists k := by
  intro k
  induction k with
  | zero => intro l hl; simp [List.length_eq_zero_iff.mp hl, lists]
  | succ k ih =>
    intro l hl
    match l, hl with
    | x :: t, hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [lists, List.mem_flatMap]
      refine ⟨t, ih t hl, ?_⟩
      cases x <;> simp

theorem getD_ofFn (n : ℕ) (f : Fin n → Bool) (v : ℕ) :
    (List.ofFn f).getD v false = if h : v < n then f ⟨v, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem no_pair (N : List (List ℕ)) (n a b : ℕ) (ha : a < n) (hb : b < n)
    (hbd : ∀ v < n, ∀ w ∈ N.getD v [], w < n)
    (hnone : ∀ P ∈ lists n, ∀ Q ∈ lists n, ok N n a b P Q = false)
    (p q : ℕ → ℕ) (hp0 : p 0 = a) (hq0 : q 0 = b)
    (hstep : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (hdis : ∀ i j, p i ≠ q j) : False := by
  classical
  have bd : ∀ (r : ℕ → ℕ), r 0 < n → (∀ i, r (i + 1) ∈ N.getD (r i) []) → ∀ i, r i < n := by
    intro r h0 hs i
    induction i with
    | zero => exact h0
    | succ i ih => exact hbd _ ih _ (hs i)
  have bp := bd p (hp0 ▸ ha) (fun i => (hstep i).1)
  have bq := bd q (hq0 ▸ hb) (fun i => (hstep i).2)
  let P := List.ofFn (fun v : Fin n => decide (∃ i, p i = v))
  let Q := List.ofFn (fun v : Fin n => decide (∃ i, q i = v))
  have hP : ∀ v, P.getD v false = true ↔ v < n ∧ ∃ i, p i = v := by
    intro v
    simp only [P, getD_ofFn]
    split_ifs with h <;> simp [h]
  have hQ : ∀ v, Q.getD v false = true ↔ v < n ∧ ∃ i, q i = v := by
    intro v
    simp only [Q, getD_ofFn]
    split_ifs with h <;> simp [h]
  have hok : ok N n a b P Q = true := by
    simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.or_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨(hP a).2 ⟨ha, 0, hp0⟩, (hQ b).2 ⟨hb, 0, hq0⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · intro v _
      cases hpv : P.getD v false
      · simp
      · obtain ⟨-, i, hi⟩ := (hP v).1 hpv
        cases hqv : Q.getD v false
        · simp
        · obtain ⟨-, j, hj⟩ := (hQ v).1 hqv
          exact absurd (hi.trans hj.symm) (hdis i j)
    · intro v _
      cases hpv : P.getD v false
      · simp
      · obtain ⟨-, i, rfl⟩ := (hP _).1 hpv
        right
        exact ⟨p (i + 1), (hstep i).1, (hP _).2 ⟨bp _, i + 1, rfl⟩⟩
    · intro v _
      cases hqv : Q.getD v false
      · simp
      · obtain ⟨-, i, rfl⟩ := (hQ _).1 hqv
        right
        exact ⟨q (i + 1), (hstep i).2, (hQ _).2 ⟨bq _, i + 1, rfl⟩⟩
  have h1 := hnone P (mem_lists n P (by simp [P])) Q (mem_lists n Q (by simp [Q]))
  rw [hok] at h1
  exact Bool.noConfusion h1

def N0 : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 7], [1, 6], [1, 7], [0, 1]]

theorem none0 : ∀ P ∈ lists 8, ∀ Q ∈ lists 8, ok N0 8 0 1 P Q = false := by decide +kernel

theorem bd0 : ∀ v < 8, ∀ w ∈ N0.getD v [], w < 8 := by decide +kernel

end PEqualNP.Outside.L_lib_26558_aux

theorem PEqualNP.Outside.L_lib_26558 :
    let N : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 7], [1, 6], [1, 7], [0, 1]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  exact PEqualNP.Outside.L_lib_26558_aux.no_pair PEqualNP.Outside.L_lib_26558_aux.N0 8 0 1 (by norm_num) (by norm_num)
    PEqualNP.Outside.L_lib_26558_aux.bd0 PEqualNP.Outside.L_lib_26558_aux.none0 p q hp0 hq0 hstep hdis
