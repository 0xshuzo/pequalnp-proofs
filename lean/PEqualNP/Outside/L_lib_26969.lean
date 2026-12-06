import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26969_aux

def okP (N : List (List ℕ)) (n a : ℕ) (P : List Bool) : Bool :=
  P.getD a false &&
  (List.range n).all (fun v => !P.getD v false || (N.getD v []).any (fun w => P.getD w false))

def step (N : List (List ℕ)) (n : ℕ) (Q : List Bool) : List Bool :=
  (List.range n).map (fun v => Q.getD v false && (N.getD v []).any (fun w => Q.getD w false))

def compl (n : ℕ) (P : List Bool) : List Bool := (List.range n).map (fun v => !P.getD v false)

def test (N : List (List ℕ)) (n a b : ℕ) (P : List Bool) : Bool :=
  !okP N n a P || !((step N n)^[n] (compl n P)).getD b false

def chk (N : List (List ℕ)) (n a b : ℕ) : ℕ → List Bool → Bool
  | 0, pre => test N n a b pre
  | k + 1, pre => chk N n a b k (false :: pre) && chk N n a b k (true :: pre)

theorem chk_sound (N : List (List ℕ)) (n a b : ℕ) : ∀ (k : ℕ) (pre : List Bool),
    chk N n a b k pre = true → ∀ l : List Bool, l.length = k → test N n a b (l.reverse ++ pre) = true := by
  intro k
  induction k with
  | zero =>
    intro pre h l hl
    rw [List.length_eq_zero_iff.mp hl]
    simpa [chk] using h
  | succ k ih =>
    intro pre h l hl
    match l, hl with
    | x :: t, hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [chk, Bool.and_eq_true] at h
      have e : (x :: t).reverse ++ pre = t.reverse ++ (x :: pre) := by simp
      rw [e]
      cases x
      · exact ih _ h.1 t hl
      · exact ih _ h.2 t hl

theorem getD_ofFn (n : ℕ) (f : Fin n → Bool) (v : ℕ) :
    (List.ofFn f).getD v false = if h : v < n then f ⟨v, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem getD_mapRange (n v : ℕ) (f : ℕ → Bool) :
    ((List.range n).map f).getD v false = if v < n then f v else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_map, List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem no_pair (N : List (List ℕ)) (n a b : ℕ) (ha : a < n) (hb : b < n)
    (hbd : ∀ v < n, ∀ w ∈ N.getD v [], w < n)
    (hnone : chk N n a b n [] = true)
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
  have hP : ∀ v, P.getD v false = true ↔ v < n ∧ ∃ i, p i = v := by
    intro v
    simp only [P, getD_ofFn]
    split_ifs with h <;> simp [h]
  have hok : okP N n a P = true := by
    simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true]
    refine ⟨(hP a).2 ⟨ha, 0, hp0⟩, ?_⟩
    intro v _
    cases hpv : P.getD v false
    · simp
    · obtain ⟨-, i, rfl⟩ := (hP _).1 hpv
      right
      exact ⟨p (i + 1), (hstep i).1, (hP _).2 ⟨bp _, i + 1, rfl⟩⟩
  have hin : ∀ k j, ((step N n)^[k] (compl n P)).getD (q j) false = true := by
    intro k
    induction k with
    | zero =>
      intro j
      simp only [Function.iterate_zero, id, compl, getD_mapRange, bq j, ↓reduceIte]
      cases hpv : P.getD (q j) false
      · rfl
      · obtain ⟨-, i, hi⟩ := (hP _).1 hpv
        exact absurd hi (hdis i j)
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply', step, getD_mapRange]
      simp only [bq j, ↓reduceIte, Bool.and_eq_true, List.any_eq_true]
      exact ⟨ih j, q (j + 1), (hstep j).2, ih (j + 1)⟩
  have h1 := chk_sound N n a b n [] hnone P.reverse (by simp [P])
  simp only [List.reverse_reverse, List.append_nil, test, hok, Bool.not_true, Bool.false_or,
    Bool.not_eq_true'] at h1
  have h2 := hin n 0
  rw [hq0, h1] at h2
  exact Bool.noConfusion h2

def N0 : List (List ℕ) := [[2, 7], [2, 3], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1]]

theorem none0 : chk N0 12 0 1 12 [] = true := by decide +kernel

theorem bd0 : ∀ v < 12, ∀ w ∈ N0.getD v [], w < 12 := by decide +kernel

end PEqualNP.Outside.L_lib_26969_aux

theorem PEqualNP.Outside.L_lib_26969 :
    let N : List (List ℕ) := [[2, 7], [2, 3], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  exact PEqualNP.Outside.L_lib_26969_aux.no_pair PEqualNP.Outside.L_lib_26969_aux.N0 12 0 1 (by norm_num) (by norm_num)
    PEqualNP.Outside.L_lib_26969_aux.bd0 PEqualNP.Outside.L_lib_26969_aux.none0 p q hp0 hq0 hstep hdis
