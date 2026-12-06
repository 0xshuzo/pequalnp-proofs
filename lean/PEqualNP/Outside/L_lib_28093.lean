import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28093_aux

def step (N : List (List ℕ)) (n : ℕ) (Q : List Bool) : List Bool :=
  (List.range n).map (fun v => Q.getD v false && (N.getD v []).any (fun w => Q.getD w false))

def compl (n : ℕ) (S : List ℕ) : List Bool := (List.range n).map (fun v => !(decide (v ∈ S)))

def test (N : List (List ℕ)) (n K b : ℕ) (S : List ℕ) : Bool :=
  !((step N n)^[K] (compl n S)).getD b false

def chk (N : List (List ℕ)) (n K b : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | f + 1, path => (N.getD (path.headD 0) []).all (fun w =>
      if w ∈ path then test N n K b path else chk N n K b f (w :: path))

theorem getD_mapRange (n v : ℕ) (f : ℕ → Bool) :
    ((List.range n).map f).getD v false = if v < n then f v else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_map, List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

def pathOf (p : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range (k + 1)).reverse.map p

theorem pathOf_succ (p : ℕ → ℕ) (k : ℕ) : pathOf p (k + 1) = p (k + 1) :: pathOf p k := by
  simp [pathOf, List.range_succ]

theorem pathOf_head (p : ℕ → ℕ) (k : ℕ) : (pathOf p k).headD 0 = p k := by
  simp [pathOf, List.range_succ]

theorem mem_pathOf (p : ℕ → ℕ) (k x : ℕ) (h : x ∈ pathOf p k) : ∃ i, p i = x := by
  simp only [pathOf, List.mem_map] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, hi⟩

theorem no_pair (N : List (List ℕ)) (n K a b : ℕ) (_ha : a < n) (hb : b < n)
    (hbd : ∀ v < n, ∀ w ∈ N.getD v [], w < n)
    (hchk : chk N n K b (n + 1) [a] = true)
    (p q : ℕ → ℕ) (hp0 : p 0 = a) (hq0 : q 0 = b)
    (hstep : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (hdis : ∀ i j, p i ≠ q j) : False := by
  have bq : ∀ i, q i < n := by
    intro i
    induction i with
    | zero => exact hq0 ▸ hb
    | succ i ih => exact hbd _ ih _ (hstep i).2
  have key : ∀ S : List ℕ, (∀ x ∈ S, ∃ i, p i = x) → test N n K b S = true → False := by
    intro S hS ht
    have hin : ∀ k j, ((step N n)^[k] (compl n S)).getD (q j) false = true := by
      intro k
      induction k with
      | zero =>
        intro j
        simp only [Function.iterate_zero, id, compl, getD_mapRange, bq j, ite_true,
          Bool.not_eq_true', decide_eq_false_iff_not]
        intro hm
        obtain ⟨i, hi⟩ := hS _ hm
        exact hdis i j hi
      | succ k ih =>
        intro j
        rw [Function.iterate_succ_apply', step, getD_mapRange]
        simp only [bq j, ite_true, Bool.and_eq_true, List.any_eq_true]
        exact ⟨ih j, q (j + 1), (hstep j).2, ih (j + 1)⟩
    have h2 := hin K 0
    rw [hq0] at h2
    simp only [test, h2, Bool.not_true] at ht
    exact Bool.noConfusion ht
  have main : ∀ f k, chk N n K b f (pathOf p k) = true → False := by
    intro f
    induction f with
    | zero => intro k h; simp [chk] at h
    | succ f ih =>
      intro k h
      simp only [chk, List.all_eq_true, pathOf_head] at h
      have hw := h (p (k + 1)) (hstep k).1
      by_cases hm : p (k + 1) ∈ pathOf p k
      · simp only [hm, ite_true] at hw
        exact key _ (mem_pathOf p k) hw
      · simp only [hm, ite_false] at hw
        rw [← pathOf_succ] at hw
        exact ih (k + 1) hw
  have h0 : pathOf p 0 = [a] := by simp [pathOf, hp0]
  exact main (n + 1) 0 (h0 ▸ hchk)

def N0 : List (List ℕ) := [[1, 8], [3, 8], [1, 3, 5, 7], [4, 9, 10], [5, 10], [6, 11, 12], [7, 12], [0, 13], [9, 14, 15], [10, 15], [11, 16, 17], [12, 17], [13, 18, 19], [0, 19], [2, 15], [2, 16], [2, 17], [2, 18], [2, 19], [0, 2]]

theorem chk0 : chk N0 20 14 2 (20 + 1) [0] = true := by decide +kernel

theorem bd0 : ∀ v < 20, ∀ w ∈ N0.getD v [], w < 20 := by decide +kernel

end PEqualNP.Outside.L_lib_28093_aux

theorem PEqualNP.Outside.L_lib_28093 :
    let N : List (List ℕ) := [[1, 8], [3, 8], [1, 3, 5, 7], [4, 9, 10], [5, 10], [6, 11, 12], [7, 12], [0, 13], [9, 14, 15], [10, 15], [11, 16, 17], [12, 17], [13, 18, 19], [0, 19], [2, 15], [2, 16], [2, 17], [2, 18], [2, 19], [0, 2]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  exact PEqualNP.Outside.L_lib_28093_aux.no_pair PEqualNP.Outside.L_lib_28093_aux.N0 20 14 0 2 (by norm_num) (by norm_num)
    PEqualNP.Outside.L_lib_28093_aux.bd0 PEqualNP.Outside.L_lib_28093_aux.chk0 p q hp0 hq0 hstep hdis
