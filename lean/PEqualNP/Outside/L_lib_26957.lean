import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26957

/-- All sublists of a list, as lists. -/
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (fun s => x :: s)

theorem filter_mem_subs (f : ℕ → Bool) : ∀ l : List ℕ, l.filter f ∈ subs l
  | [] => by simp [subs]
  | x :: xs => by
      have ih := filter_mem_subs f xs
      by_cases h : f x = true
      · rw [List.filter_cons_of_pos h]
        simp only [subs, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, ih, rfl⟩
      · rw [List.filter_cons_of_neg h]
        simp only [subs, List.mem_append]
        exact Or.inl ih

/-- Every vertex of S has an out-neighbour in S. -/
def closedB (N : List (List ℕ)) (S : List ℕ) : Bool :=
  S.all (fun v => (N.getD v []).any (fun w => decide (w ∈ S)))

/-- S holds c and is closed. -/
def goodB (N : List (List ℕ)) (c : ℕ) (S : List ℕ) : Bool :=
  decide (c ∈ S) && closedB N S

/-- The finite check: arcs stay inside the vertex set, and every closed set with a meets every closed set with b. -/
def okB (N : List (List ℕ)) (a b : ℕ) : Bool :=
  N.all (fun row => row.all (fun w => decide (w < N.length))) &&
  ((subs (List.range N.length)).filter (goodB N a)).all (fun S =>
    ((subs (List.range N.length)).filter (goodB N b)).all (fun T =>
      S.any (fun v => decide (v ∈ T))))

theorem walk_set (N : List (List ℕ)) (c : ℕ) (hc : c < N.length)
    (hrows : ∀ row ∈ N, ∀ w ∈ row, w < N.length)
    (p : ℕ → ℕ) (h0 : p 0 = c) (hs : ∀ i, p (i + 1) ∈ N.getD (p i) []) :
    ∃ S ∈ subs (List.range N.length), goodB N c S = true ∧ ∀ v ∈ S, ∃ i, p i = v := by
  classical
  have hb : ∀ i, p i < N.length := by
    intro i
    cases i with
    | zero => rw [h0]; exact hc
    | succ k =>
      have hm := hs k
      rcases Nat.lt_or_ge (p k) N.length with hlt | hge
      · rw [List.getD_eq_getElem _ _ hlt] at hm
        exact hrows _ (List.getElem_mem hlt) _ hm
      · rw [List.getD_eq_default _ _ hge] at hm
        simp at hm
  refine ⟨(List.range N.length).filter (fun v => decide (∃ i, p i = v)), filter_mem_subs _ _, ?_, ?_⟩
  · simp only [goodB, closedB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨hc, 0, h0⟩, ?_⟩
    rintro v ⟨_, i, rfl⟩
    exact ⟨p (i + 1), hs i, hb _, i + 1, rfl⟩
  · intro v hv
    have h2 := (List.mem_filter.mp hv).2
    simpa using h2

theorem main (N : List (List ℕ)) (a b : ℕ) (hok : okB N a b = true)
    (ha : a < N.length) (hb : b < N.length) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hrows, hall⟩ := hok
  obtain ⟨S, hS, hgS, hSp⟩ := walk_set N a ha hrows p hp0 (fun i => (hs i).1)
  obtain ⟨T, hT, hgT, hTq⟩ := walk_set N b hb hrows q hq0 (fun i => (hs i).2)
  have h := hall S (List.mem_filter.mpr ⟨hS, hgS⟩) T (List.mem_filter.mpr ⟨hT, hgT⟩)
  rw [List.any_eq_true] at h
  obtain ⟨v, hvS, hvT⟩ := h
  have hvT2 : v ∈ T := by simpa using hvT
  obtain ⟨i, hi⟩ := hSp v hvS
  obtain ⟨j, hj⟩ := hTq v hvT2
  exact hd i j (hi.trans hj.symm)

theorem check : okB [[1, 3, 4], [2, 3, 4, 7], [5, 7], [4, 6], [6, 7], [0, 3], [0, 2], [1, 5, 6]] 5 6 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_26957

theorem PEqualNP.Outside.L_lib_26957 : let N : List (List ℕ) := [[1, 3, 4], [2, 3, 4, 7], [5, 7], [4, 6], [6, 7], [0, 3], [0, 2], [1, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  exact PEqualNP.Outside.L_lib_26957.main [[1, 3, 4], [2, 3, 4, 7], [5, 7], [4, 6], [6, 7], [0, 3], [0, 2], [1, 5, 6]] 5 6
    PEqualNP.Outside.L_lib_26957.check (by decide) (by decide)
