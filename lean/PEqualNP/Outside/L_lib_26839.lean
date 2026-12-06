import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26839

def ok (N : List (List ℕ)) (a : ℕ) (S : List ℕ) : Bool :=
  S.contains a && S.all (fun v => (N.getD v []).any (fun w => S.contains w))

def chk (N : List (List ℕ)) (a b : ℕ) : Bool :=
  (List.range N.length).sublists.all (fun S => !(ok N a S) ||
    (List.range N.length).sublists.all (fun T => !(ok N b T) || S.any (fun v => T.contains v)))

theorem lt_of_step (N : List (List ℕ)) (v w : ℕ) (h : w ∈ N.getD v []) : v < N.length := by
  by_contra hv
  have : N.getD v [] = [] := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  rw [this] at h
  exact List.not_mem_nil h

theorem walk_ok (N : List (List ℕ)) (a : ℕ) (p : ℕ → ℕ) (h0 : p 0 = a)
    (hs : ∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) :
    ∃ S : List ℕ, S ∈ (List.range N.length).sublists ∧ ok N a S = true ∧
      ∀ v : ℕ, v ∈ S → ∃ i : ℕ, p i = v := by
  classical
  have hlt : ∀ i : ℕ, p i < N.length := fun i => lt_of_step N _ _ (hs i)
  have hmem : ∀ i : ℕ, p i ∈ (List.range N.length).filter (fun v => decide (∃ i : ℕ, p i = v)) := by
    intro i
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hlt i, i, rfl⟩
  refine ⟨(List.range N.length).filter (fun v => decide (∃ i : ℕ, p i = v)), ?_, ?_, ?_⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · unfold ok
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true]
    refine ⟨h0 ▸ hmem 0, ?_⟩
    intro v hv
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    obtain ⟨_, i, rfl⟩ := hv
    exact ⟨p (i + 1), hs i, hmem (i + 1)⟩
  · intro v hv
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    exact hv.2

theorem no_walks (N : List (List ℕ)) (a b : ℕ) (hc : chk N a b = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hs, hne⟩
  obtain ⟨S, hS, hSok, hSp⟩ := walk_ok N a p hp0 (fun i => (hs i).1)
  obtain ⟨T, hT, hTok, hTq⟩ := walk_ok N b q hq0 (fun i => (hs i).2)
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have h1 := hc S hS
  rw [hSok] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 T hT
  rw [hTok] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.contains_iff_mem] at h2
  obtain ⟨v, hvS, hvT⟩ := h2
  obtain ⟨i, hi⟩ := hSp v hvS
  obtain ⟨j, hj⟩ := hTq v hvT
  exact hne i j (hi.trans hj.symm)

end PEqualNP.Outside.L_lib_26839

theorem PEqualNP.Outside.L_lib_26839 : (
  let N : List (List ℕ) := [[1, 2, 7], [2, 5], [3, 4, 5, 6], [1, 5], [1, 3], [0, 1, 2, 3, 4, 6, 7], [3, 4, 5], [1, 2, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  exact PEqualNP.Outside.L_lib_26839.no_walks N 0 4 (by decide +kernel)
