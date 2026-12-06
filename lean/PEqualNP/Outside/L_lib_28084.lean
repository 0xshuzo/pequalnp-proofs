import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28084_aux

def lastD (l : List ℕ) : ℕ := l.getLast?.getD 0

def chkW (N : List (List ℕ)) : ℕ → List ℕ → List ℕ → Bool
  | k, pa, pb => pa.any (fun x => decide (x ∈ pb)) ||
      match k with
      | 0 => false
      | k + 1 => (N.getD (lastD pa) []).all (fun x =>
          (N.getD (lastD pb) []).all (fun y => chkW N k (pa ++ [x]) (pb ++ [y])))

theorem lastD_range (p : ℕ → ℕ) (i : ℕ) : lastD ((List.range (i + 1)).map p) = p i := by
  simp [lastD, List.range_succ, List.getLast?_append]

theorem sound (N : List (List ℕ)) (p q : ℕ → ℕ)
    (hs : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []) :
    ∀ k i, chkW N k ((List.range (i + 1)).map p) ((List.range (i + 1)).map q) = true →
      ∃ a b, p a = q b := by
  intro k
  induction k with
  | zero =>
    intro i h
    simp only [chkW, Bool.or_false, List.any_eq_true, decide_eq_true_eq, List.mem_map,
      List.mem_range] at h
    obtain ⟨x, ⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩ := h
    exact ⟨a, b, hb.symm⟩
  | succ k ih =>
    intro i h
    simp only [chkW, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨x, hx, hxb⟩ | h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hxb
      exact ⟨a, b, hb.symm⟩
    · rw [lastD_range, lastD_range] at h
      have h2 := h (p (i + 1)) (hs i).1 (q (i + 1)) (hs i).2
      have e1 : (List.range (i + 1)).map p ++ [p (i + 1)] = (List.range (i + 1 + 1)).map p := by
        simp [List.range_succ]
      have e2 : (List.range (i + 1)).map q ++ [q (i + 1)] = (List.range (i + 1 + 1)).map q := by
        simp [List.range_succ]
      rw [e1, e2] at h2
      exact ih (i + 1) h2

end PEqualNP.Outside.L_lib_28084_aux

open PEqualNP.Outside.L_lib_28084_aux in
theorem PEqualNP.Outside.L_lib_28084 :
    let N : List (List ℕ) := [[2, 12], [2, 3, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hdisj⟩
  have hk : chkW N 8 [0] [1] = true := by decide +kernel
  have e1 : (List.range (0 + 1)).map p = [0] := by simp [hp0]
  have e2 : (List.range (0 + 1)).map q = [1] := by simp [hq0]
  obtain ⟨a, b, hab⟩ := sound N p q hs 8 0 (by rw [e1, e2]; exact hk)
  exact hdisj a b hab
