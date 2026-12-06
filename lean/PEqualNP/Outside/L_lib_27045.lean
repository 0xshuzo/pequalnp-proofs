import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_27045_aux

private def neighbors : List (List ℕ) :=
  [[5, 6], [2, 7], [3, 8], [9, 10], [0, 1], [1, 2, 6], [1, 2], [2, 3], [3, 4], [0, 4, 10], [0, 4]]

private def traces : ℕ → ℕ → List (List ℕ)
  | 0, v => [[v]]
  | n + 1, v =>
    (neighbors.getD v []).flatMap fun w => (traces n w).map (v :: ·)

private def trace (walk : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ
  | 0 => [walk i]
  | n + 1 => walk i :: trace walk (i + 1) n

private theorem trace_mem (walk : ℕ → ℕ)
    (step : ∀ i, walk (i + 1) ∈ neighbors.getD (walk i) []) :
    ∀ n i, trace walk i n ∈ traces n (walk i) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [trace, traces]
  | succ n ih =>
    intro i
    simp only [trace, traces, List.mem_flatMap, List.mem_map]
    exact ⟨walk (i + 1), step i, trace walk (i + 1) n, ih (i + 1), rfl⟩

private theorem trace_vertex (walk : ℕ → ℕ) (v : ℕ) :
    ∀ n i, v ∈ trace walk i n → ∃ j, walk j = v := by
  intro n
  induction n with
  | zero =>
    intro i h
    have hv : v = walk i := by simpa [trace] using h
    exact ⟨i, hv.symm⟩
  | succ n ih =>
    intro i h
    rw [trace, List.mem_cons] at h
    rcases h with hv | hv
    · exact ⟨i, hv.symm⟩
    · exact ih (i + 1) hv

private def meet (xs ys : List ℕ) : Bool :=
  xs.any (fun v => ys.contains v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem bounded_walks_meet :
    (traces 5 5).all (fun xs => (traces 5 10).all (meet xs)) = true := by
  decide

end PEqualNP.Outside.L_lib_27045_aux

open PEqualNP.Outside.L_lib_27045_aux

theorem PEqualNP.Outside.L_lib_27045 :
  let N : List (List ℕ) := [[5, 6], [2, 7], [3, 8], [9, 10], [0, 1], [1, 2, 6], [1, 2], [2, 3], [3, 4], [0, 4, 10], [0, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  change ¬ ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ neighbors.getD (p i) [] ∧ q (i + 1) ∈ neighbors.getD (q i) []) ∧
    (∀ i j, p i ≠ q j)
  rintro ⟨p, q, hp, hq, steps, disjoint⟩
  have hpTrace := trace_mem p (fun i => (steps i).1) 5 0
  have hqTrace := trace_mem q (fun i => (steps i).2) 5 0
  rw [hp] at hpTrace
  rw [hq] at hqTrace
  have hLeft := List.all_eq_true.mp bounded_walks_meet _ hpTrace
  have hMeet := List.all_eq_true.mp hLeft _ hqTrace
  change (trace p 0 5).any (fun v => (trace q 0 5).contains v) = true at hMeet
  obtain ⟨v, hvp, hvq⟩ := List.any_eq_true.mp hMeet
  obtain ⟨i, hi⟩ := trace_vertex p v 5 0 hvp
  obtain ⟨j, hj⟩ := trace_vertex q v 5 0 (List.contains_iff_mem.mp hvq)
  exact disjoint i j (hi.trans hj.symm)
