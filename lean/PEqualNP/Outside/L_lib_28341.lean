import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28341

def edges : List (List ℕ) :=
  [[5, 6], [9, 10], [11, 12], [13, 14], [0, 17], [1, 6, 7], [2, 7, 8],
    [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4],
    [4, 14, 15], [0, 15, 16], [0, 4, 16], [0, 4], [0, 1]]

def cut : Fin 10 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3], ![0, 2, 4],
    ![0, 3, 4], ![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]]

def height : Fin 10 → Fin 18 → ℕ :=
  ![![0, 0, 0, 6, 1, 3, 2, 1, 0, 8, 7, 8, 7, 5, 4, 3, 2, 0],
    ![0, 0, 4, 0, 1, 8, 7, 6, 5, 6, 5, 3, 2, 5, 4, 3, 2, 0],
    ![0, 0, 7, 4, 0, 11, 10, 9, 8, 9, 8, 6, 5, 3, 2, 1, 0, 0],
    ![0, 2, 0, 0, 4, 6, 5, 4, 3, 1, 0, 6, 5, 8, 7, 6, 5, 3],
    ![0, 7, 0, 4, 0, 11, 10, 9, 8, 6, 5, 6, 5, 3, 2, 1, 0, 8],
    ![0, 5, 2, 0, 0, 9, 8, 7, 6, 4, 3, 1, 0, 3, 2, 1, 0, 6],
    ![4, 0, 0, 0, 6, 3, 2, 1, 0, 1, 0, 8, 7, 10, 9, 8, 7, 5],
    ![4, 0, 0, 9, 0, 3, 2, 1, 0, 11, 10, 11, 10, 8, 7, 6, 5, 5],
    ![7, 0, 2, 0, 0, 6, 5, 4, 3, 4, 3, 1, 0, 11, 10, 9, 8, 8],
    ![7, 2, 0, 0, 0, 6, 5, 4, 3, 1, 0, 1, 0, 11, 10, 9, 8, 8]]

theorem vertex_bound {source target : ℕ}
    (step : target ∈ edges.getD source []) : source < 18 := by
  by_contra outside
  have bound : edges.length ≤ source := by
    simpa [edges] using (Nat.le_of_not_gt outside)
  have empty := List.getD_eq_default edges ([] : List ℕ) bound
  rw [empty] at step
  exact List.not_mem_nil step

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rank_step : ∀ (index : Fin 10) (source target : Fin 18),
    target.val ∈ edges.getD source.val [] →
    (∀ position : Fin 3, source.val ≠ (cut index position).val) →
    (∀ position : Fin 3, target.val ≠ (cut index position).val) →
    height index target < height index source := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem monochromatic : ∀ coloring : Fin 5 → Bool,
    (∃ index : Fin 10, ∀ position : Fin 3, coloring (cut index position) = true) ∨
    (∃ index : Fin 10, ∀ position : Fin 3, coloring (cut index position) = false) := by
  decide +kernel

theorem hits_cut (walk : ℕ → ℕ)
    (steps : ∀ index : ℕ, walk (index + 1) ∈ edges.getD (walk index) [])
    (index : Fin 10) :
    ∃ time : ℕ, ∃ position : Fin 3, walk time = (cut index position).val := by
  by_contra avoids
  have avoid : ∀ time : ℕ, ∀ position : Fin 3,
      walk time ≠ (cut index position).val := by
    simpa only [not_exists] using avoids
  have bound : ∀ time : ℕ, walk time < 18 := fun time => vertex_bound (steps time)
  let rank : ℕ → ℕ := fun time => height index ⟨walk time, bound time⟩
  have decreases : ∀ time : ℕ, rank (time + 1) < rank time := by
    intro time
    exact rank_step index ⟨walk time, bound time⟩
      ⟨walk (time + 1), bound (time + 1)⟩ (steps time) (avoid time) (avoid (time + 1))
  have total : ∀ time : ℕ, rank time + time ≤ rank 0 := by
    intro time
    induction time with
    | zero => omega
    | succ time previous =>
      have decrease := decreases time
      omega
  have impossible := total (rank 0 + 1)
  omega

end PEqualNP.Outside.L_lib_28341

theorem PEqualNP.Outside.L_lib_28341 : (let N : List (List ℕ) := [[5, 6], [9, 10], [11, 12], [13, 14], [0, 17], [1, 6, 7], [2, 7, 8], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [4, 14, 15], [0, 15, 16], [0, 4, 16], [0, 4], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  classical
  dsimp only
  intro walks
  obtain ⟨p, q, _, _, steps, disjoint⟩ := walks
  let coloring : Fin 5 → Bool := fun vertex => decide (∃ time : ℕ, p time = vertex.val)
  rcases L_lib_28341.monochromatic coloring with ⟨index, colored⟩ | ⟨index, colored⟩
  · obtain ⟨time, position, visit⟩ :=
      L_lib_28341.hits_cut q (fun time => (steps time).2) index
    obtain ⟨other, same⟩ := of_decide_eq_true (colored position)
    exact disjoint other time (same.trans visit.symm)
  · obtain ⟨time, position, visit⟩ :=
      L_lib_28341.hits_cut p (fun time => (steps time).1) index
    exact (of_decide_eq_false (colored position)) ⟨time, visit⟩
