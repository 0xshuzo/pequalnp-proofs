import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_lib_26778_aux

private def neighbors : List (List ℕ) :=
  [[2, 4], [2, 3], [4, 5, 6], [0, 5], [1, 5], [0, 1, 2, 6], [3, 4, 5]]

private def survives (allowed : Fin 7 → Bool) : ℕ → Fin 7 → Bool
  | 0, v => allowed v
  | n + 1, v =>
    allowed v && (neighbors.getD v.val []).any fun w =>
      if hw : w < 7 then survives allowed n ⟨w, hw⟩ else false

private theorem walk_bound (walk : ℕ → ℕ)
    (step : ∀ i, walk (i + 1) ∈ neighbors.getD (walk i) []) (i : ℕ) :
    walk i < 7 := by
  by_contra h
  have hlen : neighbors.length ≤ walk i := Nat.le_of_not_gt h
  have hn := List.getD_eq_default neighbors [] hlen
  simpa only [hn, List.not_mem_nil] using step i

private theorem walk_survives (walk : ℕ → ℕ)
    (step : ∀ i, walk (i + 1) ∈ neighbors.getD (walk i) [])
    (allowed : Fin 7 → Bool)
    (inside : ∀ i, allowed ⟨walk i, walk_bound walk step i⟩ = true) :
    ∀ n i, survives allowed n ⟨walk i, walk_bound walk step i⟩ = true := by
  intro n
  induction n with
  | zero => exact inside
  | succ n ih =>
    intro i
    apply Bool.and_eq_true_iff.mpr
    refine ⟨inside i, List.any_eq_true.mpr ⟨walk (i + 1), step i, ?_⟩⟩
    rw [dite_eq_left (walk_bound walk step (i + 1))]
    exact ih (i + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem bounded_walks_meet :
    ∀ allowed : Fin 7 → Bool,
      ¬ (survives allowed 4 0 = true ∧ survives (fun v => !allowed v) 4 1 = true) := by
  decide

end PEqualNP.Outside.L_lib_26778_aux

open PEqualNP.Outside.L_lib_26778_aux

theorem PEqualNP.Outside.L_lib_26778 :
  let N : List (List ℕ) := [[2, 4], [2, 3], [4, 5, 6], [0, 5], [1, 5], [0, 1, 2, 6], [3, 4, 5]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  classical
  change ¬ ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ neighbors.getD (p i) [] ∧ q (i + 1) ∈ neighbors.getD (q i) []) ∧
    (∀ i j, p i ≠ q j)
  rintro ⟨p, q, hp0, hq0, steps, disjoint⟩
  have hp (i : ℕ) := (steps i).1
  have hq (i : ℕ) := (steps i).2
  let allowed : Fin 7 → Bool := fun v => if ∃ i, p i = v.val then true else false
  have hpAllowed (i : ℕ) : allowed ⟨p i, walk_bound p hp i⟩ = true := by
    simp [allowed, show ∃ j, p j = p i from ⟨i, rfl⟩]
  have hqAllowed (i : ℕ) : (!allowed ⟨q i, walk_bound q hq i⟩) = true := by
    have hnot : ¬ ∃ j, p j = q i := fun ⟨j, h⟩ => disjoint j i h
    simp [allowed, hnot]
  have hP := walk_survives p hp allowed hpAllowed 4 0
  have hQ := walk_survives q hq (fun v => !allowed v) hqAllowed 4 0
  have he0 : (⟨p 0, walk_bound p hp 0⟩ : Fin 7) = 0 := Fin.ext hp0
  have he2 : (⟨q 0, walk_bound q hq 0⟩ : Fin 7) = 1 := Fin.ext hq0
  rw [he0] at hP
  rw [he2] at hQ
  exact bounded_walks_meet allowed ⟨hP, hQ⟩
