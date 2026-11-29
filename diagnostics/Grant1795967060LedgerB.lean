import Mathlib
import PEqualNP.Defs

namespace Sparse17162
open Finset

/-- A zero-slack eligible cover cannot pay even one excess edge. -/
theorem count {V : Type*} [DecidableEq V] (U T : Finset V) (inside outside deg : V → ℕ)
    (E : ℕ) (cap : ∀ v ∈ U, outside v + (if v ∈ T then 1 else 0) ≤ 2)
    (min : ∀ v ∈ T, inside v + 1 ≤ deg v)
    (degreeMass : (∑ v ∈ T, deg v) ≤ 2*T.card+2)
    (small : T.card ≤ 1 → (∑ v ∈ T, inside v) ≤ 2*T.card)
    (sub : T ⊆ U) (accounts : 2*E = (∑ v ∈ T, inside v) + 2*(∑ v ∈ U, outside v)) :
    E ≤ 2*U.card := by
  classical
  have flags : (∑ v ∈ U, (if v ∈ T then 1 else 0 : ℕ)) = T.card := by
    have sets : U.filter (fun v => v∈T) = T := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    simp only [Finset.sum_boole,sets,Nat.cast_id]
  have exits := Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib, flags] at exits
  simp only [Finset.sum_const, smul_eq_mul] at exits
  have introCost := Finset.sum_le_sum min
  rw [Finset.sum_add_distrib] at introCost
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at introCost
  by_cases h : T.card ≤ 1
  · have := small h
    omega
  · omega

theorem ambient {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (deg : V → ℕ)
    (low : ∀ v, 2 ≤ deg v) (sum : (∑ v,deg v) ≤ 2*Fintype.card V+2) :
    (∑ v∈T,deg v) ≤ 2*T.card+2 := by
  classical
  have other := Finset.sum_le_sum (s := Tᶜ) (f := fun _ => 2) (g := deg) (fun i _ => low i)
  simp only [Finset.sum_const, smul_eq_mul] at other
  have joined := Finset.sum_add_sum_compl T deg
  have cards := Finset.card_add_card_compl T
  omega

end Sparse17162
