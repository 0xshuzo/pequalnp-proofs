import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_lib_26440

private def repeatCycle (cycle : List ℕ) (i : ℕ) : ℕ := cycle.getD (i % cycle.length) 0

private theorem all_steps (N : List (List ℕ)) (cycle : List ℕ) (hlen : 0 < cycle.length)
    (hstep : ∀ i : Fin cycle.length,
      repeatCycle cycle (i.val + 1) ∈ N.getD (repeatCycle cycle i.val) []) (i : ℕ) :
    repeatCycle cycle (i + 1) ∈ N.getD (repeatCycle cycle i) [] := by
  have hr := hstep ⟨i % cycle.length, Nat.mod_lt _ hlen⟩
  simpa only [repeatCycle, Fin.val_mk, Nat.mod_add_mod, Nat.mod_mod] using hr

end PEqualNP.Outside.L_lib_26440

open PEqualNP.Outside.L_lib_26440 in

theorem PEqualNP.Outside.L_lib_26440 : (let N : List (List ℕ) := [[1, 5, 7], [2, 7], [3, 8], [4, 9], [0, 10], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  refine ⟨repeatCycle [0, 7, 3, 9], repeatCycle [2, 8, 4, 10, 1], rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨all_steps _ _ (by decide) (by decide +kernel) i,
      all_steps _ _ (by decide) (by decide +kernel) i⟩
  · intro i j
    have h : ∀ (a : Fin 4) (b : Fin 5),
        repeatCycle [0, 7, 3, 9] a.val ≠ repeatCycle [2, 8, 4, 10, 1] b.val := by
      decide +kernel
    have hres := h ⟨i % 4, Nat.mod_lt _ (by decide)⟩ ⟨j % 5, Nat.mod_lt _ (by decide)⟩
    simpa only [repeatCycle, Fin.val_mk, List.length_cons, List.length_nil, Nat.mod_mod] using hres
