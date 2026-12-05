import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25270 :
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)) (j : Fin (k + 1)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ w, w ≠ a → adj a w = true) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card =
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card := by
  intro n k adj a j hsym hirr hall
  symm
  apply Finset.card_bij (fun d _ => Fin.insertNth a j (fun u => j.succAbove (d u)))
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨?_, Fin.insertNth_apply_same _ _ _⟩
    intro x y hxy
    rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove a y with hy | ⟨v, hy⟩
    · rw [hx, hy, hirr] at hxy
      exact absurd hxy (by decide)
    · rw [hx, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact (Fin.succAbove_ne j (d v)).symm
    · rw [hx, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact Fin.succAbove_ne j (d u)
    · rw [hx, hy] at hxy
      rw [hx, hy, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      intro h
      exact hd u v hxy (Fin.succAbove_right_injective h)
  · intro d1 _ d2 _ h
    funext u
    have := congrFun h (a.succAbove u)
    simp only [Fin.insertNth_apply_succAbove] at this
    exact Fin.succAbove_right_injective this
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hcp, hca⟩ := hc
    have hne : ∀ u, c (a.succAbove u) ≠ j := by
      intro u h
      have hadj : adj a (a.succAbove u) = true := hall _ (Fin.succAbove_ne a u)
      exact hcp a (a.succAbove u) hadj (hca.trans h.symm)
    choose d hd using fun u => Fin.exists_succAbove_eq (hne u)
    refine ⟨d, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv h
      have := hcp _ _ huv
      rw [← hd u, ← hd v, h] at this
      exact this rfl
    · funext x
      rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩
      · rw [hx, Fin.insertNth_apply_same, hca]
      · rw [hx, Fin.insertNth_apply_succAbove, hd u]
