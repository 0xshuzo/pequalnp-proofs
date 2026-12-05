import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25265 :
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)),
    (∀ w, adj a w = false ∧ adj w a = false) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
    k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card := by
  intro n k adj a hiso
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Fin (n + 1) → Fin k => c a)
    (s := Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v, adj u v = true → c u ≠ c v)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [Finset.filter_filter]
  have key : ∀ j : Fin k, (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
      (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card =
      (Finset.univ.filter fun c : Fin n → Fin k =>
        ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card := by
    intro j
    symm
    apply Finset.card_bij (fun d _ => Fin.insertNth (α := fun _ => Fin k) a j d)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      refine ⟨?_, Fin.insertNth_apply_same _ _ _⟩
      intro x y hxy
      rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove a y with hy | ⟨v, hy⟩
      · rw [hx, (hiso y).1] at hxy
        exact absurd hxy (by decide)
      · rw [hx, (hiso y).1] at hxy
        exact absurd hxy (by decide)
      · rw [hy, (hiso x).2] at hxy
        exact absurd hxy (by decide)
      · rw [hx, hy] at hxy
        rw [hx, hy, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hd u v hxy
    · intro d1 _ d2 _ h
      funext u
      have := congrFun h (a.succAbove u)
      simp only [Fin.insertNth_apply_succAbove] at this
      exact this
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hcp, hca⟩ := hc
      refine ⟨fun u => c (a.succAbove u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro u v huv
        exact hcp _ _ huv
      · funext x
        rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩
        · rw [hx, Fin.insertNth_apply_same, hca]
        · rw [hx, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_congr rfl (fun j _ => key j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
