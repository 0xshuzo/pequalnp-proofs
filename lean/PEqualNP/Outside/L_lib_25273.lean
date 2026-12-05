import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25273 :
  ∀ (n k : ℕ) (S : Finset (Fin n → Fin k)) (j : Fin n),
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        (fun u : Fin n => c (Fin.castSucc u)) ∈ S ∧ c (Fin.last n) ≠ c (Fin.castSucc j)).card =
    (k - 1) * S.card := by
  intro n k S j
  have key : (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
      (fun u : Fin n => c (Fin.castSucc u)) ∈ S ∧ c (Fin.last n) ≠ c (Fin.castSucc j)).card =
      (S.sigma fun s => Finset.univ.filter fun x : Fin k => x ≠ s j).card := by
    apply Finset.card_bij (fun c _ => (⟨fun u => c (Fin.castSucc u), c (Fin.last n)⟩ :
      Σ _ : Fin n → Fin k, Fin k))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    · intro c1 _ c2 _ h
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : c1 (Fin.last n) = c2 (Fin.last n) := by simpa using h2
      funext i
      induction i using Fin.lastCases with
      | last => exact h2'
      | cast i => exact congrFun h1 i
    · rintro ⟨s, x⟩ hsx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hsx
      refine ⟨Fin.snoc (α := fun _ => Fin k) s x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc, Fin.snoc_last]
        exact hsx
      · simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [key, Finset.card_sigma]
  have hc : ∀ s : Fin n → Fin k, (Finset.univ.filter fun x : Fin k => x ≠ s j).card = k - 1 := by
    intro s
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun s _ => hc s), Finset.sum_const, smul_eq_mul, mul_comm]
