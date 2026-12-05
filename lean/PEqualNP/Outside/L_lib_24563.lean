import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24563 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n), adj a b = true →
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card =
    6 * (Finset.univ.filter fun c : Fin n → Fin 3 =>
          (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = 0 ∧ c b = 1).card
  ) := by
  intro n adj a b hab
  classical
  have h6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  have hinj : ∀ σ σ' : Equiv.Perm (Fin 3), σ 0 = σ' 0 → σ 1 = σ' 1 → σ = σ' := by decide
  have hsur : ∀ x y : Fin 3, x ≠ y → ∃ σ : Equiv.Perm (Fin 3), σ 0 = x ∧ σ 1 = y := by decide
  rw [← h6, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => fun v => p.1 (p.2 v))
  · rintro ⟨σ, c⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v huv h
    exact hp.1 u v huv (σ.injective h)
  · rintro ⟨σ, c⟩ hp ⟨σ', c'⟩ hp' h
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp hp'
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2] at ha hb
    have hs : σ = σ' := hinj σ σ' ha hb
    subst hs
    simp only [Prod.mk.injEq, true_and]
    funext v
    exact σ.injective (congrFun h v)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨σ, h0, h1⟩ := hsur (c a) (c b) (hc a b hab)
    refine ⟨(σ, fun v => σ.symm (c v)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun u v huv h => hc u v huv (σ.symm.injective h), ?_, ?_⟩
      · rw [← h0]; simp
      · rw [← h1]; simp
    · funext v; simp
