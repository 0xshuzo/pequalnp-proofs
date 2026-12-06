import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

theorem PEqualNP.Outside.L_clb_678 : (
  ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))), l + g ≤ n →
    (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
    (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
    ∃ P Q : Finset (Finset (Fin n)),
      P = Finset.image (fun s : Finset (Fin n) => sᶜ) B ∧ Q = Finset.image (fun s : Finset (Fin n) => sᶜ) A ∧
      (∀ x ∈ P, x.card = n - l - g) ∧ (∀ y ∈ Q, y.card = n - l - g + g) ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x \ y).card ≠ 1) ∧
      ((P ×ˢ Q).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card =
        ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card
  ) := by
  intro n l g A B hle hA hB hdiff
  refine ⟨Finset.image (fun s : Finset (Fin n) => sᶜ) B,
          Finset.image (fun s : Finset (Fin n) => sᶜ) A,
          rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    have hbc : b.card = l + g := hB b hb
    rw [Finset.card_compl, Fintype.card_fin, hbc]
    omega
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hac : a.card = l := hA a ha
    rw [Finset.card_compl, Fintype.card_fin, hac]
    omega
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hsd : bᶜ \ aᶜ = a \ b := by
      ext u
      simp [and_comm]
    rw [hsd]
    exact hdiff a ha b hb
  · refine Finset.card_bij (fun p _ => (p.2ᶜ, p.1ᶜ)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hsub⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      rcases Finset.mem_image.mp hp1 with ⟨b, hb, hbeq⟩
      rcases Finset.mem_image.mp hp2 with ⟨a, ha, haeq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [← haeq, compl_compl]
        exact ha
      · rw [← hbeq, compl_compl]
        exact hb
      · intro u hu
        have h1 : u ∉ p.2 := by
          simpa using hu
        have h2 : u ∉ p.1 := fun h => h1 (hsub h)
        simpa using h2
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨x₁, y₁⟩
      rcases p₂ with ⟨x₂, y₂⟩
      simp only [Prod.mk.injEq] at heq
      have hx : x₁ = x₂ := by
        simpa [compl_compl] using congrArg Compl.compl heq.2
      have hy : y₁ = y₂ := by
        simpa [compl_compl] using congrArg Compl.compl heq.1
      rw [hx, hy]
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hmem, hsub⟩
      rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
      refine ⟨(q.2ᶜ, q.1ᶜ), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image.mpr ⟨q.2, hb, rfl⟩
        · exact Finset.mem_image.mpr ⟨q.1, ha, rfl⟩
        · intro u hu
          have h1 : u ∉ q.2 := by
            simpa using hu
          have h2 : u ∉ q.1 := fun h => h1 (hsub h)
          simpa using h2
      · simp [compl_compl]
