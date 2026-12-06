import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_683 : (∀ (q k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : Fin q → F),
  Fintype.card F < 2 * q →
  ∃ θ : F, q.choose k ≤ 2 * q * (Finset.univ.filter (fun K : Finset (Fin q) =>
      K.card = k ∧ (∑ i ∈ K, ∑ j ∈ K, if i < j then f i * f j else 0) = θ)).card) := by
  intro q k F _ _ _ f hF
  set g : Finset (Fin q) → F := fun K => ∑ i ∈ K, ∑ j ∈ K, if i < j then f i * f j else 0 with hg
  set S : Finset (Finset (Fin q)) := Finset.univ.filter (fun K => K.card = k) with hS
  have hScard : S.card = q.choose k := by
    have : S = Finset.powersetCard k (Finset.univ : Finset (Fin q)) := by
      ext K
      simp [hS, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_max_image (Finset.univ : Finset F)
    (fun θ => (S.filter (fun K => g K = θ)).card) ⟨0, Finset.mem_univ _⟩
  refine ⟨θ, ?_⟩
  have hfib : (Finset.univ.filter (fun K : Finset (Fin q) =>
      K.card = k ∧ (∑ i ∈ K, ∑ j ∈ K, if i < j then f i * f j else 0) = θ))
      = S.filter (fun K => g K = θ) := by
    rw [hS, Finset.filter_filter]
  rw [hfib]
  have hsum : S.card = ∑ b ∈ (Finset.univ : Finset F), (S.filter (fun K => g K = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  have hle : ∑ b ∈ (Finset.univ : Finset F), (S.filter (fun K => g K = b)).card
      ≤ ∑ _b ∈ (Finset.univ : Finset F), (S.filter (fun K => g K = θ)).card :=
    Finset.sum_le_sum (fun b hb => hθ b hb)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  calc q.choose k = S.card := hScard.symm
    _ ≤ Fintype.card F * (S.filter (fun K => g K = θ)).card := by rw [hsum]; exact hle
    _ ≤ 2 * q * (S.filter (fun K => g K = θ)).card := Nat.mul_le_mul_right _ hF.le
