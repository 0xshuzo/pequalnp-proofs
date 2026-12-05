import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24457 : (
  ∀ (n t : ℕ), 0 < t → ∀ (adj : Fin n → Fin n → Bool)
      (f : Fin n → Finset (Fin (3 * t))), (∀ v, (f v).card = t) →
      (∀ u v, adj u v = true → Disjoint (f u) (f v)) → ∀ (w : Fin n → ℕ),
      ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧ ∑ v, w v ≤ 3 * ∑ v ∈ I, w v
  ) := by
  classical
  intro n t ht adj f hcard hdisj w

  let S : Fin (3 * t) → ℕ := fun c => ∑ v ∈ Finset.univ.filter (fun v => c ∈ f v), w v
  have key : ∑ c, S c = t * ∑ v, w v := by
    simp only [S, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hcard v]
  have hne : (Finset.univ : Finset (Fin (3 * t))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ S hne
  refine ⟨Finset.univ.filter (fun v => c ∈ f v), ?_, ?_⟩
  · intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    cases h : adj u v
    · rfl
    · exact absurd (Finset.disjoint_left.mp (hdisj u v h) hu) (not_not.mpr hv)
  · have hle : ∑ c', S c' ≤ ∑ _c' : Fin (3 * t), S c :=
      Finset.sum_le_sum fun c' _ => hc c' (Finset.mem_univ _)
    rw [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have : t * ∑ v, w v ≤ t * (3 * S c) := by
      calc t * ∑ v, w v ≤ 3 * t * S c := hle
        _ = t * (3 * S c) := by ring
    exact Nat.le_of_mul_le_mul_left this ht
