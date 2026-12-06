import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_725 : (∀ (v r : ℕ) (bits : List Bool),
  (∃ vs : List ℕ, vs.Nodup ∧ vs.length = r ∧ (∀ u ∈ vs, u < v) ∧
      ∀ u ∈ vs, ∀ z ∈ vs, u < z → bits.getD (z * (z - 1) / 2 + u) false = true) ↔
    ∃ S : Finset (Fin v), S.card = r ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → bits.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  intro v r bits
  constructor
  · rintro ⟨vs, hnodup, hlen, hlt, hpair⟩
    refine ⟨Finset.univ.filter (fun i : Fin v => (i : ℕ) ∈ vs), ?_, ?_⟩
    · have hmap : (Finset.univ.filter (fun i : Fin v => (i : ℕ) ∈ vs)).map Fin.valEmbedding = vs.toFinset := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
      rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup hnodup, hlen]
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hpair i hi j hj hij
  · rintro ⟨S, hcard, hpair⟩
    refine ⟨(S.map Fin.valEmbedding).toList, Finset.nodup_toList _, ?_, ?_, ?_⟩
    · rw [Finset.length_toList, Finset.card_map, hcard]
    · intro u hu
      rw [Finset.mem_toList, Finset.mem_map] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact i.isLt
    · intro u hu z hz huz
      rw [Finset.mem_toList, Finset.mem_map] at hu hz
      obtain ⟨i, hi, rfl⟩ := hu
      obtain ⟨j, hj, rfl⟩ := hz
      exact hpair i hi j hj huz
