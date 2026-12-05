import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25264

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_25264

theorem PEqualNP.Outside.L_lib_25264 : (
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)),
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v).card =
    k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card
  ) := by
  intro n k adj a

  have key : ∀ c : Fin (n + 1) → Fin k, (∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) ↔
      (∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true →
        c (Fin.succAbove a u) ≠ c (Fin.succAbove a v)) := by
    intro c
    constructor
    · intro h u v huv
      exact h _ _ (Fin.succAbove_ne a u) (Fin.succAbove_ne a v) huv
    · intro h u v hu hv huv
      obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
      obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
      exact h u' v' huv

  set e := (Fin.insertNthEquiv (fun _ => Fin k) a).symm with he
  have he2 : ∀ c : Fin (n + 1) → Fin k, (e c).2 = fun j => c (Fin.succAbove a j) := fun c => rfl
  have hset : (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) =
      (Finset.univ ×ˢ (Finset.univ.filter fun c : Fin n → Fin k =>
        ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v)).map e.symm.toEmbedding := by
    ext c
    rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_product, Finset.mem_filter,
      he2, key]
    simp
  rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
