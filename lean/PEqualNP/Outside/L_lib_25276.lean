import PEqualNP.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators

namespace PEqualNP.Outside.L_lib_25276

private lemma main_proof :
    ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u, adj u u = false) → (∀ u v, u ≠ v → adj u v = true) →
      (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
        ∏ i ∈ Finset.range n, (k - i) := by
  intro n k adj hirr hcomp
  have hiff : ∀ c : Fin n → Fin k,
      (∀ u v, adj u v = true → c u ≠ c v) ↔ Function.Injective c := by
    intro c
    constructor
    · intro h u v hcu
      by_contra hne
      exact h u v (hcomp u v hne) hcu
    · intro hinj u v hadj hcu
      have heq : u = v := hinj hcu
      subst heq
      rw [hirr u] at hadj
      exact Bool.false_ne_true hadj
  have hcard : (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
      Fintype.card (Fin n ↪ Fin k) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨c, (hiff c).1 (Finset.mem_filter.1 hc).2⟩
        invFun := fun f => ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff f).2 f.injective⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_prod_range]

end PEqualNP.Outside.L_lib_25276

theorem PEqualNP.Outside.L_lib_25276 :
    ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u, adj u u = false) → (∀ u v, u ≠ v → adj u v = true) →
      (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
        ∏ i ∈ Finset.range n, (k - i) :=
  PEqualNP.Outside.L_lib_25276.main_proof
