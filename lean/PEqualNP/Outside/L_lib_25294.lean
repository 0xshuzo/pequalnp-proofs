import Mathlib.Data.Fintype.Perm
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25294_aux

theorem main :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u, adj u u = false) →
      (Finset.univ.filter fun c : Fin n → Fin n =>
        (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin n, ∃ u, c u = x).card =
        Nat.factorial n := by
  intro n adj hirr
  have hcard :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        (Finset.univ.filter fun c : Fin n → Fin n =>
          (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin n, ∃ u, c u = x).card := by
    refine Finset.card_bij (fun (π : Equiv.Perm (Fin n)) _ => (π : Fin n → Fin n)) ?_ ?_ ?_
    · intro π _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro u v huv
        have hne : u ≠ v := fun h => by subst h; rw [hirr] at huv; cases huv
        exact π.injective.ne hne
      · intro x
        exact ⟨π.symm x, π.apply_symm_apply x⟩
    · intro π₁ _ π₂ _ h
      exact Equiv.ext (congrFun h)
    · intro c hc
      have hsurj : Function.Surjective c := (Finset.mem_filter.mp hc).2.2
      have hinj : Function.Injective c := Finite.injective_iff_surjective.mpr hsurj
      exact ⟨Equiv.ofBijective c ⟨hinj, hsurj⟩, Finset.mem_univ _, rfl⟩
  rw [← hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

end PEqualNP.Outside.L_lib_25294_aux

theorem PEqualNP.Outside.L_lib_25294 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u, adj u u = false) →
    (Finset.univ.filter fun c : Fin n → Fin n => (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin n, ∃ u, c u = x).card = Nat.factorial n
  ) :=
  PEqualNP.Outside.L_lib_25294_aux.main
