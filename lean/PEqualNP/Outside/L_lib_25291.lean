import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25291_aux

def A (n : ℕ) (adj : Fin n → Fin n → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin n → Fin j =>
    (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x).card

theorem fiber (n k : ℕ) (adj : Fin n → Fin n → Bool) (T : Finset (Fin k)) :
    ((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).filter
      (fun c => Finset.univ.image c = T)).card = A n adj T.card := by
  unfold A
  symm
  let e : Fin T.card ≃ T := T.equivFin.symm
  apply Finset.card_bij (fun c' _ => fun u => ((e (c' u)) : Fin k))
  · intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
    obtain ⟨hp, hs⟩ := hc'
    refine ⟨fun u v huv h => hp u v huv (e.injective (Subtype.ext h)), ?_⟩
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact (e (c' u)).2
    · intro ha
      obtain ⟨u, hu⟩ := hs (e.symm ⟨a, ha⟩)
      exact ⟨u, by rw [hu, Equiv.apply_symm_apply]⟩
  · intro c1 _ c2 _ h
    funext u
    have := congrFun h u
    exact e.injective (Subtype.ext this)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hp, him⟩ := hc
    have hmem : ∀ u, c u ∈ T := fun u => by
      rw [← him]
      exact Finset.mem_image_of_mem c (Finset.mem_univ u)
    refine ⟨fun u => e.symm ⟨c u, hmem u⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun u v huv h => hp u v huv ?_, fun x => ?_⟩
      · have := congrArg (fun y => ((e y) : Fin k)) h
        simpa using this
      · have hx : ((e x) : Fin k) ∈ Finset.univ.image c := by
          rw [him]
          exact (e x).2
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hx
        refine ⟨u, ?_⟩
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext hu
    · funext u
      simp

theorem A_zero (n : ℕ) (adj : Fin n → Fin n → Bool) (j : ℕ) (hj : n < j) : A n adj j = 0 := by
  unfold A
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨-, hs⟩
  have := Fintype.card_le_of_surjective c hs
  simp only [Fintype.card_fin] at this
  omega

end PEqualNP.Outside.L_lib_25291_aux

theorem PEqualNP.Outside.L_lib_25291 :
    ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
      (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
      ∑ j ∈ Finset.range (n + 1), Nat.choose k j *
        (Finset.univ.filter fun c : Fin n → Fin j => (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x).card := by
  intro n k adj
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => Finset.univ.image c)
    (t := (Finset.univ : Finset (Fin k)).powerset) (fun c _ => by simp)]
  rw [Finset.sum_congr rfl (fun T _ => PEqualNP.Outside.L_lib_25291_aux.fiber n k adj T)]
  rw [Finset.sum_powerset_apply_card (fun j => PEqualNP.Outside.L_lib_25291_aux.A n adj j)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, (k < j ∨ n < j) → Nat.choose k j * PEqualNP.Outside.L_lib_25291_aux.A n adj j = 0 := by
    rintro j (h | h)
    · rw [Nat.choose_eq_zero_of_lt h, Nat.zero_mul]
    · rw [PEqualNP.Outside.L_lib_25291_aux.A_zero n adj j h, Nat.mul_zero]
  have e1 : ∑ j ∈ Finset.range (k + 1), Nat.choose k j * PEqualNP.Outside.L_lib_25291_aux.A n adj j =
      ∑ j ∈ Finset.range (n + k + 1), Nat.choose k j * PEqualNP.Outside.L_lib_25291_aux.A n adj j :=
    Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      (fun x hx hx' => hz x (Or.inl (by simp only [Finset.mem_range] at hx hx'; omega)))
  have e2 : ∑ j ∈ Finset.range (n + 1), Nat.choose k j * PEqualNP.Outside.L_lib_25291_aux.A n adj j =
      ∑ j ∈ Finset.range (n + k + 1), Nat.choose k j * PEqualNP.Outside.L_lib_25291_aux.A n adj j :=
    Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      (fun x hx hx' => hz x (Or.inr (by simp only [Finset.mem_range] at hx hx'; omega)))
  rw [e1, ← e2]
  rfl
