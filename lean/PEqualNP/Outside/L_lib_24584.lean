import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24584 : (
  ∀ (n k : ℕ) (adjA : Fin n → Fin n → Bool) (adjB : Fin k → Fin k → Bool) (u : Fin n) (v : Fin k),
    (∀ x y, adjA x y = adjA y x) → (∀ x, adjA x x = false) →
    (∀ x y, adjB x y = adjB y x) → (∀ x, adjB x x = false) →
    3 * (Finset.univ.filter fun p : (Fin n → Fin 3) × (Fin k → Fin 3) =>
        (∀ x y, adjA x y = true → p.1 x ≠ p.1 y) ∧ (∀ x y, adjB x y = true → p.2 x ≠ p.2 y) ∧
        p.1 u ≠ p.2 v).card =
    2 * ((Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, adjA x y = true → c x ≠ c y).card *
         (Finset.univ.filter fun c : Fin k → Fin 3 => ∀ x y, adjB x y = true → c x ≠ c y).card)
  ) := by
  intro n k adjA adjB u v _ _ _ _
  set PA := Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, adjA x y = true → c x ≠ c y with hPA
  set PB := Finset.univ.filter fun c : Fin k → Fin 3 => ∀ x y, adjB x y = true → c x ≠ c y with hPB
  have memA : ∀ c : Fin n → Fin 3, c ∈ PA ↔ ∀ x y, adjA x y = true → c x ≠ c y := by
    intro c; simp [hPA]
  have memB : ∀ d : Fin k → Fin 3, d ∈ PB ↔ ∀ x y, adjB x y = true → d x ≠ d y := by
    intro d; simp [hPB]

  have shift : ∀ y y' : Fin 3, (PB.filter fun d => d v = y).card = (PB.filter fun d => d v = y').card := by
    intro y y'
    apply Finset.card_nbij' (fun d x => d x + (y' - y)) (fun d x => d x + (y - y'))
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, memB] at hd ⊢
      refine ⟨fun x z hxz h => hd.1 x z hxz (add_right_cancel h), ?_⟩
      rw [hd.2]; abel
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, memB] at hd ⊢
      refine ⟨fun x z hxz h => hd.1 x z hxz (add_right_cancel h), ?_⟩
      rw [hd.2]; abel
    · intro d _; funext x; dsimp only; abel
    · intro d _; funext x; dsimp only; abel
  have m3 : ∀ x : Fin 3, 3 * (PB.filter fun d => ¬ d v = x).card = 2 * PB.card := by
    intro x
    have h1 := Finset.card_filter_add_card_filter_not (s := PB) (fun d => d v = x)
    have h2 : PB.card = ∑ y : Fin 3, (PB.filter fun d => d v = y).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun d : Fin k → Fin 3 => d v) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Fin.sum_univ_three] at h2
    have e0 := shift x 0
    have e1 := shift x 1
    have e2 := shift x 2
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := PA) (by
    rintro ⟨c', d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_coe.mpr ((memA c').mpr hp.1)), Finset.mul_sum]
  have rhs : 2 * (PA.card * PB.card) = ∑ c ∈ PA, 2 * PB.card := by
    rw [Finset.sum_const, smul_eq_mul]; ring
  rw [rhs]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← m3 (c u)]
  congr 1
  apply Finset.card_nbij' (fun p => p.2) (fun d => (c, d))
  · rintro ⟨c', d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨⟨_, hB, hne⟩, rfl⟩ := hp
    exact ⟨(memB d).mpr hB, fun h => hne h.symm⟩
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, memB] at hd ⊢
    exact ⟨⟨(memA c).mp hc, hd.1, fun h => hd.2 h.symm⟩, trivial⟩
  · rintro ⟨c', d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    simp [hp.2]
  · intro d _; rfl
