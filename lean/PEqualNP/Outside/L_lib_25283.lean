import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25283 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (i j : Fin k), adj a b = true → i ≠ j →
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
    k * (k - 1) * (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i ∧ c b = j).card := by
  intro n k adj a b i j hab hij
  have hswap1 : ∀ p : Fin k, (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = p).card = (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i).card := by
    intro p
    apply Finset.card_bij (fun c _ => fun u => Equiv.swap p i (c u))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap p i).injective h), ?_⟩
      rw [hc.2, Equiv.swap_apply_left]
    · intro c1 _ c2 _ h
      funext u
      exact (Equiv.swap p i).injective (congrFun h u)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨fun u => Equiv.swap p i (c u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap p i).injective h), ?_⟩
        rw [hc.2, Equiv.swap_apply_right]
      · funext u
        simp [Equiv.swap_apply_self]
  have hswap2 : ∀ q : Fin k, q ≠ i →
      (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i ∧ c b = q).card = (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i ∧ c b = j).card := by
    intro q hqi
    apply Finset.card_bij (fun c _ => fun u => Equiv.swap q j (c u))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap q j).injective h), ?_, ?_⟩
      · rw [hc.2.1, Equiv.swap_apply_of_ne_of_ne (Ne.symm hqi) hij]
      · rw [hc.2.2, Equiv.swap_apply_left]
    · intro c1 _ c2 _ h
      funext u
      exact (Equiv.swap q j).injective (congrFun h u)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨fun u => Equiv.swap q j (c u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap q j).injective h), ?_, ?_⟩
        · rw [hc.2.1, Equiv.swap_apply_of_ne_of_ne (Ne.symm hqi) hij]
        · rw [hc.2.2, Equiv.swap_apply_right]
      · funext u
        simp [Equiv.swap_apply_self]
  have hzero : (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i ∧ c b = i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact hc.1 a b hab (hc.2.1.trans hc.2.2.symm)
  have htot : (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v)).card = k * (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin n → Fin k => c a)
      (s := Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hsum]
    simp only [Finset.filter_filter, hswap1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hfix : (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i).card = ∑ q : Fin k, (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i ∧ c b = q).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin n → Fin k => c b)
      (s := Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hsum]
    simp only [Finset.filter_filter, and_assoc]
  rw [htot, hfix, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, zero_add,
    Finset.sum_congr rfl (fun q hq => hswap2 q (Finset.ne_of_mem_erase hq))]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring
