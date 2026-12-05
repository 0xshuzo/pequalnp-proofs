
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24570 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) (c : Fin n → Fin 3),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    (Finset.univ.filter fun y : Fin n => adj v y = true).card ≤ 2 →
    (∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y) →
    ∃ k : Fin 3, ∀ x y, adj x y = true →
      (if x = v then k else c x) ≠ (if y = v then k else c y)
  ) := by
  intro n adj v c hsym hloop hdeg hcol
  set N := Finset.univ.filter fun y : Fin n => adj v y = true with hN
  have hS : (N.image c).card < (Finset.univ : Finset (Fin 3)).card := by
    have := Finset.card_image_le (s := N) (f := c)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  have hnb : ∀ y, adj v y = true → c y ≠ k := by
    intro y hy hck
    apply hk
    rw [← hck]
    exact Finset.mem_image_of_mem c (by simp [hN, hy])
  refine ⟨k, fun x y hxy => ?_⟩
  by_cases hx : x = v
  · subst hx
    by_cases hy : y = x
    · subst hy; simp [hloop] at hxy
    · simp only [if_neg hy]
      exact fun h => hnb y hxy h.symm
  · by_cases hy : y = v
    · subst hy
      simp only [if_neg hx]
      exact hnb x (by rw [hsym]; exact hxy)
    · simp only [if_neg hx, if_neg hy]
      exact hcol x y hx hy hxy
