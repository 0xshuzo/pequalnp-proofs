import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24456 : (
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop)
      (c : Fin n → Fin 3), (∀ x y, Adj x y → c x ≠ c y) →
      ∀ (w : Fin n → ℕ) (B : ℕ),
      (∀ (S : Finset (Fin n)) (g : Fin n → Bool),
        (∀ x ∈ S, ∀ y ∈ S, Adj x y → g x ≠ g y) → ∑ v ∈ S, w v ≤ B) →
      2 * ∑ v, w v ≤ 3 * B
  ) := by
  intro n Adj c hc w B hB

  have key : ∀ i j : Fin 3, i ≠ j →
      ∑ v ∈ Finset.univ.filter (fun v => c v = i ∨ c v = j), w v ≤ B := by
    intro i j hij
    apply hB _ (fun v => decide (c v = i))
    intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hne : c x ≠ c y := hc x y hxy
    by_cases hxi : c x = i
    · have hyj : c y = j := by
        rcases hy with h | h
        · exact absurd (hxi.trans h.symm) hne
        · exact h
      have hgx : decide (c x = i) = true := by simp [hxi]
      have hgy : decide (c y = i) = false := by simp [hyj, Ne.symm hij]
      simp [hgx, hgy]
    · have hxj : c x = j := by
        rcases hx with h | h
        · exact absurd h hxi
        · exact h
      have hyi : c y = i := by
        rcases hy with h | h
        · exact h
        · exact absurd (hxj.trans h.symm) hne
      have hgx : decide (c x = i) = false := by simp [hxj, Ne.symm hij]
      have hgy : decide (c y = i) = true := by simp [hyi]
      simp [hgx, hgy]
  have h01 := key 0 1 (by decide)
  have h02 := key 0 2 (by decide)
  have h12 := key 1 2 (by decide)

  have pt : ∀ v : Fin n,
      (if c v = 0 ∨ c v = 1 then w v else 0)
      + (if c v = 0 ∨ c v = 2 then w v else 0)
      + (if c v = 1 ∨ c v = 2 then w v else 0) = 2 * w v := by
    intro v
    have h3 : c v = 0 ∨ c v = 1 ∨ c v = 2 := by omega
    rcases h3 with h | h | h <;> simp [h] <;> omega
  have hsum : (∑ v ∈ Finset.univ.filter (fun v => c v = 0 ∨ c v = 1), w v)
      + (∑ v ∈ Finset.univ.filter (fun v => c v = 0 ∨ c v = 2), w v)
      + (∑ v ∈ Finset.univ.filter (fun v => c v = 1 ∨ c v = 2), w v)
      = 2 * ∑ v, w v := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => pt v)
  rw [← hsum]
  omega
