import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24681 : (∀ (n t a b v : ℕ), 1 ≤ a → 1 ≤ b → a ≠ b → v < n → PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b = PEqualNP.UniformTemplate.dig n t b) := by
  intro n t a b v ha hb hab hv
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hn : 0 < n := by omega
  simp only [PEqualNP.UniformTemplate.dig, PEqualNP.UniformTemplate.setDig, Nat.add_sub_cancel]
  have hab' : a ≠ b := by omega
  rcases Nat.lt_or_gt_of_ne hab' with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, b = a + 1 + j := ⟨b - a - 1, by omega⟩
    have hq : n ^ (a + 1 + j) = n ^ a * (n * n ^ j) := by ring
    rw [hq]
    have hp : 0 < n ^ a := by positivity
    generalize n ^ a = p at hp ⊢
    generalize n ^ j = c2
    have H : ∀ w r, r < p → (p * w + r) / (p * (n * c2)) % n = (w / n / c2) % n := by
      intro w r hr
      rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero,
        ← Nat.div_div_eq_div_mul]
    have hs := Nat.div_add_mod t p
    have hu := Nat.div_add_mod (t / p) n
    have hr := Nat.mod_lt t hp
    have key : ∀ (u d r : ℕ), p * (n * u + d) + r - d * p + v * p = p * (n * u + v) + r := by
      intro u d r
      have : p * (n * u + d) + r = (p * (n * u) + r) + d * p := by ring
      rw [this, Nat.add_sub_cancel]
      ring
    have ht : p * (n * (t / p / n) + t / p % n) + t % p = t := by rw [hu]; exact hs
    have e1 := key (t / p / n) (t / p % n) (t % p)
    rw [ht] at e1
    have e2 : t / (p * (n * c2)) % n = ((n * (t / p / n) + t / p % n) / n / c2) % n := by
      rw [← H (n * (t / p / n) + t / p % n) (t % p) hr, ht]
    rw [e1, H _ _ hr, e2]
    rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hv,
      Nat.div_eq_of_lt (Nat.mod_lt _ hn)]
  · obtain ⟨j, rfl⟩ : ∃ j, a = b + 1 + j := ⟨a - b - 1, by omega⟩
    have hq : n ^ (b + 1 + j) = n ^ b * (n * n ^ j) := by ring
    rw [hq]
    have hp : 0 < n ^ b := by positivity
    generalize n ^ b = q at hp ⊢
    generalize n ^ j = c3
    rw [← Nat.div_div_eq_div_mul t q (n * c3)]
    obtain ⟨s, hsdef⟩ : ∃ s, s = t / q := ⟨_, rfl⟩
    have hs : q * s + t % q = t := by rw [hsdef]; exact Nat.div_add_mod t q
    rw [← hsdef]
    have hr := Nat.mod_lt t hp
    generalize t % q = r at hs hr
    have ht : t = q * s + r := hs.symm
    clear hsdef hs
    subst ht
    have hd1 := Nat.div_add_mod s (n * c3)
    have hd2 := Nat.div_add_mod (s / (n * c3)) n
    generalize s % (n * c3) = e at hd1
    generalize s / (n * c3) = x at hd1 hd2 ⊢
    generalize x / n = u at hd2
    generalize x % n = d at hd2 ⊢
    subst hd2
    subst hd1
    have e1 : q * (n * c3 * (n * u + d) + e) + r - d * (q * (n * c3)) + v * (q * (n * c3))
        = q * (n * (c3 * (n * u) + c3 * v) + e) + r := by
      have : q * (n * c3 * (n * u + d) + e) + r
          = (q * (n * (c3 * (n * u)) + e) + r) + d * (q * (n * c3)) := by ring
      rw [this, Nat.add_sub_cancel]
      ring
    rw [e1, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
    have e3 : n * c3 * (n * u + d) = n * (c3 * (n * u + d)) := by ring
    rw [e3, Nat.mul_add_mod, Nat.mul_add_mod]
