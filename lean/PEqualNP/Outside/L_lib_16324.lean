import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16324 : let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
let dotE : ZMod 3 → ZMod 3 → ℤ := fun a b => u1 a * u1 b + 3 * u2 a * u2 b;
(∀ a : ZMod 3, dotE a a = 4) ∧
(∀ a b : ZMod 3, a ≠ b → dotE a b = -2) ∧
(∀ a b : ZMod 3, dotE a b = 4 ↔ a = b) ∧
(u1 0 + u1 1 + u1 2 = 0 ∧ u2 0 + u2 1 + u2 2 = 0) ∧
(∀ d : ℤ, (d + 3) * (d + 3) - 16 * (d - 1) = (d - 5) * (d - 5)) ∧
(∀ d : ℤ, 2 ≤ d → d ≤ 14 → d * d < 16 * (d - 1)) ∧
(∀ d : ℤ, 15 ≤ d → 16 * (d - 1) < d * d) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro d
    ring
  · intro d lo hi
    interval_cases d <;> norm_num
  · intro d lo
    nlinarith [sq_nonneg (d-15)]
