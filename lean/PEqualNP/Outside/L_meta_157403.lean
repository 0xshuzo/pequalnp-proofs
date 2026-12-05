import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157403 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131858539657240351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
