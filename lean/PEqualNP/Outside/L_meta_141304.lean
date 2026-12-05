import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141304 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336608631357418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
