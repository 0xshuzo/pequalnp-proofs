import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073701752576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
