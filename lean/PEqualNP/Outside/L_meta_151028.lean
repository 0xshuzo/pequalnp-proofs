import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151028 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369839410708735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
