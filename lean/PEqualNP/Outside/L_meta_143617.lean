import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143617 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214579806719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
