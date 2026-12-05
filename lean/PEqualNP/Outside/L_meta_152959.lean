import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152959 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442769384176892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
