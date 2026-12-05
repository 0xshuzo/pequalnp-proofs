import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069498799361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
