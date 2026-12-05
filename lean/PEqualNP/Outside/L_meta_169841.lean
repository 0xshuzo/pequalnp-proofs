import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169841 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097073487644680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
