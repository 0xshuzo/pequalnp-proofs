import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361471121260566015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
