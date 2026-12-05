import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163915 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836383646390353920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
