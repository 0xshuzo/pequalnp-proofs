import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421990479003852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
