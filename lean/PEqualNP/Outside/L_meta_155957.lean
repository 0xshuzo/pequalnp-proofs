import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638524888252415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
