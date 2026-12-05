import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150029 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069549326336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [5, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
