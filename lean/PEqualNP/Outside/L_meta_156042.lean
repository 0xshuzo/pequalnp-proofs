import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1609588720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
