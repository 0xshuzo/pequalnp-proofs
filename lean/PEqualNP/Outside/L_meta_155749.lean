import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155749 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (84219157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
