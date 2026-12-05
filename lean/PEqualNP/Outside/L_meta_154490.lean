import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154490 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149970086996475904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
