import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169874 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215636787455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
