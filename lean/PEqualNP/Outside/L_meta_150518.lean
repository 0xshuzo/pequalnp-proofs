import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150518 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440832734120837034 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
