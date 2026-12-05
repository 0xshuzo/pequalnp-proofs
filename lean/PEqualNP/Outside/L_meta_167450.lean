import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814796927531770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
