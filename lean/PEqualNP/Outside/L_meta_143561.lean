import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (732585536692857514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
