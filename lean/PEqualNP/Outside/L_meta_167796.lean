import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14983458298549759983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
