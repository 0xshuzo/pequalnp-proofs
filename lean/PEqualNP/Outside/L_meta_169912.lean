import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578723590317804042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [12, 0]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
