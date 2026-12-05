import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149992 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557098926095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
