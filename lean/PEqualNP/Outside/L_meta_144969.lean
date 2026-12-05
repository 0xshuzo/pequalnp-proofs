import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374385217763732992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
