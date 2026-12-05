import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145911 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437171579447016925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
