import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003950915813375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
