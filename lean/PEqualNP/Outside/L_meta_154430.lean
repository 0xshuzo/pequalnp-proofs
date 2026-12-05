import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154430 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635891175168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
