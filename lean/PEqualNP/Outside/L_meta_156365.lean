import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029653338112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
