import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4967170146162372334 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [8, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
