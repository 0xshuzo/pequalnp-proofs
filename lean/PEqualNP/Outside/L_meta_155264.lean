import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844489354641408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
