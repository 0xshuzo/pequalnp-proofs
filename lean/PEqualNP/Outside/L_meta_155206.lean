import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155206 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731931837001968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 2]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
