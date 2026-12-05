import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155350 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388575019466688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
