import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156431 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966996853915392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
