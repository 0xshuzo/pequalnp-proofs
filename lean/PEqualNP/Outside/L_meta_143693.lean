import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143693 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072266776575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
