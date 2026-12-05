import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157965 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601601679445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
