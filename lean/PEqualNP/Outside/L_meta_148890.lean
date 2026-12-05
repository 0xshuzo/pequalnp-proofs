import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741865927931381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
