import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589756395519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
