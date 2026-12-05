import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801798561177760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
