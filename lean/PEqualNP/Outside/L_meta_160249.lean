import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160249 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014673391415459840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
