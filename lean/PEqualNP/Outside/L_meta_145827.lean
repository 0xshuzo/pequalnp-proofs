import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145827 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828652328550400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
