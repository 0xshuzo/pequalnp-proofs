import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167870 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828653754679040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
