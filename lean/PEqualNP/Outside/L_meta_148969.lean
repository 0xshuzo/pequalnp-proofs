import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455651508224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
