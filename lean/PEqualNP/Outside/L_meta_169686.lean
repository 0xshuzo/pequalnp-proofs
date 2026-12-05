import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169686 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390967928954880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
