import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152857 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738964988927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
