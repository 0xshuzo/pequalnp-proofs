import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062436906849402880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
