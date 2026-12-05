import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160080 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152656930594819935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
