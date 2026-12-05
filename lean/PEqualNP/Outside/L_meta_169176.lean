import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857535885056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
