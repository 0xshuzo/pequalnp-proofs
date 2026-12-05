import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169880 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081145385528918015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
