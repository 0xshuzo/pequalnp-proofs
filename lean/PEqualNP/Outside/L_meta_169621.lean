import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169621 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336187724562312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
