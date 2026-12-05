import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159087 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556572617229380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 4]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
