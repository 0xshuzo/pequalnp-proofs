import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68719476736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
