import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726412804018127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 7]⟩,
      ⟨.or, [8, 4]⟩, ⟨.or, [9, 6]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
