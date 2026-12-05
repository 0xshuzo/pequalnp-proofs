import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143369
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩], 9⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (12658122850304700330 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658122850304700330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_143369

theorem PEqualNP.Outside.L_meta_143369 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658122850304700330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  PEqualNP.Outside.L_meta_143369.main
