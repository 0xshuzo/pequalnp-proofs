import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146463
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩], 11⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (18422814306932030464 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422814306932030464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_146463

theorem PEqualNP.Outside.L_meta_146463 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422814306932030464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  PEqualNP.Outside.L_meta_146463.main
