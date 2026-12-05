import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (18446730879570018303 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730879570018303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_146681

theorem PEqualNP.Outside.L_meta_146681 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730879570018303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  PEqualNP.Outside.L_meta_146681.main
