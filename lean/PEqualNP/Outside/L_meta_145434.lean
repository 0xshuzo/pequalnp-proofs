import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145434
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (1085102592571154207 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571154207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_145434

theorem PEqualNP.Outside.L_meta_145434 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571154207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  PEqualNP.Outside.L_meta_145434.main
