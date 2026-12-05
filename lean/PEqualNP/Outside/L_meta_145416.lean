import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145416
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 8]⟩], 10⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (2863311016 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2863311016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_145416

theorem PEqualNP.Outside.L_meta_145416 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2863311016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  PEqualNP.Outside.L_meta_145416.main
