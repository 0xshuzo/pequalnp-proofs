import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142251
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 4]⟩], 9⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (14699749186019000320 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749186019000320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_142251

theorem PEqualNP.Outside.L_meta_142251 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749186019000320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  PEqualNP.Outside.L_meta_142251.main
