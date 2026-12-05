import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147466
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (1152675209975635967 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152675209975635967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_147466

theorem PEqualNP.Outside.L_meta_147466 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152675209975635967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  PEqualNP.Outside.L_meta_147466.main
