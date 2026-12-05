import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142150
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩], 10⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (18446723097089277952 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723097089277952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_142150

theorem PEqualNP.Outside.L_meta_142150 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723097089277952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  PEqualNP.Outside.L_meta_142150.main
