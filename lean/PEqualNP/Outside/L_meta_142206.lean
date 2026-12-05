import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142206
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (8608480567731648383 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567731648383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_142206

theorem PEqualNP.Outside.L_meta_142206 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567731648383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  PEqualNP.Outside.L_meta_142206.main
