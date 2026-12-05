import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147464
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩], 11⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (3746770585607148031 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770585607148031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_147464

theorem PEqualNP.Outside.L_meta_147464 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770585607148031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  PEqualNP.Outside.L_meta_147464.main
