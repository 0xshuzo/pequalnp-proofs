import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165105_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17361654722775223308 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165105_aux

theorem PEqualNP.Outside.L_meta_165105 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361654722775223308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_165105_aux.witness, PEqualNP.Outside.L_meta_165105_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_165105_aux.witness_eval⟩
