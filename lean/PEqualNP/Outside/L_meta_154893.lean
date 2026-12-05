import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154893_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [6, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (6196953084409610495 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154893_aux

theorem PEqualNP.Outside.L_meta_154893 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196953084409610495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_154893_aux.witness, PEqualNP.Outside.L_meta_154893_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_154893_aux.witness_eval⟩
