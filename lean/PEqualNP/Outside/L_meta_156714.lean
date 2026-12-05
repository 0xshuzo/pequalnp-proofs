import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156714_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (5787213827046133760 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156714_aux

theorem PEqualNP.Outside.L_meta_156714 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827046133760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_156714_aux.witness, PEqualNP.Outside.L_meta_156714_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_156714_aux.witness_eval⟩
