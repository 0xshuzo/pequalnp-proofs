import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156142_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (56294136353041 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156142_aux

theorem PEqualNP.Outside.L_meta_156142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294136353041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_156142_aux.witness, PEqualNP.Outside.L_meta_156142_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_156142_aux.witness_eval⟩
