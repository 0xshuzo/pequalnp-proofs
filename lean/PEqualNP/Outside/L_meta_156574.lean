import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156574_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (1056964608 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156574_aux

theorem PEqualNP.Outside.L_meta_156574 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1056964608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_156574_aux.witness, PEqualNP.Outside.L_meta_156574_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_156574_aux.witness_eval⟩
