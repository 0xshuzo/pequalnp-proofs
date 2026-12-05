import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153367_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (56079387983820 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153367_aux

theorem PEqualNP.Outside.L_meta_153367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56079387983820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_153367_aux.witness, PEqualNP.Outside.L_meta_153367_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_153367_aux.witness_eval⟩
