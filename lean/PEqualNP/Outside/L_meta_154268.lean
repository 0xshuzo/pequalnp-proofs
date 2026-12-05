import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154268_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [8, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (13892690059998314496 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154268_aux

theorem PEqualNP.Outside.L_meta_154268 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13892690059998314496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_154268_aux.witness, PEqualNP.Outside.L_meta_154268_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_154268_aux.witness_eval⟩
