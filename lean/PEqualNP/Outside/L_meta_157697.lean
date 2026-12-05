import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157697_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [6, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (12659524727630113450 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157697_aux

theorem PEqualNP.Outside.L_meta_157697 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659524727630113450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_157697_aux.witness, PEqualNP.Outside.L_meta_157697_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_157697_aux.witness_eval⟩
