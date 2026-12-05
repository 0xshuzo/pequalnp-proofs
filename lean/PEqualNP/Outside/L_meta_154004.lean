import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154004_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (3690475590822343679 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154004_aux

theorem PEqualNP.Outside.L_meta_154004 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690475590822343679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_154004_aux.witness, PEqualNP.Outside.L_meta_154004_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_154004_aux.witness_eval⟩
