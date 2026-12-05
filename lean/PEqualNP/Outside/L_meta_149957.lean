import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149957_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18443741673957971285 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149957_aux

theorem PEqualNP.Outside.L_meta_149957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443741673957971285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_149957_aux.witness, PEqualNP.Outside.L_meta_149957_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_149957_aux.witness_eval⟩
