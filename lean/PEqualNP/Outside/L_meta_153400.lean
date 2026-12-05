import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153400_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (9187166628624686943 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153400_aux

theorem PEqualNP.Outside.L_meta_153400 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187166628624686943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_153400_aux.witness, PEqualNP.Outside.L_meta_153400_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_153400_aux.witness_eval⟩
