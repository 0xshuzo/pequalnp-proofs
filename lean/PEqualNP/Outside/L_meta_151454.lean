import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151454_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (14465787179659427840 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151454_aux

theorem PEqualNP.Outside.L_meta_151454 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465787179659427840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_151454_aux.witness, PEqualNP.Outside.L_meta_151454_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_151454_aux.witness_eval⟩
