import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151389_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (9838263503704489984 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151389_aux

theorem PEqualNP.Outside.L_meta_151389 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263503704489984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_151389_aux.witness, PEqualNP.Outside.L_meta_151389_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_151389_aux.witness_eval⟩
