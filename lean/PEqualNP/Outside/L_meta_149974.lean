import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149974_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [0, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446744073692445434 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149974_aux

theorem PEqualNP.Outside.L_meta_149974 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692445434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_149974_aux.witness, PEqualNP.Outside.L_meta_149974_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_149974_aux.witness_eval⟩
