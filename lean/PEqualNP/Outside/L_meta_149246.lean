import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149246_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18085324688790846202 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149246_aux

theorem PEqualNP.Outside.L_meta_149246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085324688790846202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_149246_aux.witness, PEqualNP.Outside.L_meta_149246_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_149246_aux.witness_eval⟩
