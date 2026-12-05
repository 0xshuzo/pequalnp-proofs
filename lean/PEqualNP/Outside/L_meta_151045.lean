import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151045_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17437937757178560512 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151045_aux

theorem PEqualNP.Outside.L_meta_151045 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17437937757178560512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_151045_aux.witness, PEqualNP.Outside.L_meta_151045_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_151045_aux.witness_eval⟩
