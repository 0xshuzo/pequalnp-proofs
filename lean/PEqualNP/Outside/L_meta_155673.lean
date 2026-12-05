import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155673_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (1152641124863508735 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155673_aux

theorem PEqualNP.Outside.L_meta_155673 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152641124863508735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_155673_aux.witness, PEqualNP.Outside.L_meta_155673_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_155673_aux.witness_eval⟩
