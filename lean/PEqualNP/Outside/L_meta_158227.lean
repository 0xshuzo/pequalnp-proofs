import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158227

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (1383730981536792575 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158227

theorem PEqualNP.Outside.L_meta_158227 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1383730981536792575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_158227.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158227.witness],
    by decide,
    PEqualNP.Outside.L_meta_158227.witness_eval⟩
