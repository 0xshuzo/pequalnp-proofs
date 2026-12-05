import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149315

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17509998653828236032 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149315

theorem PEqualNP.Outside.L_meta_149315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17509998653828236032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_149315.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149315.witness],
    by decide,
    PEqualNP.Outside.L_meta_149315.witness_eval⟩
