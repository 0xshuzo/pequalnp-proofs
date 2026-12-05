import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163882

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (730144440456 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_163882

theorem PEqualNP.Outside.L_meta_163882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730144440456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_163882.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163882.witness],
    by decide,
    PEqualNP.Outside.L_meta_163882.witness_eval⟩
