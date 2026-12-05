import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149983

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297829382473034667 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149983

theorem PEqualNP.Outside.L_meta_149983 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473034667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_149983.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149983.witness],
    by decide,
    PEqualNP.Outside.L_meta_149983.witness_eval⟩
