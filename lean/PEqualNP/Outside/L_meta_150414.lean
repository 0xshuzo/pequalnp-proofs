import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150414

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (67555025218437280 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150414

theorem PEqualNP.Outside.L_meta_150414 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555025218437280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_150414.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150414.witness],
    by decide,
    PEqualNP.Outside.L_meta_150414.witness_eval⟩
