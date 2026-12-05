import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156390

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18374967589576114090 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156390

theorem PEqualNP.Outside.L_meta_156390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967589576114090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_156390.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156390.witness],
    by decide,
    PEqualNP.Outside.L_meta_156390.witness_eval⟩
