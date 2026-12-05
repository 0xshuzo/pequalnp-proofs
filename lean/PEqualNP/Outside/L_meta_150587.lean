import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150587

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (23925716623360000 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150587

theorem PEqualNP.Outside.L_meta_150587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925716623360000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_150587.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150587.witness],
    by decide,
    PEqualNP.Outside.L_meta_150587.witness_eval⟩
