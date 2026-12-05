import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162900

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (4557430892032622592 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_162900

theorem PEqualNP.Outside.L_meta_162900 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430892032622592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_162900.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_162900.witness],
    by decide,
    PEqualNP.Outside.L_meta_162900.witness_eval⟩
