import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156037

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (868929814499688447 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156037

theorem PEqualNP.Outside.L_meta_156037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868929814499688447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_156037.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156037.witness],
    by decide,
    PEqualNP.Outside.L_meta_156037.witness_eval⟩
