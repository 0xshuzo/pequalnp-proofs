import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166511

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (13871228141701202048 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166511

theorem PEqualNP.Outside.L_meta_166511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871228141701202048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_166511.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166511.witness],
    by decide,
    PEqualNP.Outside.L_meta_166511.witness_eval⟩
