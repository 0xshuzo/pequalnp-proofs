import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167887

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (9800019708416657408 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167887

theorem PEqualNP.Outside.L_meta_167887 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800019708416657408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_167887.witness, PEqualNP.Outside.L_meta_167887.witness_ok, by decide, PEqualNP.Outside.L_meta_167887.witness_eval⟩
