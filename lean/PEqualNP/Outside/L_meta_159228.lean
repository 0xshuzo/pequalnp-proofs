import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159228

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (16069088665829179136 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159228

theorem PEqualNP.Outside.L_meta_159228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16069088665829179136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_159228.witness, PEqualNP.Outside.L_meta_159228.witness_ok, by decide, PEqualNP.Outside.L_meta_159228.witness_eval⟩
