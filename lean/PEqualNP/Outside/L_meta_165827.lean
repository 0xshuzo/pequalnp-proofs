import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165827

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (5574997 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165827

theorem PEqualNP.Outside.L_meta_165827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5574997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165827.witness, PEqualNP.Outside.L_meta_165827.witness_ok, by decide, PEqualNP.Outside.L_meta_165827.witness_eval⟩
