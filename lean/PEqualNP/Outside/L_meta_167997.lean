import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167997

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (281470681805297 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167997

theorem PEqualNP.Outside.L_meta_167997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681805297 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167997.witness, PEqualNP.Outside.L_meta_167997.witness_ok, by decide, PEqualNP.Outside.L_meta_167997.witness_eval⟩
