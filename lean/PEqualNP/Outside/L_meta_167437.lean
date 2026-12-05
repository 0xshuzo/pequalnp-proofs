import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167437

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446742978492891101 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167437

theorem PEqualNP.Outside.L_meta_167437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492891101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167437.witness, PEqualNP.Outside.L_meta_167437.witness_ok, by decide, PEqualNP.Outside.L_meta_167437.witness_eval⟩
