import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169899

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (16560332787663 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169899

theorem PEqualNP.Outside.L_meta_169899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16560332787663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169899.witness, PEqualNP.Outside.L_meta_169899.witness_ok, by decide, PEqualNP.Outside.L_meta_169899.witness_eval⟩
