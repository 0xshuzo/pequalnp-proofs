import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169166

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14757171174202933248 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169166

theorem PEqualNP.Outside.L_meta_169166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757171174202933248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169166.witness, PEqualNP.Outside.L_meta_169166.witness_ok, by decide, PEqualNP.Outside.L_meta_169166.witness_eval⟩
