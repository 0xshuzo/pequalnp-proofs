import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170539

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18398612217764249600 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170539

theorem PEqualNP.Outside.L_meta_170539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398612217764249600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170539.witness, PEqualNP.Outside.L_meta_170539.witness_ok, by decide, PEqualNP.Outside.L_meta_170539.witness_eval⟩
