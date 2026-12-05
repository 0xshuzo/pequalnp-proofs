import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165129

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14738029784005869568 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165129

theorem PEqualNP.Outside.L_meta_165129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738029784005869568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165129.witness, PEqualNP.Outside.L_meta_165129.witness_ok, by decide, PEqualNP.Outside.L_meta_165129.witness_eval⟩
