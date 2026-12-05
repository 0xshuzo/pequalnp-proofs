import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165464

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [12, 5]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (5859464590185725952 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165464

theorem PEqualNP.Outside.L_meta_165464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5859464590185725952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165464.witness, PEqualNP.Outside.L_meta_165464.witness_ok, by decide, PEqualNP.Outside.L_meta_165464.witness_eval⟩
