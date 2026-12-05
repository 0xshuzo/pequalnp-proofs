import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165221

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18370463190795480576 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165221

theorem PEqualNP.Outside.L_meta_165221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370463190795480576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165221.witness, PEqualNP.Outside.L_meta_165221.witness_ok, by decide, PEqualNP.Outside.L_meta_165221.witness_eval⟩
