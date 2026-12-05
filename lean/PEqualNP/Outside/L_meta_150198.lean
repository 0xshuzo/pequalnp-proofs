import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150198_aux

theorem PEqualNP.Outside.L_meta_150198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020505578799104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_150198_aux.witness, PEqualNP.Outside.L_meta_150198_aux.basis, by decide, ?_⟩
  decide +kernel
