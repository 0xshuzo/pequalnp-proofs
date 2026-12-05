import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147071_aux

theorem PEqualNP.Outside.L_meta_147071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659353634913128204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_147071_aux.witness, PEqualNP.Outside.L_meta_147071_aux.basis, by decide, ?_⟩
  decide +kernel
