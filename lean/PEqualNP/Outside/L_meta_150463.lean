import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150463_aux

theorem PEqualNP.Outside.L_meta_150463 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513689564446720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_150463_aux.witness, PEqualNP.Outside.L_meta_150463_aux.basis, by decide, ?_⟩
  decide +kernel
