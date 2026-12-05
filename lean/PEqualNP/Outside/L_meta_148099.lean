import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148099_aux

theorem PEqualNP.Outside.L_meta_148099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131856335277907421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148099_aux.witness, PEqualNP.Outside.L_meta_148099_aux.basis, by decide, ?_⟩
  decide +kernel
