import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149111_aux

theorem PEqualNP.Outside.L_meta_149111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57420899543875584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149111_aux.witness, PEqualNP.Outside.L_meta_149111_aux.basis, by decide, ?_⟩
  decide +kernel
