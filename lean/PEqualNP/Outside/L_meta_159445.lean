import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159445_aux

theorem PEqualNP.Outside.L_meta_159445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689330123044238131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159445_aux.witness, PEqualNP.Outside.L_meta_159445_aux.basis, by decide, ?_⟩
  decide +kernel
