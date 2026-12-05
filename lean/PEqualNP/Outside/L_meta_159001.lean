import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [12, 9]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159001_aux

theorem PEqualNP.Outside.L_meta_159001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611413923659251712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159001_aux.witness, PEqualNP.Outside.L_meta_159001_aux.basis, by decide, ?_⟩
  decide +kernel
