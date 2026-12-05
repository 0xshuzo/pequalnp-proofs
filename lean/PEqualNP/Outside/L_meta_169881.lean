import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169881_aux

theorem PEqualNP.Outside.L_meta_169881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546752908346724863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169881_aux.witness, PEqualNP.Outside.L_meta_169881_aux.basis, by decide, ?_⟩
  decide +kernel
