import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159468_aux

theorem PEqualNP.Outside.L_meta_159468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3234644172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159468_aux.witness, PEqualNP.Outside.L_meta_159468_aux.basis, by decide, ?_⟩
  decide +kernel
