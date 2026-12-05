import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159150_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 8]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159150_aux

theorem PEqualNP.Outside.L_meta_159150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612318631804735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159150_aux.witness, PEqualNP.Outside.L_meta_159150_aux.basis, by decide, ?_⟩
  decide +kernel
