import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159339_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159339_aux

theorem PEqualNP.Outside.L_meta_159339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376563529973760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159339_aux.witness, PEqualNP.Outside.L_meta_159339_aux.basis, by decide, ?_⟩
  decide +kernel
