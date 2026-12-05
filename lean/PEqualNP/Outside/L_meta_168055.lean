import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168055_aux

theorem PEqualNP.Outside.L_meta_168055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641479386728584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168055_aux.witness, PEqualNP.Outside.L_meta_168055_aux.basis, by decide, ?_⟩
  decide +kernel
