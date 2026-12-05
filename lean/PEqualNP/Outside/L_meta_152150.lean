import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152150_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152150_aux

theorem PEqualNP.Outside.L_meta_152150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641485433369587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152150_aux.witness, PEqualNP.Outside.L_meta_152150_aux.basis, by decide, ?_⟩
  decide +kernel
