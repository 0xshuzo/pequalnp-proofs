import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158619_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158619_aux

theorem PEqualNP.Outside.L_meta_158619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073704046507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158619_aux.witness, PEqualNP.Outside.L_meta_158619_aux.basis, by decide, ?_⟩
  decide +kernel
