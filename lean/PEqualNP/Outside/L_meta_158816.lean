import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158816_aux

theorem PEqualNP.Outside.L_meta_158816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213829993656560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158816_aux.witness, PEqualNP.Outside.L_meta_158816_aux.basis, by decide, ?_⟩
  decide +kernel
