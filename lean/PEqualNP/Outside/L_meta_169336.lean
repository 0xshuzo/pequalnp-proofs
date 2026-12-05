import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 2]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169336_aux

theorem PEqualNP.Outside.L_meta_169336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362767398225441013 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169336_aux.witness, PEqualNP.Outside.L_meta_169336_aux.basis, by decide, ?_⟩
  decide +kernel
