import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165729_aux

theorem PEqualNP.Outside.L_meta_165729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727310196404416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165729_aux.witness, PEqualNP.Outside.L_meta_165729_aux.basis, by decide, ?_⟩
  decide +kernel
