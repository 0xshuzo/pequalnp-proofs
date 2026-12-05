import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139393_aux

theorem PEqualNP.Outside.L_meta_139393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854666219471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139393_aux.witness, PEqualNP.Outside.L_meta_139393_aux.basis, by decide, ?_⟩
  decide +kernel
