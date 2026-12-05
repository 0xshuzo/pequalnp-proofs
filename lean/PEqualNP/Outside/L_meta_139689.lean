import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139689_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩], 7⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139689_aux

theorem PEqualNP.Outside.L_meta_139689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659022588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139689_aux.witness, PEqualNP.Outside.L_meta_139689_aux.basis, by decide, ?_⟩
  decide +kernel
