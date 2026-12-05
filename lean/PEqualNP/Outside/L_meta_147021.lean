import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147021_aux

theorem PEqualNP.Outside.L_meta_147021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424137771039500970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147021_aux.witness, PEqualNP.Outside.L_meta_147021_aux.basis, by decide, ?_⟩
  decide +kernel
