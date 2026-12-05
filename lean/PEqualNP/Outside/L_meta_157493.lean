import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157493_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157493_aux

theorem PEqualNP.Outside.L_meta_157493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868031521592442879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157493_aux.witness, PEqualNP.Outside.L_meta_157493_aux.basis, by decide, ?_⟩
  decide +kernel
