import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165969_aux

theorem PEqualNP.Outside.L_meta_165969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897113563136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165969_aux.witness, PEqualNP.Outside.L_meta_165969_aux.basis, by decide, ?_⟩
  decide +kernel
