import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166929_aux

theorem PEqualNP.Outside.L_meta_166929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213829908790000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166929_aux.witness, PEqualNP.Outside.L_meta_166929_aux.basis, by decide, ?_⟩
  decide +kernel
