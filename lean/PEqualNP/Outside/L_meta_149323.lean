import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149323_aux

theorem PEqualNP.Outside.L_meta_149323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518824149660416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149323_aux.witness, PEqualNP.Outside.L_meta_149323_aux.basis, by decide, ?_⟩
  decide +kernel
