import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149056_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149056_aux

theorem PEqualNP.Outside.L_meta_149056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555245785088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149056_aux.witness, PEqualNP.Outside.L_meta_149056_aux.basis, by decide, ?_⟩
  decide +kernel
