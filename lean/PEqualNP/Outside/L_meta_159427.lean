import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159427_aux

theorem PEqualNP.Outside.L_meta_159427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269790880767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159427_aux.witness, PEqualNP.Outside.L_meta_159427_aux.basis, by decide, ?_⟩
  decide +kernel
