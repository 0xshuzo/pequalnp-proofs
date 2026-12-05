import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165065_aux

theorem PEqualNP.Outside.L_meta_165065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742974197976064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165065_aux.witness, PEqualNP.Outside.L_meta_165065_aux.basis, by decide, ?_⟩
  decide +kernel
