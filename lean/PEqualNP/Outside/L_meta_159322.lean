import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159322_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159322_aux

theorem PEqualNP.Outside.L_meta_159322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073135770828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159322_aux.witness, PEqualNP.Outside.L_meta_159322_aux.basis, by decide, ?_⟩
  decide +kernel
