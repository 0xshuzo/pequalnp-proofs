import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158943_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158943_aux

theorem PEqualNP.Outside.L_meta_158943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14250802118234801413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158943_aux.witness, PEqualNP.Outside.L_meta_158943_aux.basis, by decide, ?_⟩
  decide +kernel
