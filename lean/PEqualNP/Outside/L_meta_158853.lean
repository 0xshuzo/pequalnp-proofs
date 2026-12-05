import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158853_aux

theorem PEqualNP.Outside.L_meta_158853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403495784204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158853_aux.witness, PEqualNP.Outside.L_meta_158853_aux.basis, by decide, ?_⟩
  decide +kernel
