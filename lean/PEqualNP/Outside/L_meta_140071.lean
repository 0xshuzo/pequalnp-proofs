import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140071_aux

theorem PEqualNP.Outside.L_meta_140071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403243335680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140071_aux.witness, PEqualNP.Outside.L_meta_140071_aux.basis, by decide, ?_⟩
  decide +kernel
