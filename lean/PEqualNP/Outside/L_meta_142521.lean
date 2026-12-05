import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142521_aux

theorem PEqualNP.Outside.L_meta_142521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (63051356868444352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142521_aux.witness, PEqualNP.Outside.L_meta_142521_aux.basis, by decide, ?_⟩
  decide +kernel
