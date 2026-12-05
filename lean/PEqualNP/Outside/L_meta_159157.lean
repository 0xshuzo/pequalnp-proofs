import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [12, 0]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159157_aux

theorem PEqualNP.Outside.L_meta_159157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720586938190438560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159157_aux.witness, PEqualNP.Outside.L_meta_159157_aux.basis, by decide, ?_⟩
  decide +kernel
