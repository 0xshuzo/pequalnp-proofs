import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169183_aux

theorem PEqualNP.Outside.L_meta_169183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52692699764700091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169183_aux.witness, PEqualNP.Outside.L_meta_169183_aux.basis, by decide, ?_⟩
  decide +kernel
