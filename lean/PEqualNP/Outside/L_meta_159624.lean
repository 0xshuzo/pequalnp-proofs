import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159624_aux

theorem PEqualNP.Outside.L_meta_159624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328309112582195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159624_aux.witness, PEqualNP.Outside.L_meta_159624_aux.basis, by decide, ?_⟩
  decide +kernel
