import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171338_aux

theorem PEqualNP.Outside.L_meta_171338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104861626556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171338_aux.witness, PEqualNP.Outside.L_meta_171338_aux.basis, by decide, ?_⟩
  decide +kernel
