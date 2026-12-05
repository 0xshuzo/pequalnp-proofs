import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144680_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144680_aux

theorem PEqualNP.Outside.L_meta_144680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598900613120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144680_aux.witness, PEqualNP.Outside.L_meta_144680_aux.basis, by decide, ?_⟩
  decide +kernel
