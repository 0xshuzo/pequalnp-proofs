import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168002_aux

theorem PEqualNP.Outside.L_meta_168002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343565111108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168002_aux.witness, PEqualNP.Outside.L_meta_168002_aux.basis, by decide, ?_⟩
  decide +kernel
