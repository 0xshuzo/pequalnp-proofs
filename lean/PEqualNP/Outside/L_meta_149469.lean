import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149469_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149469_aux

theorem PEqualNP.Outside.L_meta_149469 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010054959136512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_149469_aux.witness, PEqualNP.Outside.L_meta_149469_aux.basis, by decide, ?_⟩
  decide +kernel
