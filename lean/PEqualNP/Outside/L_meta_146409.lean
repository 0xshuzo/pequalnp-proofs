import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146409_aux

theorem PEqualNP.Outside.L_meta_146409 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610621937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146409_aux.witness, PEqualNP.Outside.L_meta_146409_aux.basis, by decide, ?_⟩
  decide +kernel
