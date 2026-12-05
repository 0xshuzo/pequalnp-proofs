import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165249_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165249_aux

theorem PEqualNP.Outside.L_meta_165249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790778715963136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165249_aux.C0, PEqualNP.Outside.L_meta_165249_aux.fan, by decide, by decide +kernel⟩

