import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156000_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156000_aux

theorem PEqualNP.Outside.L_meta_156000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22782911735460080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156000_aux.C0, PEqualNP.Outside.L_meta_156000_aux.fan, by decide, by decide +kernel⟩
