import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165660_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165660_aux

theorem PEqualNP.Outside.L_meta_165660 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212556897326727168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165660_aux.C0, PEqualNP.Outside.L_meta_165660_aux.fan, by decide, by decide +kernel⟩

