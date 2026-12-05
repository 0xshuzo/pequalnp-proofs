import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171100_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171100_aux

theorem PEqualNP.Outside.L_meta_171100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362862360830112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171100_aux.C0, PEqualNP.Outside.L_meta_171100_aux.fan, by decide, by decide +kernel⟩
