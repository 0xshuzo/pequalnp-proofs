import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164476_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164476_aux

theorem PEqualNP.Outside.L_meta_164476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675800576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164476_aux.C0, PEqualNP.Outside.L_meta_164476_aux.fan, by decide, by decide +kernel⟩
