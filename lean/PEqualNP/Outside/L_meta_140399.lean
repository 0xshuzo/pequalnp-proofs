import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140399_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140399_aux

theorem PEqualNP.Outside.L_meta_140399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2350879008182239232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_140399_aux.C0, PEqualNP.Outside.L_meta_140399_aux.fan, by decide, by decide +kernel⟩
