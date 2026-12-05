import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140394_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 7]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140394_aux

theorem PEqualNP.Outside.L_meta_140394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661996418773811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140394_aux.C0, PEqualNP.Outside.L_meta_140394_aux.fan, by decide, by decide +kernel⟩
