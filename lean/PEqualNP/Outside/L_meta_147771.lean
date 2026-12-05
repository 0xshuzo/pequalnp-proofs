import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147771_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147771_aux

theorem PEqualNP.Outside.L_meta_147771 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963560024427520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147771_aux.C0, PEqualNP.Outside.L_meta_147771_aux.fan, by decide, by decide +kernel⟩
