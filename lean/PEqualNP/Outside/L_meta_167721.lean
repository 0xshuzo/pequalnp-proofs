import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167721_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167721_aux

theorem PEqualNP.Outside.L_meta_167721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386822212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167721_aux.C0, PEqualNP.Outside.L_meta_167721_aux.fan, by decide, by decide +kernel⟩
