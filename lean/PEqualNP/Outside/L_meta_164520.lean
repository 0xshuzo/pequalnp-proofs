import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164520_aux

theorem PEqualNP.Outside.L_meta_164520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803126611840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164520_aux.C0, PEqualNP.Outside.L_meta_164520_aux.fan, by decide, by decide +kernel⟩
