import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164556_aux

theorem PEqualNP.Outside.L_meta_164556 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400876247040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_164556_aux.C0, PEqualNP.Outside.L_meta_164556_aux.fan, by decide, by decide +kernel⟩
