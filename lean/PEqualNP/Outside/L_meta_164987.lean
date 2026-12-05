import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164987_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164987_aux

theorem PEqualNP.Outside.L_meta_164987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481363967086865 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164987_aux.C0, PEqualNP.Outside.L_meta_164987_aux.fan, by decide, by decide +kernel⟩

