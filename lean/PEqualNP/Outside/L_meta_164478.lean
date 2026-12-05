import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164478_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164478_aux

theorem PEqualNP.Outside.L_meta_164478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820866249850880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164478_aux.C0, PEqualNP.Outside.L_meta_164478_aux.fan, by decide, by decide +kernel⟩
