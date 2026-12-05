import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149576_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149576_aux

theorem PEqualNP.Outside.L_meta_149576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374399485661937663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149576_aux.C0, PEqualNP.Outside.L_meta_149576_aux.fan, by decide, by decide +kernel⟩
