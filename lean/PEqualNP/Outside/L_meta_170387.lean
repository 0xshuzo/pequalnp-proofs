import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170387_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170387_aux

theorem PEqualNP.Outside.L_meta_170387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921500580253695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170387_aux.C0, PEqualNP.Outside.L_meta_170387_aux.fan, by decide, by decide +kernel⟩
