import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149693_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149693_aux

theorem PEqualNP.Outside.L_meta_149693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040999985875080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149693_aux.C0, PEqualNP.Outside.L_meta_149693_aux.fan, by decide, by decide +kernel⟩
