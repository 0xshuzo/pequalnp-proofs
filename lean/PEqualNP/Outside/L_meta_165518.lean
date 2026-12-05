import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165518_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165518_aux

theorem PEqualNP.Outside.L_meta_165518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892232440916480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165518_aux.C0, PEqualNP.Outside.L_meta_165518_aux.fan, by decide, by decide +kernel⟩
