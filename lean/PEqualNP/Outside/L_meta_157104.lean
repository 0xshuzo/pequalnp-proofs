import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157104_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157104_aux

theorem PEqualNP.Outside.L_meta_157104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293780479250268159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157104_aux.C0, PEqualNP.Outside.L_meta_157104_aux.fan, by decide, by decide +kernel⟩
