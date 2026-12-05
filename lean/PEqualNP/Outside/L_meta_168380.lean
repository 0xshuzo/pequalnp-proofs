import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168380_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168380_aux

theorem PEqualNP.Outside.L_meta_168380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407396358717455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168380_aux.C0, PEqualNP.Outside.L_meta_168380_aux.fan, by decide, by decide +kernel⟩
