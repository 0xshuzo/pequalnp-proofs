import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157653_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157653_aux

theorem PEqualNP.Outside.L_meta_157653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612316425370554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157653_aux.C0, PEqualNP.Outside.L_meta_157653_aux.fan, by decide, by decide +kernel⟩
