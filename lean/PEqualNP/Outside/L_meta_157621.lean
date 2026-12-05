import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157621_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157621_aux

theorem PEqualNP.Outside.L_meta_157621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316422312124255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157621_aux.C0, PEqualNP.Outside.L_meta_157621_aux.fan, by decide, by decide +kernel⟩
