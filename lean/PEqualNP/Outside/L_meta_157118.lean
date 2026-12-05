import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157118_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157118_aux

theorem PEqualNP.Outside.L_meta_157118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413154580457630344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157118_aux.C0, PEqualNP.Outside.L_meta_157118_aux.fan, by decide, by decide +kernel⟩
