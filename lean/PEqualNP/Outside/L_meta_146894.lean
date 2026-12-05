import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146894_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146894_aux

theorem PEqualNP.Outside.L_meta_146894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742554764653312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146894_aux.C0, PEqualNP.Outside.L_meta_146894_aux.fan, by decide, by decide +kernel⟩
