import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146477_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146477_aux

theorem PEqualNP.Outside.L_meta_146477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344639198698384042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146477_aux.C0, PEqualNP.Outside.L_meta_146477_aux.fan, by decide, by decide +kernel⟩
