import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145781_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145781_aux

theorem PEqualNP.Outside.L_meta_145781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361347922231296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_145781_aux.C0, PEqualNP.Outside.L_meta_145781_aux.fan, by decide, by decide +kernel⟩
