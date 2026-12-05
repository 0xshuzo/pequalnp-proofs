import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169819_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169819_aux

theorem PEqualNP.Outside.L_meta_169819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13511005043884083 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169819_aux.C0, PEqualNP.Outside.L_meta_169819_aux.fan, by decide, by decide +kernel⟩
