import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169055_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169055_aux

theorem PEqualNP.Outside.L_meta_169055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71833290813700095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169055_aux.C0, PEqualNP.Outside.L_meta_169055_aux.fan, by decide, by decide +kernel⟩
