import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146205_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146205_aux

theorem PEqualNP.Outside.L_meta_146205 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_146205_aux.C0, PEqualNP.Outside.L_meta_146205_aux.fan, by decide, by decide +kernel⟩
