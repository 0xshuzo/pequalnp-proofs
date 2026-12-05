import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170204_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170204_aux

theorem PEqualNP.Outside.L_meta_170204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035225266123964415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170204_aux.C0, PEqualNP.Outside.L_meta_170204_aux.fan, by decide, by decide +kernel⟩
