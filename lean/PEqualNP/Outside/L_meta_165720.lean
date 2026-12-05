import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165720_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165720_aux

theorem PEqualNP.Outside.L_meta_165720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70650219170824192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165720_aux.C0, PEqualNP.Outside.L_meta_165720_aux.fan, by decide, by decide +kernel⟩

