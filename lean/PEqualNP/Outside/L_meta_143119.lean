import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143119_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143119_aux

theorem PEqualNP.Outside.L_meta_143119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125176965331746815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143119_aux.C0, PEqualNP.Outside.L_meta_143119_aux.fan, by decide, by decide +kernel⟩
