import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157024_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157024_aux

theorem PEqualNP.Outside.L_meta_157024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2260630400116154207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157024_aux.C0, PEqualNP.Outside.L_meta_157024_aux.fan, by decide, by decide +kernel⟩
