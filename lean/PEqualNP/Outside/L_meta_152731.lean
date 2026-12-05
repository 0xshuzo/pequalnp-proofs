import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152731_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152731_aux

theorem PEqualNP.Outside.L_meta_152731 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280959580670088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152731_aux.C0, PEqualNP.Outside.L_meta_152731_aux.fan, by decide, by decide +kernel⟩
