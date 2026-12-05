import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149790_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149790_aux

theorem PEqualNP.Outside.L_meta_149790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1035087118320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149790_aux.C0, PEqualNP.Outside.L_meta_149790_aux.fan, by decide, by decide +kernel⟩
