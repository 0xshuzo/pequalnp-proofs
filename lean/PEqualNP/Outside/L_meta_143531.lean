import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143531_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143531_aux

theorem PEqualNP.Outside.L_meta_143531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814755332095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143531_aux.C0, PEqualNP.Outside.L_meta_143531_aux.fan, by decide, by decide +kernel⟩
