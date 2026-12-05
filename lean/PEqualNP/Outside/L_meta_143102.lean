import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143102_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143102_aux

theorem PEqualNP.Outside.L_meta_143102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876492378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143102_aux.C0, PEqualNP.Outside.L_meta_143102_aux.fan, by decide, by decide +kernel⟩
