import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158190_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158190_aux

theorem PEqualNP.Outside.L_meta_158190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186184041790226432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158190_aux.C0, PEqualNP.Outside.L_meta_158190_aux.fan, by decide, by decide +kernel⟩
