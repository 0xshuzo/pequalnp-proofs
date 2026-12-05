import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169985_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169985_aux

theorem PEqualNP.Outside.L_meta_169985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446457079649333488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169985_aux.C0, PEqualNP.Outside.L_meta_169985_aux.fan, by decide, by decide +kernel⟩
