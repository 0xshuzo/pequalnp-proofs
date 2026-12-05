import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165246_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165246_aux

theorem PEqualNP.Outside.L_meta_165246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131752921874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165246_aux.C0, PEqualNP.Outside.L_meta_165246_aux.fan, by decide, by decide +kernel⟩

