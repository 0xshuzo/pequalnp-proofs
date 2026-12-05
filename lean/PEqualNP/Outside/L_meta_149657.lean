import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149657_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149657_aux

theorem PEqualNP.Outside.L_meta_149657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897016266743261 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149657_aux.C0, PEqualNP.Outside.L_meta_149657_aux.fan, by decide, by decide +kernel⟩
