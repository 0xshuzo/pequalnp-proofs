import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165205_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165205_aux

theorem PEqualNP.Outside.L_meta_165205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483957612544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165205_aux.C0, PEqualNP.Outside.L_meta_165205_aux.fan, by decide, by decide +kernel⟩

