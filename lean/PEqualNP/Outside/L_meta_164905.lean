import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164905_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164905_aux

theorem PEqualNP.Outside.L_meta_164905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854666203328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164905_aux.C0, PEqualNP.Outside.L_meta_164905_aux.fan, by decide, by decide +kernel⟩
