import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164967_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164967_aux

theorem PEqualNP.Outside.L_meta_164967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360381432967397290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164967_aux.C0, PEqualNP.Outside.L_meta_164967_aux.fan, by decide, by decide +kernel⟩

