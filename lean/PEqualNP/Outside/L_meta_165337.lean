import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165337_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165337_aux

theorem PEqualNP.Outside.L_meta_165337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096079408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_165337_aux.C0, PEqualNP.Outside.L_meta_165337_aux.fan, by decide, by decide +kernel⟩
