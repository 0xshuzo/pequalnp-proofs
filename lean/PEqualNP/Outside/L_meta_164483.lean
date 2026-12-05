import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164483_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164483_aux

theorem PEqualNP.Outside.L_meta_164483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9178336038423101439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164483_aux.C0, PEqualNP.Outside.L_meta_164483_aux.fan, by decide, by decide +kernel⟩
