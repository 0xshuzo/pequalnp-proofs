import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170960_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170960_aux

theorem PEqualNP.Outside.L_meta_170960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176609071964415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170960_aux.C0, PEqualNP.Outside.L_meta_170960_aux.fan, by decide, by decide +kernel⟩
