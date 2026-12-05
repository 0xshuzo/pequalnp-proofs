import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150310_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150310_aux

theorem PEqualNP.Outside.L_meta_150310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455272422760168186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150310_aux.C0, PEqualNP.Outside.L_meta_150310_aux.fan, by decide, by decide +kernel⟩
