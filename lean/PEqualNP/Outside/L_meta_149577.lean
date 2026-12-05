import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149577_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149577_aux

theorem PEqualNP.Outside.L_meta_149577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456972017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149577_aux.C0, PEqualNP.Outside.L_meta_149577_aux.fan, by decide, by decide +kernel⟩
