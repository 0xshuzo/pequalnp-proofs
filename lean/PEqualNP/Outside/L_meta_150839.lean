import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150839_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150839_aux

theorem PEqualNP.Outside.L_meta_150839 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102571096313615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150839_aux.C0, PEqualNP.Outside.L_meta_150839_aux.fan, by decide, by decide +kernel⟩
