import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165921_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165921_aux

theorem PEqualNP.Outside.L_meta_165921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18380055480833872659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_165921_aux.C0, PEqualNP.Outside.L_meta_165921_aux.fan, by decide, by decide +kernel⟩
