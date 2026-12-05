import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147783_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147783_aux

theorem PEqualNP.Outside.L_meta_147783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432064089351454720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147783_aux.C0, PEqualNP.Outside.L_meta_147783_aux.fan, by decide, by decide +kernel⟩
