import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150624_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150624_aux

theorem PEqualNP.Outside.L_meta_150624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214277943040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150624_aux.C0, PEqualNP.Outside.L_meta_150624_aux.fan, by decide, by decide +kernel⟩
