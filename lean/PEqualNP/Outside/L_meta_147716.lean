import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147716_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147716_aux

theorem PEqualNP.Outside.L_meta_147716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427322303179784192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147716_aux.C0, PEqualNP.Outside.L_meta_147716_aux.fan, by decide, by decide +kernel⟩
