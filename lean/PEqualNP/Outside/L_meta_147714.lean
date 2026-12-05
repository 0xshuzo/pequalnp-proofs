import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147714_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147714_aux

theorem PEqualNP.Outside.L_meta_147714 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327647950551526958 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147714_aux.C0, PEqualNP.Outside.L_meta_147714_aux.fan, by decide, by decide +kernel⟩
