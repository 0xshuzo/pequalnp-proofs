import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164499_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164499_aux

theorem PEqualNP.Outside.L_meta_164499 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322302189928243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164499_aux.C0, PEqualNP.Outside.L_meta_164499_aux.fan, by decide, by decide +kernel⟩
