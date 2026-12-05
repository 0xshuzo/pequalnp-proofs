import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157863_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157863_aux

theorem PEqualNP.Outside.L_meta_157863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888798825002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157863_aux.C0, PEqualNP.Outside.L_meta_157863_aux.fan, by decide, by decide +kernel⟩
