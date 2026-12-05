import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148238_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148238_aux

theorem PEqualNP.Outside.L_meta_148238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027804160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148238_aux.C0, PEqualNP.Outside.L_meta_148238_aux.fan, by decide, by decide +kernel⟩
