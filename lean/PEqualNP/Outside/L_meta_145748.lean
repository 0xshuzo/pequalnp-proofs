import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145748_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145748_aux

theorem PEqualNP.Outside.L_meta_145748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608489400474533887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145748_aux.C0, PEqualNP.Outside.L_meta_145748_aux.fan, by decide, by decide +kernel⟩
