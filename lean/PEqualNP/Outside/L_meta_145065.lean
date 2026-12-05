import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145065_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145065_aux

theorem PEqualNP.Outside.L_meta_145065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555025218449648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145065_aux.C0, PEqualNP.Outside.L_meta_145065_aux.fan, by decide, by decide +kernel⟩
