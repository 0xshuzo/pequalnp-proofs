import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158645_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158645_aux

theorem PEqualNP.Outside.L_meta_158645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835065306094697210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158645_aux.C0, PEqualNP.Outside.L_meta_158645_aux.fan, by decide, by decide +kernel⟩
