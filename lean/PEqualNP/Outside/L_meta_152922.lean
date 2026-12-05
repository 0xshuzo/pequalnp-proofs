import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152922_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152922_aux

theorem PEqualNP.Outside.L_meta_152922 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5788797875409776895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152922_aux.C0, PEqualNP.Outside.L_meta_152922_aux.fan, by decide, by decide +kernel⟩
