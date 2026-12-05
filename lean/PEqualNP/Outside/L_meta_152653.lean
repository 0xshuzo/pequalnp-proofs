import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152653_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152653_aux

theorem PEqualNP.Outside.L_meta_152653 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5788797875409449200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152653_aux.C0, PEqualNP.Outside.L_meta_152653_aux.fan, by decide, by decide +kernel⟩
