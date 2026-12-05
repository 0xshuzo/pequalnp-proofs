import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142484_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142484_aux

theorem PEqualNP.Outside.L_meta_142484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6126396349497038085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_142484_aux.C0, PEqualNP.Outside.L_meta_142484_aux.fan, by decide, by decide +kernel⟩
