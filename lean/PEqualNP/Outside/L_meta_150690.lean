import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150690_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150690_aux

theorem PEqualNP.Outside.L_meta_150690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070762070015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150690_aux.C0, PEqualNP.Outside.L_meta_150690_aux.fan, by decide, by decide +kernel⟩
