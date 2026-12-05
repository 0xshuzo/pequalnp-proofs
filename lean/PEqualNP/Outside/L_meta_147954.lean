import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147954_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147954_aux

theorem PEqualNP.Outside.L_meta_147954 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529478928859136000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147954_aux.C0, PEqualNP.Outside.L_meta_147954_aux.fan, by decide, by decide +kernel⟩
