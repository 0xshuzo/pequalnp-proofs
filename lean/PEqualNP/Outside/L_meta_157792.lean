import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157792_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157792_aux

theorem PEqualNP.Outside.L_meta_157792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71793706968681210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157792_aux.C0, PEqualNP.Outside.L_meta_157792_aux.fan, by decide, by decide +kernel⟩
