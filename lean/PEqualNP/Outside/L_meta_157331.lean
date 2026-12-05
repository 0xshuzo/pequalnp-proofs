import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157331_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157331_aux

theorem PEqualNP.Outside.L_meta_157331 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099281151364096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157331_aux.C0, PEqualNP.Outside.L_meta_157331_aux.fan, by decide, by decide +kernel⟩
