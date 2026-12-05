import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146061_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146061_aux

theorem PEqualNP.Outside.L_meta_146061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58266209238319119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_146061_aux.C0, PEqualNP.Outside.L_meta_146061_aux.fan, by decide, by decide +kernel⟩
