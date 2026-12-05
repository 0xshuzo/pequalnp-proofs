import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168037_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168037_aux

theorem PEqualNP.Outside.L_meta_168037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072196900804862112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168037_aux.C0, PEqualNP.Outside.L_meta_168037_aux.fan, by decide, by decide +kernel⟩
