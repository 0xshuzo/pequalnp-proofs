import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169544_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169544_aux

theorem PEqualNP.Outside.L_meta_169544 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289265983255416591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169544_aux.C0, PEqualNP.Outside.L_meta_169544_aux.fan, by decide, by decide +kernel⟩
