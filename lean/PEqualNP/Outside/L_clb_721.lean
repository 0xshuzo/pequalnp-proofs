import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_clb_721

def constGate : Bool → Gate
  | true => ⟨.and, []⟩
  | false => ⟨.or, []⟩

def prepend (b : Bool) (D : Circuit) : Circuit :=
  ⟨constGate b :: D.gates, D.output⟩

theorem prepend_eval (b : Bool) (D : Circuit) (x : List Bool) :
    (prepend b D).eval x = D.eval (x ++ [b]) := by
  cases b <;> rfl

end PEqualNP.Outside.L_clb_721

open PEqualNP.Outside.L_clb_721

theorem PEqualNP.Outside.L_clb_721 : (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (suf : List Bool),
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    (PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.Monotone2 D) ∧
    (PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.FanInTwo D) ∧
    D.size = C.size + suf.length ∧ D.output = C.output ∧
    ∀ x : List Bool, D.eval x = C.eval (x ++ suf)) := by
  intro C suf
  induction suf with
  | nil => exact ⟨C, id, id, rfl, rfl, by simp⟩
  | cons b suf ih =>
    obtain ⟨D, hm, hf, hs, ho, he⟩ := ih
    refine ⟨prepend b D, ?_, ?_, ?_, ho, ?_⟩
    · intro h g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · cases b <;> simp [constGate]
      · exact hm h g hg
    · intro h g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · cases b <;> simp [constGate]
      · exact hf h g hg
    · change D.gates.length + 1 = _
      change D.gates.length = _ at hs
      rw [hs, List.length_cons, Nat.add_assoc]
    · intro x
      rw [prepend_eval, he]
      simp
