import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165027

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def fromBits (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5

lemma fin6_eta (x : Fin 6 → Bool) :
    x = fromBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

private theorem eval_false_false : ∀ b2 b3 b4 b5 : Bool,
    C0.eval (List.ofFn (fromBits false false b2 b3 b4 b5)) =
      (4485090715960753726 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits false false b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_false_true : ∀ b2 b3 b4 b5 : Bool,
    C0.eval (List.ofFn (fromBits false true b2 b3 b4 b5)) =
      (4485090715960753726 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits false true b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_true_false : ∀ b2 b3 b4 b5 : Bool,
    C0.eval (List.ofFn (fromBits true false b2 b3 b4 b5)) =
      (4485090715960753726 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits true false b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_true_true : ∀ b2 b3 b4 b5 : Bool,
    C0.eval (List.ofFn (fromBits true true b2 b3 b4 b5)) =
      (4485090715960753726 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits true true b2 b3 b4 b5)) := by
  decide +kernel

lemma eval_ok : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (4485090715960753726 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  intro x
  rw [fin6_eta x]
  cases h0 : x 0 <;> cases h1 : x 1
  · exact eval_false_false (x 2) (x 3) (x 4) (x 5)
  · exact eval_false_true (x 2) (x 3) (x 4) (x 5)
  · exact eval_true_false (x 2) (x 3) (x 4) (x 5)
  · exact eval_true_true (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_165027

theorem PEqualNP.Outside.L_meta_165027 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4485090715960753726 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165027.C0, PEqualNP.Outside.L_meta_165027.fan, by decide, PEqualNP.Outside.L_meta_165027.eval_ok⟩
