import Mathlib

namespace AndreevFloor

inductive DMFormula (n : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | and (l r : DMFormula n)
  | or (l r : DMFormula n)

def DMFormula.eval : DMFormula n → (Fin n → Bool) → Bool
  | .lit i b, x => if b then x i else !x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def DMFormula.leaves : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and l r | .or l r => l.leaves + r.leaves

end AndreevFloor
namespace ParityTree

abbrev Word (n : ℕ) := Fin n → Bool

private def dual (f : AndreevFloor.DMFormula n) : AndreevFloor.DMFormula n :=
  match f with
  | .lit i s => .lit i (!s)
  | .and a b => .or (dual a) (dual b)
  | .or a b => .and (dual a) (dual b)

private theorem dual_eval (f : AndreevFloor.DMFormula n) (x : Word n) :
    (dual f).eval x = !(f.eval x) := by
  induction f with
  | lit i s => cases s <;> simp [dual,AndreevFloor.DMFormula.eval]
  | and a b ha hb => simp [dual,AndreevFloor.DMFormula.eval,ha,hb]
  | or a b ha hb => simp [dual,AndreevFloor.DMFormula.eval,ha,hb]

private theorem dual_cost (f : AndreevFloor.DMFormula n) : (dual f).leaves = f.leaves := by
  induction f <;> simp_all [dual,AndreevFloor.DMFormula.leaves]

private def partParity (S : Finset (Fin n)) (x : Word n) : Bool :=
  decide (((S.filter (fun i => x i = true)).card % 2) = 1)

/-- A signed formula of exactly 4^m leaves computes parity of any set of 2^m
distinct inputs. Each XOR is expanded into four disjoint subtree occurrences. -/
theorem balanced_parity (m : ℕ) (S : Finset (Fin n)) (size : S.card = 2^m) :
    ∃ F : AndreevFloor.DMFormula n,
      F.leaves = (2^m)^2 ∧ ∀ x, F.eval x = partParity S x := by
  classical
  induction m generalizing S with
  | zero =>
    have h : S.card = 1 := by simpa using size
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨.lit i true, by rfl, ?_⟩
    intro x
    cases h : x i <;> simp [AndreevFloor.DMFormula.eval,partParity,h]
  | succ m ih =>
    rw [pow_succ] at size
    obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq (s:=S) (n:=2^m) (by omega)
    let B := S \ A
    have hB : B.card = 2^m := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset hAS, size, hA]
      omega
    obtain ⟨F,hF,vF⟩ := ih A hA
    obtain ⟨G,hG,vG⟩ := ih B hB
    refine ⟨.or (.and F (dual G)) (.and (dual F) G), ?_, ?_⟩
    · simp only [AndreevFloor.DMFormula.leaves,dual_cost,hF,hG,pow_succ (2:ℕ) m]
      ring
    intro x
    let P := fun i : Fin n => x i = true
    have union : (A.filter P) ∪ (B.filter P) = S.filter P := by
      ext i
      by_cases ha : i ∈ A
      · simp [ha,hAS ha,B]
      · simp [ha,B]
    have disj : Disjoint (A.filter P) (B.filter P) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
    have sum := Finset.card_union_of_disjoint disj
    rw [union] at sum
    simp only [AndreevFloor.DMFormula.eval,dual_eval,vF,vG,partParity]
    change ((decide ((A.filter P).card % 2 = 1) && !(decide ((B.filter P).card % 2 = 1))) ||
      (!(decide ((A.filter P).card % 2 = 1)) && decide ((B.filter P).card % 2 = 1))) =
      decide ((S.filter P).card % 2 = 1)
    by_cases ha : (A.filter P).card % 2 = 1 <;> by_cases hb : (B.filter P).card % 2 = 1
    all_goals first
      | have hs : (S.filter P).card % 2 = 1 := by omega
        simp [ha,hb,hs]
      | have hs : (S.filter P).card % 2 ≠ 1 := by omega
        simp [ha,hb,hs]

end ParityTree
