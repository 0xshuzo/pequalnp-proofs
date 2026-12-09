import Mathlib

/-! Exact signed leaf costs of the two cofactors of a one-hole disjunction. -/

namespace SharpPieces

inductive Tree (n : ℕ)
  | var (i : Fin n)
  | neg (i : Fin n)
  | meet (a b : Tree n)
  | join (a b : Tree n)

def Tree.eval {n} (x : Fin n → Bool) : Tree n → Bool
  | .var i => x i
  | .neg i => !(x i)
  | .meet a b => a.eval x && b.eval x
  | .join a b => a.eval x || b.eval x

def Tree.size {n} : Tree n → ℕ
  | .var _ | .neg _ => 1
  | .meet a b | .join a b => a.size + b.size

def Tree.vars {n} : Tree n → Finset (Fin n)
  | .var i | .neg i => {i}
  | .meet a b | .join a b => a.vars ∪ b.vars

private lemma card_vars {n} (f : Tree n) : f.vars.card ≤ f.size := by
  induction f with
  | var i => simp [Tree.vars,Tree.size]
  | neg i => simp [Tree.vars,Tree.size]
  | meet a b ha hb => exact Finset.card_union_le.trans (Nat.add_le_add ha hb)
  | join a b ha hb => exact Finset.card_union_le.trans (Nat.add_le_add ha hb)

private lemma agrees {n} (f : Tree n) {x y : Fin n → Bool}
    (h : ∀ i ∈ f.vars, x i = y i) : f.eval x = f.eval y := by
  induction f with
  | var i => exact h i (by simp [Tree.vars])
  | neg i => simp [Tree.eval, h i (by simp [Tree.vars])]
  | meet a b ha hb =>
    have ea := ha (fun i hi => h i (Finset.mem_union_left _ hi))
    have eb := hb (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [Tree.eval,ea,eb]
  | join a b ha hb =>
    have ea := ha (fun i hi => h i (Finset.mem_union_left _ hi))
    have eb := hb (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [Tree.eval,ea,eb]

def anyOn {n} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ i ∈ S, x i = true)

def Price {n} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  (∃ t : Tree n, t.size = k ∧ ∀ x, t.eval x = f x) ∧
    ∀ t : Tree n, (∀ x, t.eval x = f x) → k ≤ t.size

private lemma insert_any {n} (S : Finset (Fin n)) (i : Fin n)
    (x : Fin n → Bool) : anyOn (insert i S) x = (x i || anyOn S x) := by
  cases hi : x i <;> simp [anyOn,hi,Finset.mem_insert, or_and_right,
    exists_or, eq_comm]

theorem price_any {n} (S : Finset (Fin n)) (hn : S.Nonempty) :
    Price (anyOn S) S.card := by
  classical
  constructor
  · induction S using Finset.induction_on with
    | empty => simp at hn
    | @insert i t fresh ih =>
      by_cases ht : t.Nonempty
      · obtain ⟨f,hf,he⟩ := ih ht
        refine ⟨.join (.var i) f, ?_, ?_⟩
        · simp [Tree.size, hf, Finset.card_insert_of_notMem fresh, Nat.add_comm]
        · intro x
          simp [Tree.eval,he,insert_any]
      · have hzero : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst t
        refine ⟨.var i, by simp [Tree.size], ?_⟩
        intro x
        cases hi : x i <;> simp [anyOn,Tree.eval,hi]
  · intro f he
    apply le_trans (Finset.card_le_card (show S ⊆ f.vars from ?_)) (card_vars f)
    intro i hi
    by_contra hmiss
    let x : Fin n → Bool := fun j => decide (j=i)
    have same : f.eval x = f.eval (fun _ => false) := agrees f (by
      intro j hj
      have hji : j ≠ i := fun hji => hmiss (hji ▸ hj)
      simp [x,hji])
    have yes : anyOn S x = true := by
      apply decide_eq_true
      exact ⟨i,hi,by simp [x]⟩
    rw [he,he,yes] at same
    simp [anyOn] at same

/-- The physical context consists of a bottom AND with the port, followed by
ORs with the other distinct inputs. Its two optimal costs differ by just one. -/
theorem cofactor_prices {n} (S : Finset (Fin n)) (i : Fin n)
    (hn : S.Nonempty) (hi : i ∉ S) :
    Price (fun x => (false && x i) || anyOn S x) S.card ∧
    Price (fun x => (true && x i) || anyOn S x) (S.card+1) := by
  constructor
  · simpa using price_any S hn
  · simpa only [Bool.true_and, ← insert_any, Finset.card_insert_of_notMem hi]
      using price_any (insert i S) (Finset.insert_nonempty i S)

/-- For a chain of R full pieces of weights R, followed by a terminal of
weight R+1, the possible *lower* budget 2R²−R divided by total weight tends
to two. Any smaller uniform coefficient fails this explicit test. -/
theorem no_smaller_coefficient {c : ℝ} (hc : c < 2) :
    ∃ R : ℕ, 2 ≤ R ∧ c*((R:ℝ)^2+R+1) < 2*(R:ℝ)^2-R := by
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(2-c))
  refine ⟨k+2, by omega, ?_⟩
  have hmul : 5 < (k:ℝ)*(2-c) := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp hk
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hbig : 5 < ((k:ℝ)+2)*(2-c) := by nlinarith only [hmul,hc]
  have hf := mul_lt_mul_of_pos_right hbig (show 0 < (k:ℝ)+2 by positivity)
  have hsmall := mul_le_mul_of_nonneg_right (le_of_lt hc) (show 0 ≤ (k:ℝ)+2+1 by positivity)
  push_cast
  nlinarith only [hsmall,hf,hk0]

end SharpPieces
