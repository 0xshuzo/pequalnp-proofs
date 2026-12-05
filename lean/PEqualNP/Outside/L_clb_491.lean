import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_491

open PEqualNP.MetaComplexity


def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem dec_odd_succ (b : ℕ) : decide ((b + 1) % 2 = 1) = !decide (b % 2 = 1) := by
  by_cases h : b % 2 = 1
  · have : ¬ (b + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (b + 1) % 2 = 1 := by omega
    simp [h, this]

/-- Rewrite the finset-cardinality parity function as the mod-2 sum of bits. -/
theorem par_eq_sum (n : ℕ) :
    (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) = par n := by
  funext x
  unfold par
  have hsum : (∑ i : Fin n, (x i).toNat) = (Finset.univ.filter fun i : Fin n => x i = true).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> rfl
  rw [hsum]
  have hlt : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 < 2 := Nat.mod_lt _ (by decide)
  have h01 : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 0 ∨
      (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1 := by omega
  rcases h01 with h | h <;> rw [h] <;> rfl

/-! The parity formula on a window of `2 ^ k` inputs. -/

def xorAll {n : ℕ} (x : Fin n → Bool) (l : List (Fin n)) : Bool := l.foldr (fun i acc => xor (x i) acc) false

theorem xorAll_append {n : ℕ} (x : Fin n → Bool) (l1 l2 : List (Fin n)) :
    xorAll x (l1 ++ l2) = xor (xorAll x l1) (xorAll x l2) := by
  induction l1 with
  | nil => simp [xorAll]
  | cons a l ih =>
    simp only [xorAll, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

/-- The formula for `xorAll` (when `b`) or its negation (when `!b`) over a list of `2 ^ k` inputs. -/
def parF {n : ℕ} (d : Fin n) : ℕ → List (Fin n) → Bool → DMFormula n
  | 0, l, b => DMFormula.lit (l.headD d) b
  | k + 1, l, b =>
    DMFormula.or (DMFormula.and (parF d k (l.take (2 ^ k)) true) (parF d k (l.drop (2 ^ k)) (!b)))
      (DMFormula.and (parF d k (l.take (2 ^ k)) false) (parF d k (l.drop (2 ^ k)) b))

theorem parF_leaves {n : ℕ} (d : Fin n) : ∀ k l b, (parF d k l b).leaves = 4 ^ k := by
  intro k
  induction k with
  | zero => intro l b; rfl
  | succ k ih => intro l b; simp only [parF, DMFormula.leaves, ih]; ring

theorem parF_eval {n : ℕ} (d : Fin n) (x : Fin n → Bool) : ∀ k (l : List (Fin n)) b, l.length = 2 ^ k →
    (parF d k l b).eval x = xor (!b) (xorAll x l) := by
  intro k
  induction k with
  | zero =>
    intro l b hl
    match l, hl with
    | [a], _ => cases b <;> simp [parF, DMFormula.eval, xorAll]
  | succ k ih =>
    intro l b hl
    have h1 : (l.take (2 ^ k)).length = 2 ^ k := by simp [hl, pow_succ]
    have h2 : (l.drop (2 ^ k)).length = 2 ^ k := by simp [hl, pow_succ]; omega
    have hsplit : xorAll x l = xor (xorAll x (l.take (2 ^ k))) (xorAll x (l.drop (2 ^ k))) := by
      rw [← xorAll_append, List.take_append_drop]
    simp only [parF, DMFormula.eval, ih _ _ h1, ih _ _ h2, hsplit]
    cases b <;> cases xorAll x (l.take (2 ^ k)) <;> cases xorAll x (l.drop (2 ^ k)) <;> rfl

theorem xorAll_nodup {n : ℕ} (x : Fin n → Bool) : ∀ l : List (Fin n), l.Nodup →
    xorAll x l = decide ((l.toFinset.filter fun i => x i = true).card % 2 = 1) := by
  intro l
  induction l with
  | nil => intro _; simp [xorAll]
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hnd
    have hrec : xorAll x (a :: l) = xor (x a) (xorAll x l) := rfl
    rw [hrec, ih hl, List.toFinset_cons, Finset.filter_insert]
    have hnot : a ∉ l.toFinset.filter fun i => x i = true := fun h => ha (List.mem_toFinset.1 (Finset.mem_filter.1 h).1)
    cases hx : x a
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Bool.true_xor]
      rw [dec_odd_succ]

theorem par_upper (k : ℕ) : HasLeafSize (2 ^ k) (par (2 ^ k)) (4 ^ k) := by
  let d : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  refine ⟨parF d k (List.finRange (2 ^ k)) true, by rw [parF_leaves], fun x => ?_⟩
  rw [parF_eval d x k _ true (List.length_finRange), xorAll_nodup x _ (List.nodup_finRange _)]
  have e : (List.finRange (2 ^ k)).toFinset = Finset.univ := by ext i; simp
  rw [e]
  simp [par]

theorem pow_two_sq (k : ℕ) : (2 ^ k) ^ 2 = 4 ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

end PEqualNP.Outside.L_clb_491

open PEqualNP.Outside.L_clb_491 in
/-- Upper bound `(2 ^ k) ^ 2` leaves for de Morgan formulas computing parity of `2 ^ k` bits. -/
theorem PEqualNP.Outside.L_clb_491 :
    ∀ k : ℕ, PEqualNP.MetaComplexity.HasLeafSize (2 ^ k) (fun x : Fin (2 ^ k) → Bool => (∑ i : Fin (2 ^ k), (x i).toNat) % 2 == 1) ((2 ^ k) ^ 2) := by
  intro k
  rw [par_eq_sum (2 ^ k), pow_two_sq k]
  exact par_upper k
