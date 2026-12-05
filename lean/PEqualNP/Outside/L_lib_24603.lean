import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24603

open PEqualNP.UniformTemplate

private lemma triangular_succ (k : ℕ) :
    (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ k =>
    change (k + 1 + 1) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
    have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma pairIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    pairIdx u v < n * (n - 1) / 2 := by
  have hmax : max u v < n := Nat.max_lt.mpr ⟨hu, hv⟩
  have hmin : min u v < max u v := min_lt_max.mpr hne
  have hmul : (max u v + 1) * max u v ≤ n * (n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    pairIdx u v < max u v * (max u v - 1) / 2 + max u v :=
      Nat.add_lt_add_left hmin _
    _ = (max u v + 1) * max u v / 2 := (triangular_succ _).symm
    _ ≤ n * (n - 1) / 2 := Nat.div_le_div_right hmul

private lemma adj_mod {n m u v : ℕ} (hu : u < n) (hv : v < n) :
    adj (m % 2 ^ (n * (n - 1) / 2)) u v = adj m u v := by
  by_cases h : u = v
  · subst v
    simp [adj]
  · simp only [adj, Nat.testBit_mod_two_pow, pairIdx_lt hu hv h, decide_true, Bool.true_and]

private lemma evalRule_congr {n r m m' : ℕ} (hn : 0 < n)
    (h : ∀ u v, u < n → v < n → adj m u v = adj m' u v)
    (prv cur : List ℕ) (rl : Rule) : evalRule n r m prv cur rl = evalRule n r m' prv cur rl := by
  cases rl with
  | E a b =>
    simp only [evalRule]
    congr 1
    funext t
    exact h _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
  | _ => rfl

private lemma answer_congr {n r m m' : ℕ} (hn : 0 < n)
    (h : ∀ u v, u < n → v < n → adj m u v = adj m' u v) (rules : List Rule) :
    answer n r m rules = answer n r m' rules := by
  have hround (s : List ℕ) :
      UniformTemplate.round n r m rules s = UniformTemplate.round n r m' rules s := by
    unfold UniformTemplate.round
    congr 1
    funext cur rl
    rw [evalRule_congr hn h s cur rl]
  have hiter (k : ℕ) (s : List ℕ) : iter n r m rules k s = iter n r m' rules k s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      simp only [iter]
      rw [hround, ih]
  unfold answer
  rw [hiter]

private lemma range_all_congr {n : ℕ} {p q : ℕ → Bool} (h : ∀ u, u < n → p u = q u) :
    (List.range n).all p = (List.range n).all q := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]

private lemma threeCol_congr {n m m' : ℕ}
    (h : ∀ u v, u < n → v < n → adj m u v = adj m' u v) : threeCol n m = threeCol n m' := by
  unfold threeCol
  apply List.any_congr rfl
  intro c
  apply range_all_congr
  intro u hu
  apply range_all_congr
  intro v hv
  rw [h u v hu hv]

end PEqualNP.Outside.L_lib_24603

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24603

theorem PEqualNP.Outside.L_lib_24603 : ∀ (N r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  (PEqualNP.UniformTemplate.rightTo N r rules = true ↔
    ∀ n m : ℕ, 1 ≤ n → n ≤ N → PEqualNP.UniformTemplate.answer n r m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  intro N r rules
  simp only [rightTo, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h n m hn hN
    let m' := m % 2 ^ (n * (n - 1) / 2)
    have htest := h (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at htest
    have hm' : m' < 2 ^ (n * (n - 1) / 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hadj (u v : ℕ) (hu : u < n) (hv : v < n) : adj m' u v = adj m u v := adj_mod hu hv
    exact (answer_congr hn hadj rules).symm.trans ((htest m' hm').trans (threeCol_congr hadj))
  · intro h k hk m _
    exact h (k + 1) m (by omega) (by omega)
