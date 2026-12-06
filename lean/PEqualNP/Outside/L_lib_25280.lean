import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25280_aux

private def path {n k : ℕ} (a b : Fin k) (x : Fin n → Fin k) : Prop :=
  ∀ i : Fin (n+1), (@Fin.cons _ (fun _ => Fin k) a x) i ≠ (@Fin.snoc _ (fun _ => Fin k) x b) i

private lemma step {n k : ℕ} (a b t : Fin k) (x : Fin n → Fin k) :
    path a b (Fin.cons t x) ↔ a ≠ t ∧ path t b x := by
  unfold path
  rw [← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

private noncomputable def count (n : ℕ) {k : ℕ} (a b : Fin k) : ℤ := by
  classical
  exact ∑ x : Fin n → Fin k, if path a b x then 1 else 0

private lemma split {k n : ℕ} (f : (Fin (n+1) → Fin k) → ℤ) :
    (∑ x, f x) = ∑ t : Fin k, ∑ x : Fin n → Fin k, f (Fin.cons t x) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin k)).sum_comp f, Fintype.sum_prod_type]
  rfl

private lemma base {k : ℕ} (a b : Fin k) : count 0 a b = if a = b then 0 else 1 := by
  classical
  have aux (x : Fin 0 → Fin k) : path a b x ↔ a ≠ b := by
    unfold path
    rw [Fin.forall_fin_one]
    change a ≠ (@Fin.snoc _ (fun _ => Fin k) x b) (Fin.last 0) ↔ _
    rw [Fin.snoc_last]
  simp only [count, aux]
  by_cases h : a = b <;> simp [h]

private lemma next {k n : ℕ} (a b : Fin k) :
    count (n+1) a b = (∑ t, count n t b) - count n a b := by
  classical
  unfold count
  rw [split]
  simp_rw [step]
  calc
    _ = ∑ t : Fin k, ((∑ x : Fin n → Fin k, if path t b x then (1:ℤ) else 0) -
        if t = a then (∑ x : Fin n → Fin k, if path t b x then (1:ℤ) else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t = a
      · subst t; simp
      · simp [Ne.symm h,h]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

private lemma column {k : ℕ} (n : ℕ) (b : Fin k) :
    (∑ t, count n t b) = ((k:ℤ)-1)^(n+1) := by
  classical
  induction n with
  | zero =>
    simp_rw [base]
    have h (t : Fin k) : (if t=b then (0:ℤ) else 1) = 1 - (if t=b then 1 else 0) := by split <;> simp_all
    simp_rw [h]
    rw [Finset.sum_sub_distrib]
    simp
  | succ n ih =>
    simp_rw [next,ih]
    rw [Finset.sum_sub_distrib,ih,pow_succ _ (n+1)]
    simp
    ring

private lemma traceCount (n k : ℕ) :
    (∑ a : Fin k, count n a a) = ((k:ℤ)-1)^(n+1) + (-1:ℤ)^(n+1)*((k:ℤ)-1) := by
  classical
  induction n with
  | zero => simp [base]
  | succ n ih =>
    simp_rw [next,column]
    rw [Finset.sum_sub_distrib,ih]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [pow_succ _ (n+1),pow_succ (-1:ℤ) (n+1)]
    ring

private lemma wrap {n k : ℕ} (a : Fin k) (x : Fin n → Fin k) :
    (∀ u v : Fin (n+1), v.val = (u.val+1) % (n+1) →
      (@Fin.cons _ (fun _ => Fin k) a x) u ≠ (@Fin.cons _ (fun _ => Fin k) a x) v) ↔ path a a x := by
  constructor
  · intro h i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,Fin.cons_zero] using h (Fin.last n) 0 (by simp)
    | cast j =>
      simpa only [Fin.snoc_castSucc,Fin.cons_succ] using h j.castSucc j.succ (by
        change j.val+1 = (j.val+1) % (n+1)
        rw [Nat.mod_eq_of_lt (by omega)])
  · intro h u v hv
    cases u using Fin.lastCases with
    | last =>
      have e : v = 0 := Fin.ext (by simpa using hv)
      subst v
      simpa only [Fin.snoc_last,Fin.cons_zero] using h (Fin.last n)
    | cast j =>
      have e : v = j.succ := Fin.ext (by
        change v.val = (j.val+1) % (n+1) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        exact hv)
      subst v
      simpa only [Fin.snoc_castSucc,Fin.cons_succ] using h j.castSucc

theorem cycle (n k : ℕ) (hn : 1 ≤ n) :
  (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℕ) : ℤ) =
  ((k : ℤ) - 1) ^ n + (-1) ^ n * ((k : ℤ) - 1) := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Finset.natCast_card_filter,split,← traceCount]
  simp_rw [wrap]
  rfl
end PEqualNP.Outside.L_lib_25280_aux

theorem PEqualNP.Outside.L_lib_25280 : ∀ n k : ℕ, 1 ≤ n →
  (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℕ) : ℤ) =
  ((k : ℤ) - 1) ^ n + (-1) ^ n * ((k : ℤ) - 1) := PEqualNP.Outside.L_lib_25280_aux.cycle
