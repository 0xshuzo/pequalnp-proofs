import Mathlib

namespace ParityTree.Binomial

/-- The alternating prefix of the binomial expansion of (1-p)^n. -/
private def prefixSum (n k : Nat) (p : ℝ) :=
  ∑ i∈Finset.range (k+1), (n.choose i : ℝ)*(-p)^i

private theorem step (n k : Nat) (p : ℝ) :
    prefixSum (n+1) (k+1) p=prefixSum n (k+1) p-p*prefixSum n k p := by
  have shift (m : Nat) (f : Nat → ℝ) :
      ∑ i∈Finset.range (m+1),f i=f 0+∑ i∈Finset.range m,f (i+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ];ring
  unfold prefixSum
  rw [shift (k+1) (fun i => ((n+1).choose i : ℝ)*(-p)^i),shift (k+1) (fun i => (n.choose i : ℝ)*(-p)^i)]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,pow_succ]
  rw [Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  rw [←Finset.sum_mul]
  ring

/-- The even truncations bound the probability from above and the odd truncations from below. -/
theorem bounds (n k : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (k%2=0 → (1-p)^n≤prefixSum n k p) ∧ (k%2=1 → prefixSum n k p≤(1-p)^n) := by
  induction n generalizing k with
  | zero =>
    have same : prefixSum 0 k p=1 := by
      unfold prefixSum
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb bn;rw [Nat.choose_eq_zero_of_lt (by omega : 0<b)];simp
      · simp
    simp [same]
  | succ n ih =>
    cases k with
    | zero =>
      have le : (1-p)^(n+1)≤1 := pow_le_one₀ (by linarith) (by linarith)
      simpa [prefixSum] using le
    | succ k =>
      rw [step,pow_succ]
      constructor
      · intro mod
        have e := (ih (k+1)).1 mod
        have o := (ih k).2 (by omega)
        nlinarith only [e,mul_nonneg hp (sub_nonneg.mpr o)]
      · intro mod
        have o := (ih (k+1)).2 mod
        have e := (ih k).1 (by omega)
        nlinarith only [o,mul_nonneg hp (sub_nonneg.mpr e)]

theorem odds (n : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (∑ i∈Finset.range 42,(n.choose i : ℝ)*(-p)^i)≤(1-p)^n := (bounds n 41 p hp h1).2 (by decide)
end ParityTree.Binomial
