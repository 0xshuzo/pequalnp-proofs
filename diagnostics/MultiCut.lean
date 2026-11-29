import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9341.MultiCut

-- A cell weight occupies one base-1024 digit. A legal rectangle chooses one branch of each row cut. The digit sum is the packed value modulo 1023 when the total is below 1023.
def digit (x k : ℕ) := (x >>> (10*k)) % (2^10)
def total (n x : ℕ) := ∑ k ∈ Finset.range n, digit x k

theorem digit_and (x m i : ℕ) : digit (x &&& m) i = digit x i &&& digit m i := by
  simp only [digit, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem digit_le (x m i : ℕ) : digit (x &&& m) i ≤ digit x i := by
  rw [digit_and]
  exact Nat.and_le_left

theorem digit_full (x m i : ℕ) (hm : digit m i = 1023) : digit (x &&& m) i = digit x i := by
  rw [digit_and,hm]
  change digit x i &&& (2^10-1) = digit x i
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem foldDigit (v y : ℕ) : (v + y % 1024 + y / 1024) % 1023 = (v + y) % 1023 := by
  have eq : v+y = (v+y%1024+y/1024) + 1023*(y/1024) := by omega
  rw [eq, Nat.add_mul_mod_self_left]

theorem sumMod (n x : ℕ) : (total n x + (x >>> (10*n))) % 1023 = x % 1023 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [← ih]
    rw [show total (n+1) x = total n x + digit x n by simp [total,Finset.sum_range_succ]]
    rw [show 10*(n+1) = 10*n+10 by omega, Nat.shiftRight_add]
    change (total n x + (x >>> (10*n)) % 1024 + ((x >>> (10*n)) >>> 10)) % 1023 = _
    rw [Nat.shiftRight_eq_div_pow (x >>> (10*n)) 10]
    exact foldDigit _ _

theorem total_mod (n x : ℕ) (small : total n x < 1023) (endWord : x >>> (10*n) = 0) :
    total n x = x % 1023 := by
  simpa [endWord, Nat.mod_eq_of_lt small] using sumMod n x

def somePrice (bank : List (Nat × Nat)) (mask : Nat) : Bool :=
  bank.any (fun t => decide ((t.1 &&& mask) % 1023 ≤ t.2))

def portfolio (bank : List (Nat × Nat)) : List (Nat × Nat) → Nat → Bool
  | [], m => somePrice bank m
  | (a,b) :: ts, m => somePrice bank m || (portfolio bank ts (m &&& a) && portfolio bank ts (m &&& b))

theorem portfolioSound (n : Nat) (E : Finset Nat) (bounded : E ⊆ Finset.range n)
    (bank : List (Nat × Nat)) (small : ∀ t ∈ bank, total n t.1 < 1023)
    (top : ∀ t ∈ bank, t.1 >>> (10*n) = 0)
    (ts : List (Nat × Nat)) (m : Nat)
    (slots : ∀ cut ∈ ts, (∀ i ∈ E, digit cut.1 i = 1023) ∨ (∀ i ∈ E, digit cut.2 i = 1023))
    (keep : ∀ i ∈ E, digit m i = 1023) (ok : portfolio bank ts m = true) :
    ∃ t ∈ bank, ∑ i ∈ E, digit t.1 i ≤ t.2 := by
  have leaf (u : Nat) (hu : ∀ i ∈ E, digit u i = 1023) (pass : somePrice bank u = true) :
      ∃ t ∈ bank, ∑ i ∈ E, digit t.1 i ≤ t.2 := by
    obtain ⟨t,ht,val⟩ := List.any_eq_true.mp pass
    have lt : total n (t.1 &&& u) < 1023 :=
      lt_of_le_of_lt (Finset.sum_le_sum fun i _ => digit_le t.1 u i) (small t ht)
    have endWord : (t.1 &&& u) >>> (10*n) = 0 := by simp [Nat.shiftRight_and_distrib, top t ht]
    have eq := total_mod n (t.1 &&& u) lt endWord
    refine ⟨t, ht, ?_⟩
    calc
      ∑ i ∈ E, digit t.1 i = ∑ i ∈ E, digit (t.1 &&& u) i :=
        Finset.sum_congr rfl (fun i hi => (digit_full t.1 u i (hu i hi)).symm)
      _ ≤ total n (t.1 &&& u) :=
        Finset.sum_le_sum_of_subset_of_nonneg bounded (fun _ _ _ => Nat.zero_le _)
      _ ≤ t.2 := eq.le.trans (of_decide_eq_true val)
  induction ts generalizing m with
  | nil => exact leaf m keep ok
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    rcases Bool.or_eq_true_iff.mp ok with pass|both
    · exact leaf m keep pass
    · have rest := fun c (hc : c ∈ ts) => slots c (List.mem_cons_of_mem _ hc)
      rcases slots (a,b) (by simp) with ha|hb
      · exact ih (m &&& a) rest (fun i hi => (digit_full m a i (ha i hi)).trans (keep i hi))
          (Bool.and_eq_true_iff.mp both).1
      · exact ih (m &&& b) rest (fun i hi => (digit_full m b i (hb i hi)).trans (keep i hi))
          (Bool.and_eq_true_iff.mp both).2

end PEqualNP.Outside.L_meta_9341.MultiCut
