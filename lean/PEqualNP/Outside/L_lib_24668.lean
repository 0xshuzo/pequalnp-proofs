import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24668

open PEqualNP.UniformTemplate

theorem heck_yeah : True := trivial

lemma adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

lemma adj_irrefl (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma dig_lt3 (c a : ℕ) : dig 3 c a < 3 := Nat.mod_lt _ (by norm_num)

lemma encode (n : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3) :
    ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i + 1) = col i := by
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨c, hc, hdig⟩ := ih (fun i hi => hcol i (Nat.lt_succ_of_lt hi))
    have hn3 : col n < 3 := hcol n (Nat.lt_succ_self n)
    refine ⟨c + col n * 3 ^ n, ?_, fun i hi => ?_⟩
    · have h2 : col n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ]
      generalize 3 ^ n = P at *
      omega
    · unfold dig
      simp only [Nat.add_sub_cancel]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hsplit : col n * 3 ^ n = 3 ^ i * (3 * (col n * 3 ^ (n - i - 1))) := by
          have : 3 ^ n = 3 ^ i * (3 * 3 ^ (n - i - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [this]; ring
        rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        exact hdig i hlt
      · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt hn3]

lemma threeCol_of_col (n m : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3)
    (hvalid : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) : threeCol n m = true := by
  obtain ⟨c, hc, hdig⟩ := encode n col hcol
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range]
  intro u hu v hv
  rw [hdig u hu, hdig v hv]
  cases h : adj m u v
  · simp
  · simp [hvalid u hu v hv h]

lemma not_threeCol_of_K4 (n m a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : adj m a b = true) (hac : adj m a c = true) (had : adj m a d = true)
    (hbc : adj m b c = true) (hbd : adj m b d = true) (hcd : adj m c d = true) :
    threeCol n m = false := by
  rw [Bool.eq_false_iff]
  intro h
  unfold threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨x, _, hx⟩ := h
  simp only [List.all_eq_true, List.mem_range] at hx
  have key : ∀ u < n, ∀ v < n, adj m u v = true → dig 3 x (u + 1) ≠ dig 3 x (v + 1) := by
    intro u hu v hv huv heq
    have := hx u hu v hv
    simp [huv, heq] at this
  have h1 := key a ha b hb hab
  have h2 := key a ha c hc hac
  have h3 := key a ha d hd had
  have h4 := key b hb c hc hbc
  have h5 := key b hb d hd hbd
  have h6 := key c hc d hd hcd
  have := dig_lt3 x (a + 1)
  have := dig_lt3 x (b + 1)
  have := dig_lt3 x (c + 1)
  have := dig_lt3 x (d + 1)
  omega

lemma build (n m : ℕ) (p : ℕ → ℕ)
    (hinj : ∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v)
    (hpeo : ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
      adj m v u = true → adj m v w = true → p v < p u → p v < p w → adj m u w = true)
    (hK4 : ¬ ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ adj m a b = true ∧ adj m a c = true ∧
      adj m a d = true ∧ adj m b c = true ∧ adj m b d = true ∧ adj m c d = true) :
    ∀ d t : ℕ, (∀ i < n, p i < t + d) → ∃ col : ℕ → ℕ, (∀ i, col i < 3) ∧
      ∀ u < n, ∀ v < n, t ≤ p u → t ≤ p v → adj m u v = true → col u ≠ col v := by
  intro d
  induction d with
  | zero =>
    intro t ht
    refine ⟨fun _ => 0, fun _ => by norm_num, fun u hu v hv hpu _ _ => ?_⟩
    have := ht u hu
    omega
  | succ d ih =>
    intro t ht
    obtain ⟨col, hcol, hval⟩ := ih (t + 1) (fun i hi => by have := ht i hi; omega)
    by_cases hex : ∃ v < n, p v = t
    · obtain ⟨v, hv, hpv⟩ := hex
      have hfree : ∃ k < 3, ∀ u < n, t + 1 ≤ p u → adj m v u = true → col u ≠ k := by
        by_contra hno
        push Not at hno
        obtain ⟨a, ha, hpa, hva, hca⟩ := hno 0 (by norm_num)
        obtain ⟨b, hb, hpb, hvb, hcb⟩ := hno 1 (by norm_num)
        obtain ⟨c, hc, hpc, hvc, hcc⟩ := hno 2 (by norm_num)
        have hab : a ≠ b := by rintro rfl; omega
        have hac : a ≠ c := by rintro rfl; omega
        have hbc : b ≠ c := by rintro rfl; omega
        exact hK4 ⟨v, a, b, c, hv, ha, hb, hc, hva, hvb, hvc,
          hpeo v a b hv ha hb hab hva hvb (by omega) (by omega),
          hpeo v a c hv ha hc hac hva hvc (by omega) (by omega),
          hpeo v b c hv hb hc hbc hvb hvc (by omega) (by omega)⟩
      obtain ⟨k, hk, hkfree⟩ := hfree
      have key : ∀ x < n, t ≤ p x → x ≠ v → t + 1 ≤ p x := by
        intro x hx htx hxv
        have := hinj x v hx hv hxv
        omega
      refine ⟨fun x => if x = v then k else col x, fun x => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact hk
        · exact hcol x
      · intro u hu w hw htu htw hadj
        dsimp only
        by_cases huv : u = v
        · subst huv
          have hwu : w ≠ u := by
            rintro rfl
            rw [adj_irrefl] at hadj
            exact Bool.false_ne_true hadj
          simp only [hwu, ↓reduceIte]
          exact (hkfree w hw (key w hw htw hwu) hadj).symm
        · by_cases hwv : w = v
          · subst hwv
            simp only [huv, ↓reduceIte]
            exact hkfree u hu (key u hu htu huv) (by rw [adj_comm]; exact hadj)
          · simp only [huv, hwv, ↓reduceIte]
            exact hval u hu w hw (key u hu htu huv) (key w hw htw hwv) hadj
    · push Not at hex
      refine ⟨col, hcol, fun u hu w hw htu htw hadj => hval u hu w hw ?_ ?_ hadj⟩
      · have := hex u hu
        omega
      · have := hex w hw
        omega

end PEqualNP.Outside.L_lib_24668

open PEqualNP.Outside.L_lib_24668 in
theorem PEqualNP.Outside.L_lib_24668 : (
  ∀ n m : ℕ, 1 ≤ n →
    (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
      ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) →
    (PEqualNP.UniformTemplate.threeCol n m = true ↔ ¬ ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true)
  ) := by
  rintro n m - ⟨p, hinj, hpeo⟩
  constructor
  · rintro h3 ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩
    have h := not_threeCol_of_K4 n m a b c d ha hb hc hd hab hac had hbc hbd hcd
    rw [h3] at h
    exact absurd h (by decide)
  · intro hK4
    obtain ⟨M, hM⟩ : ∃ M, ∀ i < n, p i < M :=
      ⟨(Finset.range n).sup p + 1, fun i hi =>
        Nat.lt_succ_of_le (Finset.le_sup (f := p) (Finset.mem_range.mpr hi))⟩
    obtain ⟨col, hcol, hval⟩ := build n m p hinj hpeo hK4 M 0 (by simpa using hM)
    exact threeCol_of_col n m col (fun i _ => hcol i)
      (fun u hu v hv h => hval u hu v hv (Nat.zero_le _) (Nat.zero_le _) h)
