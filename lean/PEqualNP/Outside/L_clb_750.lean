import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_750_aux

inductive Proto (α β γ : Type) : ℕ → Type
  | leaf (out : γ) : Proto α β γ 0
  | alice {d : ℕ} (bit : α → Bool) (f t : Proto α β γ d) : Proto α β γ (d + 1)
  | bob {d : ℕ} (bit : β → Bool) (f t : Proto α β γ d) : Proto α β γ (d + 1)

def Proto.eval {α β γ : Type} : {d : ℕ} → Proto α β γ d → α → β → γ
  | _, .leaf out, _, _ => out
  | _, .alice bit f t, x, y => if bit x then t.eval x y else f.eval x y
  | _, .bob bit f t, x, y => if bit y then t.eval x y else f.eval x y

def Proto.trace {α β γ : Type} : {d : ℕ} → Proto α β γ d → α → β → Fin d → Bool
  | _, .leaf _, _, _, i => Fin.elim0 i
  | _, .alice bit f t, x, y, i =>
      Fin.cases (bit x) (fun u => if bit x then t.trace x y u else f.trace x y u) i
  | _, .bob bit f t, x, y, i =>
      Fin.cases (bit y) (fun u => if bit y then t.trace x y u else f.trace x y u) i

def Proto.decode {α β γ : Type} : {d : ℕ} → Proto α β γ d → (Fin d → Bool) → γ
  | _, .leaf out, _ => out
  | _, .alice _ f t, w => if w 0 then t.decode (fun u => w u.succ) else f.decode (fun u => w u.succ)
  | _, .bob _ f t, w => if w 0 then t.decode (fun u => w u.succ) else f.decode (fun u => w u.succ)

lemma Proto.decode_trace {α β γ : Type} :
    ∀ {d : ℕ} (P : Proto α β γ d) (x : α) (y : β), P.decode (P.trace x y) = P.eval x y
  | _, .leaf _, _, _ => rfl
  | _, .alice bit f t, x, y => by
      simp only [Proto.decode, Proto.trace, Proto.eval, Fin.cases_zero, Fin.cases_succ]
      split_ifs <;> simp [Proto.decode_trace]
  | _, .bob bit f t, x, y => by
      simp only [Proto.decode, Proto.trace, Proto.eval, Fin.cases_zero, Fin.cases_succ]
      split_ifs <;> simp [Proto.decode_trace]

lemma Proto.trace_valid {α β γ : Type} :
    ∀ {d : ℕ} (P : Proto α β γ d) (t : Fin d) (w : Fin d → Bool),
      (∀ x y y', (∀ u < t, P.trace x y u = w u) → (∀ u < t, P.trace x y' u = w u) →
        P.trace x y t = P.trace x y' t) ∨
      (∀ x x' y, (∀ u < t, P.trace x y u = w u) → (∀ u < t, P.trace x' y u = w u) →
        P.trace x y t = P.trace x' y t)
  | _, .leaf _, i, _ => Fin.elim0 i
  | _, .alice bit f t, i, w => by
      refine Fin.cases ?_ ?_ i
      · left
        intro x y y' _ _
        simp [Proto.trace]
      · intro u
        have ih := Proto.trace_valid (if w 0 then t else f) u (fun v => w v.succ)
        cases hw0 : w 0
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at ih
          rcases ih with hA | hB
          · left
            intro x y y' hxy hxy'
            have hbx : bit x = false := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hbx, Bool.false_eq_true, ↓reduceIte]
            apply hA x y y'
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
            · intro v hv
              have hv' := hxy' v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
          · right
            intro x x' y hxy hx'y
            have hbx : bit x = false := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            have hbx' : bit x' = false := by
              have h0 := hx'y 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hbx, hbx', Bool.false_eq_true, ↓reduceIte]
            apply hB x x' y
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
            · intro v hv
              have hv' := hx'y v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx'] using hv'
        · simp only [hw0, ↓reduceIte] at ih
          rcases ih with hA | hB
          · left
            intro x y y' hxy hxy'
            have hbx : bit x = true := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hbx, ↓reduceIte]
            apply hA x y y'
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
            · intro v hv
              have hv' := hxy' v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
          · right
            intro x x' y hxy hx'y
            have hbx : bit x = true := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            have hbx' : bit x' = true := by
              have h0 := hx'y 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hbx, hbx', ↓reduceIte]
            apply hB x x' y
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx] using hv'
            · intro v hv
              have hv' := hx'y v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hbx'] using hv'
  | _, .bob bit f t, i, w => by
      refine Fin.cases ?_ ?_ i
      · right
        intro x x' y _ _
        simp [Proto.trace]
      · intro u
        have ih := Proto.trace_valid (if w 0 then t else f) u (fun v => w v.succ)
        cases hw0 : w 0
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at ih
          rcases ih with hA | hB
          · left
            intro x y y' hxy hxy'
            have hby : bit y = false := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            have hby' : bit y' = false := by
              have h0 := hxy' 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hby, hby', Bool.false_eq_true, ↓reduceIte]
            apply hA x y y'
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'
            · intro v hv
              have hv' := hxy' v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby'] using hv'
          · right
            intro x x' y hxy hx'y
            have hby : bit y = false := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hby, Bool.false_eq_true, ↓reduceIte]
            apply hB x x' y
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'
            · intro v hv
              have hv' := hx'y v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'
        · simp only [hw0, ↓reduceIte] at ih
          rcases ih with hA | hB
          · left
            intro x y y' hxy hxy'
            have hby : bit y = true := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            have hby' : bit y' = true := by
              have h0 := hxy' 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hby, hby', ↓reduceIte]
            apply hA x y y'
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'
            · intro v hv
              have hv' := hxy' v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby'] using hv'
          · right
            intro x x' y hxy hx'y
            have hby : bit y = true := by
              have h0 := hxy 0 (Fin.succ_pos u)
              simpa [Proto.trace, hw0] using h0
            simp only [Proto.trace, Fin.cases_succ, hby, ↓reduceIte]
            apply hB x x' y
            · intro v hv
              have hv' := hxy v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'
            · intro v hv
              have hv' := hx'y v.succ (Fin.succ_lt_succ_iff.mpr hv)
              simpa [Proto.trace, hby] using hv'

lemma mod_pow_succ_eq (v k : ℕ) :
    v % 2 ^ (k + 1) = 2 * ((v / 2) % 2 ^ k) + v % 2 := by
  have h1 : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
  have h2 : v / 2 = 2 ^ k * ((v / 2) / 2 ^ k) + (v / 2) % 2 ^ k := (Nat.div_add_mod (v / 2) (2 ^ k)).symm
  have hlt : 2 * ((v / 2) % 2 ^ k) + v % 2 < 2 ^ (k + 1) := by
    have ha : (v / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hb : v % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [pow_succ']
    omega
  have heq : v = 2 ^ (k + 1) * ((v / 2) / 2 ^ k) + (2 * ((v / 2) % 2 ^ k) + v % 2) := by
    rw [pow_succ']
    linarith
  conv_lhs => rw [heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

def Proto.aliceSend {α β γ : Type} {d : ℕ} :
    ∀ k : ℕ, (α → ℕ) → (ℕ → Proto α β γ d) → Proto α β γ (d + k)
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      Proto.alice (fun x => (val x % 2 == 1))
        (Proto.aliceSend k (fun x => val x / 2) (fun r => cont (2 * r)))
        (Proto.aliceSend k (fun x => val x / 2) (fun r => cont (2 * r + 1)))

lemma Proto.aliceSend_eval {α β γ : Type} {d : ℕ} :
    ∀ (k : ℕ) (val : α → ℕ) (cont : ℕ → Proto α β γ d) (x : α) (y : β),
      (Proto.aliceSend k val cont).eval x y = (cont (val x % 2 ^ k)).eval x y
  | 0, val, cont, x, y => by simp [Proto.aliceSend, Nat.mod_one]
  | k + 1, val, cont, x, y => by
      simp only [Proto.aliceSend, Proto.eval]
      have hm := mod_pow_succ_eq (val x) k
      have h2 : val x % 2 = 0 ∨ val x % 2 = 1 := by omega
      rcases h2 with h0 | h1
      · have hb : (val x % 2 == 1) = false := by simp [h0]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Proto.aliceSend_eval k, hm, h0, Nat.add_zero]
      · have hb : (val x % 2 == 1) = true := by simp [h1]
        rw [hb]
        simp only [↓reduceIte]
        rw [Proto.aliceSend_eval k, hm, h1]

def Proto.bobSend {α β γ : Type} {d : ℕ} :
    ∀ k : ℕ, (β → ℕ) → (ℕ → Proto α β γ d) → Proto α β γ (d + k)
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      Proto.bob (fun y => (val y % 2 == 1))
        (Proto.bobSend k (fun y => val y / 2) (fun r => cont (2 * r)))
        (Proto.bobSend k (fun y => val y / 2) (fun r => cont (2 * r + 1)))

lemma Proto.bobSend_eval {α β γ : Type} {d : ℕ} :
    ∀ (k : ℕ) (val : β → ℕ) (cont : ℕ → Proto α β γ d) (x : α) (y : β),
      (Proto.bobSend k val cont).eval x y = (cont (val y % 2 ^ k)).eval x y
  | 0, val, cont, x, y => by simp [Proto.bobSend, Nat.mod_one]
  | k + 1, val, cont, x, y => by
      simp only [Proto.bobSend, Proto.eval]
      have hm := mod_pow_succ_eq (val y) k
      have h2 : val y % 2 = 0 ∨ val y % 2 = 1 := by omega
      rcases h2 with h0 | h1
      · have hb : (val y % 2 == 1) = false := by simp [h0]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Proto.bobSend_eval k, hm, h0, Nat.add_zero]
      · have hb : (val y % 2 == 1) = true := by simp [h1]
        rw [hb]
        simp only [↓reduceIte]
        rw [Proto.bobSend_eval k, hm, h1]

def toFin (n : ℕ) (hn : 1 ≤ n) (v : ℕ) : Fin n :=
  if h : v < n then ⟨v, h⟩ else ⟨0, by omega⟩

lemma toFin_of_lt {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : toFin n hn (i : ℕ) = i := by
  simp [toFin, i.isLt]

def setToNat {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i : ℕ)

lemma setToNat_lt {n : ℕ} (S : Finset (Fin n)) : setToNat S < 2 ^ n := by
  have h1 : setToNat S ≤ ∑ i : Fin n, 2 ^ (i : ℕ) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : ∑ i : Fin n, 2 ^ (i : ℕ) = ∑ k ∈ Finset.range n, 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
  have h3 : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
    clear h1 h2 S
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ']
        omega
  exact lt_of_le_of_lt (h1.trans_eq h2) h3

lemma testBit_setToNat {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (setToNat S).testBit (j : ℕ) = decide (j ∈ S) := by
  classical
  have hsum_mod : ∀ (T : Finset (Fin n)),
      (∀ b ∈ T, b ≠ j) →
      ((∑ i ∈ T, 2 ^ (i : ℕ)) / 2 ^ (j : ℕ)) % 2 = 0 := by
    intro T hT
    let Tlo : Finset (Fin n) := T.filter (fun i : Fin n => (i : ℕ) < (j : ℕ))
    let Thi : Finset (Fin n) := T.filter (fun i : Fin n => (j : ℕ) < (i : ℕ))
    have hsplit : ∑ i ∈ T, 2 ^ (i : ℕ) =
        (∑ i ∈ Tlo, 2 ^ (i : ℕ)) + (∑ i ∈ Thi, 2 ^ (i : ℕ)) := by
      rw [← Finset.sum_union]
      · congr 1
        ext b
        simp only [Tlo, Thi, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb
          have hbj : (b : ℕ) ≠ (j : ℕ) := fun h => hT b hb (Fin.ext h)
          by_cases hlt : (b : ℕ) < (j : ℕ)
          · left; exact ⟨hb, hlt⟩
          · right; exact ⟨hb, by omega⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · rw [Finset.disjoint_filter]; intro b _ h1 h2; omega
    have hlo : ∑ i ∈ Tlo, 2 ^ (i : ℕ) < 2 ^ (j : ℕ) := by
      have hle : ∑ i ∈ Tlo, 2 ^ (i : ℕ) ≤ ∑ k ∈ Finset.range (j : ℕ), 2 ^ k := by
        calc ∑ i ∈ Tlo, 2 ^ (i : ℕ)
            = ∑ k ∈ Tlo.image Fin.val, 2 ^ k := by
                rw [Finset.sum_image (fun x _ y _ h => Fin.ext h)]
          _ ≤ ∑ k ∈ Finset.range (j : ℕ), 2 ^ k := by
                apply Finset.sum_le_sum_of_subset
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
      have hlt : ∑ k ∈ Finset.range (j : ℕ), 2 ^ k < 2 ^ (j : ℕ) := by
        clear hle hsplit Tlo Thi T hT
        induction (j : ℕ) with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, pow_succ']; omega
      omega
    have hhi : 2 ^ ((j : ℕ) + 1) ∣ ∑ i ∈ Thi, 2 ^ (i : ℕ) := by
      apply Finset.dvd_sum
      intro b hb
      have hjb : (j : ℕ) + 1 ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2
      exact Nat.pow_dvd_pow 2 hjb
    rcases hhi with ⟨q, hq⟩
    rw [hsplit, hq, pow_succ]
    have hpos : 0 < 2 ^ (j : ℕ) := by positivity
    have hdiv : (∑ i ∈ Tlo, 2 ^ (i : ℕ) + 2 ^ (j : ℕ) * 2 * q) / 2 ^ (j : ℕ) = 2 * q := by
      have hre : ∑ i ∈ Tlo, 2 ^ (i : ℕ) + 2 ^ (j : ℕ) * 2 * q =
          2 ^ (j : ℕ) * (2 * q) + ∑ i ∈ Tlo, 2 ^ (i : ℕ) := by ring
      rw [hre, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo, Nat.add_zero]
    rw [hdiv]
    omega
  by_cases hj : j ∈ S
  · simp only [hj, decide_true]
    have hsplit : setToNat S = 2 ^ (j : ℕ) + ∑ i ∈ S.erase j, 2 ^ (i : ℕ) := by
      unfold setToNat
      exact (Finset.add_sum_erase S (fun i => 2 ^ (i : ℕ)) hj).symm
    have h0 := hsum_mod (S.erase j) (fun a ha => (Finset.mem_erase.mp ha).1)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, hsplit]
    have hpos : 0 < 2 ^ (j : ℕ) := by positivity
    have hdiv : (2 ^ (j : ℕ) + ∑ i ∈ S.erase j, 2 ^ (i : ℕ)) / 2 ^ (j : ℕ) =
        1 + (∑ i ∈ S.erase j, 2 ^ (i : ℕ)) / 2 ^ (j : ℕ) := by
      have : 2 ^ (j : ℕ) + ∑ i ∈ S.erase j, 2 ^ (i : ℕ) =
          2 ^ (j : ℕ) * 1 + ∑ i ∈ S.erase j, 2 ^ (i : ℕ) := by ring
      rw [this, Nat.mul_add_div hpos]
    rw [hdiv]
    have hmod1 : (1 + (∑ i ∈ S.erase j, 2 ^ (i : ℕ)) / 2 ^ (j : ℕ)) % 2 = 1 := by omega
    simp [hmod1]
  · simp only [hj, decide_false]
    have h0 := hsum_mod S (fun a ha h => hj (h ▸ ha))
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    unfold setToNat
    simp [h0]

lemma setToNat_injective {n : ℕ} : Function.Injective (setToNat (n := n)) := by
  intro S T h
  ext j
  have h1 := congrArg (fun m => m.testBit (j : ℕ)) h
  rw [testBit_setToNat, testBit_setToNat] at h1
  simpa using h1

lemma prime_count_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ ((Finset.Icc 1 (2 * m)).filter Nat.Prime).card := by
  have hsum : 4 ^ m = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := by
    rw [Nat.sum_range_choose, show (4 : ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
  have hmid : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    rw [hsum]
    calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
            apply Finset.sum_le_sum
            intro k _
            have h := Nat.choose_le_middle k (2 * m)
            simpa [Nat.mul_div_cancel_left m (by omega : 0 < 2)] using h
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hch_ne : (2 * m).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  let Pr := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hpf_sub : ((2 * m).choose m).primeFactors ⊆ Pr := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ 2 * m := by
      have h1 : 1 ≤ ((2 * m).choose m).factorization p :=
        Nat.Prime.dvd_iff_one_le_factorization hprime hch_ne |>.mp hdvd
      have h2 : p ≤ p ^ ((2 * m).choose m).factorization p := by
        simpa [pow_one] using Nat.pow_le_pow_right hprime.pos h1
      have h3 : p ^ ((2 * m).choose m).factorization p ≤ 2 * m :=
        Nat.pow_factorization_choose_le (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime⟩
  have hch_le : (2 * m).choose m ≤ (2 * m) ^ Pr.card := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hch_ne]
    calc ∏ p ∈ ((2 * m).choose m).primeFactors, p ^ ((2 * m).choose m).factorization p
        ≤ ∏ _p ∈ ((2 * m).choose m).primeFactors, (2 * m) := by
            apply Finset.prod_le_prod
            intro p _
            exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ ((2 * m).choose m).primeFactors.card := by simp
      _ ≤ (2 * m) ^ Pr.card :=
            Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
  calc 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := hmid
    _ ≤ (2 * m + 1) * (2 * m) ^ Pr.card := Nat.mul_le_mul_left _ hch_le

lemma pow_two_ge_linear (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega

lemma exists_prime_mod_inj {n : ℕ} (hn : 2 ≤ n) (F : Finset ℕ)
    (hcard : F.card ≤ n) (hlt : ∀ a ∈ F, a < 2 ^ n) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * n ^ 5 ∧ ∀ a ∈ F, ∀ b ∈ F, a % p = b % p → a = b := by
  classical
  let pairs : Finset (ℕ × ℕ) := (F ×ˢ F).filter (fun ab => ab.1 < ab.2)
  let P : ℕ := ∏ ab ∈ pairs, (ab.2 - ab.1)
  have hP_pos : 0 < P := by
    apply Finset.prod_pos
    intro ab hab
    have hlt_ab : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    omega
  have hpairs_card : pairs.card ≤ n ^ 2 := by
    calc pairs.card ≤ (F ×ˢ F).card := Finset.card_filter_le _ _
      _ = F.card * F.card := Finset.card_product F F
      _ ≤ n * n := Nat.mul_le_mul hcard hcard
      _ = n ^ 2 := (sq n).symm
  have hP_lt : P < 2 ^ (n ^ 3) := by
    by_cases hempty : pairs = ∅
    · simp only [P, hempty, Finset.prod_empty]
      have hpos : 1 ≤ n ^ 3 := by nlinarith
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n ^ 3) := Nat.pow_le_pow_right (by omega) hpos
    · have hne : pairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have h1 : P < (2 ^ n) ^ pairs.card := by
        have hlt_each : ∀ ab ∈ pairs, ab.2 - ab.1 < 2 ^ n := by
          intro ab hab
          have hb : ab.2 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
          have hblt := hlt ab.2 hb
          omega
        have hprod_lt : ∀ (s : Finset (ℕ × ℕ)), s.Nonempty →
            (∀ ab ∈ s, ab.2 - ab.1 < 2 ^ n) →
            (∏ ab ∈ s, (ab.2 - ab.1)) < (2 ^ n) ^ s.card := by
          intro s
          induction s using Finset.induction with
          | empty => intro hs _; exact False.elim (Finset.not_nonempty_empty hs)
          | @insert a t ha ih =>
              intro _ hlt_t
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              have ha_lt : a.2 - a.1 < 2 ^ n := hlt_t a (Finset.mem_insert_self a t)
              by_cases ht : t = ∅
              · subst ht; simpa using ha_lt
              · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
                have iht := ih ht_ne (fun b hb => hlt_t b (Finset.mem_insert_of_mem hb))
                exact Nat.mul_lt_mul_of_lt_of_lt ha_lt iht
        exact hprod_lt pairs hne hlt_each
      calc P < (2 ^ n) ^ pairs.card := h1
        _ ≤ (2 ^ n) ^ (n ^ 2) := Nat.pow_le_pow_right (by positivity) hpairs_card
        _ = 2 ^ (n ^ 3) := by rw [← pow_mul]; congr 1; ring
  let m : ℕ := 8 * n ^ 5
  have hm : 1 ≤ m := by
    have : 1 ≤ n ^ 5 := Nat.one_le_pow 5 n (by omega)
    omega
  let Pr := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hex : ∃ p ∈ Pr, ¬ p ∣ P := by
    by_contra hall
    push Not at hall
    have hdvd : ∏ p ∈ Pr, p ∣ P := by
      apply Finset.prod_primes_dvd P
      · intro p hp
        exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2
      · exact hall
    have hprod_ge : 2 ^ Pr.card ≤ ∏ p ∈ Pr, p := by
      calc 2 ^ Pr.card = ∏ _p ∈ Pr, 2 := by simp
        _ ≤ ∏ p ∈ Pr, p := Finset.prod_le_prod (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
    have hprod_le : ∏ p ∈ Pr, p ≤ P := Nat.le_of_dvd hP_pos hdvd
    have hPr_lt : Pr.card < n ^ 3 := by
      by_contra hge
      push Not at hge
      have : 2 ^ (n ^ 3) ≤ 2 ^ Pr.card := Nat.pow_le_pow_right (by omega) hge
      omega
    have hlb := prime_count_lower_bound m hm
    have h2m_le : 2 * m + 1 ≤ 2 ^ (8 * n) := by
      have hlin : n ≤ 2 ^ n := pow_two_ge_linear n
      have hpow5 : n ^ 5 ≤ 2 ^ (5 * n) := by
        calc n ^ 5 ≤ (2 ^ n) ^ 5 := Nat.pow_le_pow_left hlin 5
          _ = 2 ^ (5 * n) := by rw [← pow_mul]; ring_nf
      have h16 : 16 * n ^ 5 + 1 ≤ 2 ^ (5 * n + 5) := by
        have hpos : 1 ≤ 2 ^ (5 * n) := Nat.one_le_pow _ 2 (by omega)
        have hstep : 16 * n ^ 5 + 1 ≤ 32 * 2 ^ (5 * n) := by omega
        calc 16 * n ^ 5 + 1 ≤ 32 * 2 ^ (5 * n) := hstep
          _ = 2 ^ 5 * 2 ^ (5 * n) := by norm_num
          _ = 2 ^ (5 * n + 5) := by rw [← pow_add]; ring_nf
      have hexp : 5 * n + 5 ≤ 8 * n := by omega
      calc 2 * m + 1 = 16 * n ^ 5 + 1 := by simp [m]; ring
        _ ≤ 2 ^ (5 * n + 5) := h16
        _ ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) hexp
    have hub : (2 * m + 1) * (2 * m) ^ Pr.card ≤ 2 ^ (8 * n ^ 4 + 8 * n) := by
      calc (2 * m + 1) * (2 * m) ^ Pr.card
          ≤ (2 * m + 1) * (2 * m + 1) ^ Pr.card :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (2 * m + 1) ^ (Pr.card + 1) := by rw [pow_succ']
        _ ≤ (2 * m + 1) ^ (n ^ 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ (8 * n)) ^ (n ^ 3 + 1) := Nat.pow_le_pow_left h2m_le _
        _ = 2 ^ (8 * n ^ 4 + 8 * n) := by rw [← pow_mul]; congr 1; ring
    have h4m : 4 ^ m = 2 ^ (16 * n ^ 5) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; simp [m]; ring
    have hcontra : 2 ^ (16 * n ^ 5) ≤ 2 ^ (8 * n ^ 4 + 8 * n) := by
      rw [← h4m]; exact le_trans hlb hub
    have hexp_le : 16 * n ^ 5 ≤ 8 * n ^ 4 + 8 * n :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcontra
    have hgt : 8 * n ^ 4 + 8 * n < 16 * n ^ 5 := by
      have hn4 : n ≤ n ^ 4 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hn5 : 2 * n ^ 4 ≤ n ^ 5 := by
        calc 2 * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn
          _ = n ^ 5 := by ring
      nlinarith
    omega
  obtain ⟨p, hpPr, hndvd⟩ := hex
  have hp_mem := Finset.mem_filter.mp hpPr
  have hp_icc := Finset.mem_Icc.mp hp_mem.1
  refine ⟨p, hp_icc.1, by simpa [m, (by ring : 2 * (8 * n ^ 5) = 16 * n ^ 5)] using hp_icc.2, ?_⟩
  intro a ha b hb hmod
  by_contra hne
  have hlt_or : a < b ∨ b < a := Nat.lt_or_gt_of_ne hne
  rcases hlt_or with hab | hba
  · have hmem : (a, b) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hdvd_diff : p ∣ b - a := (Nat.modEq_iff_dvd' (le_of_lt hab)).mp hmod
    exact hndvd (dvd_trans hdvd_diff (Finset.dvd_prod_of_mem _ hmem))
  · have hmem : (b, a) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩
    have hdvd_diff : p ∣ a - b := (Nat.modEq_iff_dvd' (le_of_lt hba)).mp hmod.symm
    exact hndvd (dvd_trans hdvd_diff (Finset.dvd_prod_of_mem _ hmem))

noncomputable def matroidCl {n : ℕ} (r : Finset (Fin n) → ℕ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j : Fin n => r (insert j S) = r S)

noncomputable def matroidColoop {n : ℕ} (r : Finset (Fin n) → ℕ) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact x.filter (fun e : Fin n => r (x.erase e) < r x)

lemma matroid_closure_eq_of_subset_rank_eq {n : ℕ} (r : Finset (Fin n) → ℕ)
    (hmono : ∀ S T : Finset (Fin n), S ⊆ T → r S ≤ r T)
    (hsubm : ∀ S T : Finset (Fin n), r (S ∪ T) + r (S ∩ T) ≤ r S + r T)
    {z y : Finset (Fin n)} (hzy : z ⊆ y) (hreq : r z = r y) :
    matroidCl r z = matroidCl r y := by
  classical
  ext j
  simp only [matroidCl, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hjz
    have hsm := hsubm (insert j z) y
    have hunion : insert j z ∪ y = insert j y := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | haz) | hay)
        · left; rfl
        · right; exact hzy haz
        · right; exact hay
      · rintro (rfl | hay)
        · left; left; rfl
        · right; exact hay
    have hinter : z ⊆ insert j z ∩ y :=
      Finset.subset_inter (Finset.subset_insert j z) hzy
    have h1 : r z ≤ r (insert j z ∩ y) := hmono z _ hinter
    have h2 : r y ≤ r (insert j y) := hmono y (insert j y) (Finset.subset_insert j y)
    rw [hunion, hjz] at hsm
    omega
  · intro hjy
    have h1 : r z ≤ r (insert j z) := hmono z (insert j z) (Finset.subset_insert j z)
    have h2 : r (insert j z) ≤ r (insert j y) := hmono _ _ (Finset.insert_subset_insert j hzy)
    omega

lemma matroid_coloop_and_closure {n θ : ℕ} (r : Finset (Fin n) → ℕ)
    (hcard : ∀ S : Finset (Fin n), r S ≤ S.card)
    (hmono : ∀ S T : Finset (Fin n), S ⊆ T → r S ≤ r T)
    (hsubm : ∀ S T : Finset (Fin n), r (S ∪ T) + r (S ∩ T) ≤ r S + r T)
    {x y : Finset (Fin n)} {i₀ : Fin n}
    (hrx : θ ≤ r x) (hry : ¬ θ ≤ r y) (hdiff : x \ y = {i₀}) :
    i₀ ∈ matroidColoop r x ∧
    matroidCl r (x.erase i₀) = matroidCl r y ∧
    (∀ e₁ ∈ matroidColoop r x, ∀ e₂ ∈ matroidColoop r x,
      matroidCl r (x.erase e₁) = matroidCl r (x.erase e₂) → e₁ = e₂) := by
  classical
  have hi₀_mem : i₀ ∈ x \ y := by rw [hdiff]; exact Finset.mem_singleton_self i₀
  have hi₀_x : i₀ ∈ x := (Finset.mem_sdiff.mp hi₀_mem).1
  have hz_sub_y : x.erase i₀ ⊆ y := by
    intro a ha
    have hax : a ∈ x := (Finset.mem_erase.mp ha).2
    have hane : a ≠ i₀ := (Finset.mem_erase.mp ha).1
    by_contra hany
    have had : a ∈ x \ y := Finset.mem_sdiff.mpr ⟨hax, hany⟩
    rw [hdiff, Finset.mem_singleton] at had
    exact hane had
  have hrz_le : r (x.erase i₀) ≤ r y := hmono _ _ hz_sub_y
  have hsm := hsubm (x.erase i₀) {i₀}
  have hunion : x.erase i₀ ∪ {i₀} = x := by
    ext a
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨_, hax⟩ | rfl)
      · exact hax
      · exact hi₀_x
    · intro hax
      by_cases h : a = i₀
      · right; exact h
      · left; exact ⟨h, hax⟩
  have hsing : r {i₀} ≤ 1 := by simpa using hcard {i₀}
  rw [hunion] at hsm
  have hrz_eq : r (x.erase i₀) = r y := by omega
  have hi₀_col : i₀ ∈ matroidColoop r x := by
    simp only [matroidColoop, Finset.mem_filter]
    exact ⟨hi₀_x, by omega⟩
  have hcl_eq : matroidCl r (x.erase i₀) = matroidCl r y :=
    matroid_closure_eq_of_subset_rank_eq r hmono hsubm hz_sub_y hrz_eq
  refine ⟨hi₀_col, hcl_eq, ?_⟩
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  have he₁_f := Finset.mem_filter.mp he₁
  have he₁_in_er2 : e₁ ∈ x.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁_f.1⟩
  have he₁_in_cl2 : e₁ ∈ matroidCl r (x.erase e₂) := by
    simp only [matroidCl, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.insert_eq_of_mem he₁_in_er2]
  have he₁_in_cl1 : e₁ ∈ matroidCl r (x.erase e₁) := by rw [heq]; exact he₁_in_cl2
  simp only [matroidCl, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.insert_erase he₁_f.1] at he₁_in_cl1
  omega

end PEqualNP.Outside.L_clb_750_aux

theorem PEqualNP.Outside.L_clb_750 : ∃ C : ℕ, ∀ (n θ l g : ℕ) (r : Finset (Fin n) → ℕ), 1 ≤ n → 1 ≤ g →
  (∀ S : Finset (Fin n), r S ≤ S.card) → (∀ S T : Finset (Fin n), S ⊆ T → r S ≤ r T) →
  (∀ S T : Finset (Fin n), r (S ∪ T) + r (S ∩ T) ≤ r S + r T) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ C * Nat.log 2 n ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → θ ≤ r x → ¬ θ ≤ r y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  open PEqualNP.Outside.L_clb_750_aux in
  refine ⟨32, ?_⟩
  intro n θ l g r hn hg hcard hmono hsubm
  classical
  by_cases hn1 : n = 1
  · refine ⟨0, fun _ _ i => Fin.elim0 i, fun _ => ⟨0, by omega⟩, Nat.zero_le _, ?_, ?_⟩
    · intro t; exact Fin.elim0 t
    · intro x y _ _ _ _ hdiff_card
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hi₀_mem : i₀ ∈ x \ y := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      have h0 : (⟨0, by omega⟩ : Fin n) = i₀ := Fin.ext (by omega)
      rw [h0]
      exact Finset.mem_sdiff.mp hi₀_mem
  · have hn2 : 2 ≤ n := by omega
    let kP : ℕ := Nat.clog 2 (16 * n ^ 5 + 1)
    let kN : ℕ := Nat.clog 2 n
    have hlog_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by omega)
    have hn_lt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hkN_le : kN ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt hn_lt_pow)
    have hkP_le : kP ≤ 5 * Nat.log 2 n + 10 := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      have hpow5 : n ^ 5 ≤ 2 ^ (5 * Nat.log 2 n + 5) := by
        calc n ^ 5 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 5 := Nat.pow_le_pow_left (le_of_lt hn_lt_pow) 5
          _ = 2 ^ (5 * Nat.log 2 n + 5) := by rw [← pow_mul]; ring_nf
      have hpos : 1 ≤ 2 ^ (5 * Nat.log 2 n + 5) := Nat.one_le_pow _ 2 (by omega)
      calc 16 * n ^ 5 + 1 ≤ 32 * 2 ^ (5 * Nat.log 2 n + 5) := by omega
        _ = 2 ^ 5 * 2 ^ (5 * Nat.log 2 n + 5) := by norm_num
        _ = 2 ^ (5 * Nat.log 2 n + 10) := by rw [← pow_add]; ring_nf
    have hd_le : ((0 + kN) + kP) + kP ≤ 32 * Nat.log 2 n := by omega
    have hkP_pow : 16 * n ^ 5 + 1 ≤ 2 ^ kP := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hkN_pow : n ≤ 2 ^ kN := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    let candSet : Finset (Fin n) → Finset ℕ := fun x =>
      (matroidColoop r x).image (fun e => setToNat (matroidCl r (x.erase e)))
    have hcand_ex : ∀ x : Finset (Fin n),
        ∃ p : ℕ, 1 ≤ p ∧ p ≤ 16 * n ^ 5 ∧
          ∀ a ∈ candSet x, ∀ b ∈ candSet x, a % p = b % p → a = b := by
      intro x
      apply exists_prime_mod_inj hn2 (candSet x)
      · calc (candSet x).card ≤ (matroidColoop r x).card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨e, _, rfl⟩
        exact setToNat_lt _
    let pickP : Finset (Fin n) → ℕ := fun x => Classical.choose (hcand_ex x)
    let pickE : Finset (Fin n) → ℕ → ℕ → ℕ := fun x p rem =>
      if h : ∃ e ∈ matroidColoop r x, setToNat (matroidCl r (x.erase e)) % p = rem then
        (Classical.choose h).val
      else 0
    let P : Proto (Finset (Fin n)) (Finset (Fin n)) (Fin n) (((0 + kN) + kP) + kP) :=
      Proto.aliceSend kP pickP fun p =>
        Proto.bobSend kP (fun y => setToNat (matroidCl r y) % p) fun rem =>
          Proto.aliceSend kN (fun x => pickE x p rem) fun e =>
            Proto.leaf (toFin n hn e)
    refine ⟨((0 + kN) + kP) + kP, P.trace, P.decode, hd_le, P.trace_valid, ?_⟩
    intro x y _ _ hrx hry hdiff_card
    rw [P.decode_trace]
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hi₀_mem : i₀ ∈ x \ y := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    have hmc := matroid_coloop_and_closure r hcard hmono hsubm hrx hry hi₀_eq
    have hp_spec := Classical.choose_spec (hcand_ex x)
    have hp1 : 1 ≤ pickP x := hp_spec.1
    have hp2 : pickP x ≤ 16 * n ^ 5 := hp_spec.2.1
    have hp_lt : pickP x < 2 ^ kP := by omega
    have hrem_lt : setToNat (matroidCl r y) % pickP x < 2 ^ kP := by
      have h1 : setToNat (matroidCl r y) % pickP x < pickP x := Nat.mod_lt _ (by omega)
      omega
    have hexE : ∃ e ∈ matroidColoop r x,
        setToNat (matroidCl r (x.erase e)) % pickP x = setToNat (matroidCl r y) % pickP x :=
      ⟨i₀, hmc.1, by rw [hmc.2.1]⟩
    have hpickE : pickE x (pickP x) (setToNat (matroidCl r y) % pickP x) = (i₀ : ℕ) := by
      simp only [pickE, hexE, ↓reduceDIte]
      have hcs := Classical.choose_spec hexE
      set e1 := Classical.choose hexE
      have ha1 : setToNat (matroidCl r (x.erase e1)) ∈ candSet x :=
        Finset.mem_image.mpr ⟨e1, hcs.1, rfl⟩
      have ha0 : setToNat (matroidCl r (x.erase i₀)) ∈ candSet x :=
        Finset.mem_image.mpr ⟨i₀, hmc.1, rfl⟩
      have hmod_eq : setToNat (matroidCl r (x.erase e1)) % pickP x =
          setToNat (matroidCl r (x.erase i₀)) % pickP x := by
        rw [hcs.2, hmc.2.1]
      have hnat_eq := hp_spec.2.2 _ ha1 _ ha0 hmod_eq
      have hcl_eq := setToNat_injective hnat_eq
      have he_eq := hmc.2.2 e1 hcs.1 i₀ hmc.1 hcl_eq
      exact congrArg Fin.val he_eq
    have heval : P.eval x y = i₀ := by
      simp only [P, Proto.aliceSend_eval, Proto.bobSend_eval, Proto.eval]
      rw [Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hrem_lt, hpickE,
          Nat.mod_eq_of_lt (lt_of_lt_of_le i₀.isLt hkN_pow), toFin_of_lt]
    rw [heval]
    exact Finset.mem_sdiff.mp hi₀_mem
