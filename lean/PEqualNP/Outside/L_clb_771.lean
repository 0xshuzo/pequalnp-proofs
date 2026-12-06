import Mathlib

namespace PEqualNP.Outside.L_clb_771

private inductive BTree (n : ℕ)
  | leaf (v : Fin n) (s : Bool)
  | node (isAnd : Bool) (l r : BTree n)

private def BTree.eval {n : ℕ} (S : Finset (Fin n)) : BTree n → Bool
  | .leaf v s => decide (v ∈ S) == s
  | .node true l r => l.eval S && r.eval S
  | .node false l r => l.eval S || r.eval S

private def BTree.FullOfDepth {n : ℕ} : ℕ → BTree n → Prop
  | 0, .leaf _ _ => True
  | d + 1, .node _ l r => l.FullOfDepth d ∧ r.FullOfDepth d
  | _, _ => False

private def BTree.atIdx {n : ℕ} (t : BTree n) : ℕ → ℕ → BTree n
  | 0, _ => t
  | k + 1, j =>
      match t.atIdx k (j / 2) with
      | .node _ l r => if j % 2 = 0 then l else r
      | x => x

private lemma BTree.atIdx_full {n : ℕ} {D : ℕ} {t : BTree n} (ht : t.FullOfDepth D) :
    ∀ k ≤ D, ∀ j : ℕ, (t.atIdx k j).FullOfDepth (D - k) := by
  intro k
  induction k with
  | zero =>
      intro _ j
      simpa [BTree.atIdx] using ht
  | succ k ih =>
      intro hk j
      have hprev : (t.atIdx k (j / 2)).FullOfDepth (D - k) := ih (by omega) (j / 2)
      have hsub : D - k = (D - (k + 1)) + 1 := by omega
      rw [hsub] at hprev
      cases hm : t.atIdx k (j / 2) with
      | leaf v s =>
          rw [hm] at hprev
          simp [BTree.FullOfDepth] at hprev
      | node b l r =>
          rw [hm] at hprev
          simp only [BTree.FullOfDepth] at hprev
          simp only [BTree.atIdx, hm]
          split_ifs
          · exact hprev.1
          · exact hprev.2

private def BTree.nodeAt {n : ℕ} (t : BTree n) (j : ℕ) : BTree n :=
  t.atIdx (Nat.log 2 j) j

private lemma log2_two_mul {j : ℕ} (hj : 1 ≤ j) : Nat.log 2 (2 * j) = Nat.log 2 j + 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  have hlo : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hhi : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega

private lemma log2_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) :
    Nat.log 2 (2 * j + 1) = Nat.log 2 j + 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  have hlo : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hhi : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega

private lemma embed_btree {n D : ℕ} (hn : 1 ≤ n) (t : BTree n) (ht : t.FullOfDepth D) :
    ∃ (op sgn : ℕ → Prop) (lit : ℕ → Fin n) (val : Finset (Fin n) → ℕ → Prop),
      (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
        (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
          (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) ∧
      (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
        (val S j ↔ (lit j ∈ S ↔ sgn j))) ∧
      (∀ S : Finset (Fin n), val S 1 ↔ t.eval S = true) := by
  let op : ℕ → Prop := fun j =>
    match t.nodeAt j with
    | .node true _ _ => True
    | _ => False
  let lit : ℕ → Fin n := fun j =>
    match t.nodeAt j with
    | .leaf v _ => v
    | _ => ⟨0, hn⟩
  let sgn : ℕ → Prop := fun j =>
    match t.nodeAt j with
    | .leaf _ true => True
    | _ => False
  let val : Finset (Fin n) → ℕ → Prop := fun S j => (t.nodeAt j).eval S = true
  refine ⟨op, sgn, lit, val, ?_, ?_, ?_⟩
  · intro S j hj1 hjD
    have hlog : Nat.log 2 j < D := Nat.log_lt_of_lt_pow (by omega) hjD
    have hfull : (t.nodeAt j).FullOfDepth (D - Nat.log 2 j) :=
      BTree.atIdx_full ht (Nat.log 2 j) (by omega) j
    have hsub : D - Nat.log 2 j = (D - Nat.log 2 j - 1) + 1 := by omega
    rw [hsub] at hfull
    have hleft : t.nodeAt (2 * j) =
        match t.nodeAt j with | .node _ l _ => l | x => x := by
      simp only [BTree.nodeAt, log2_two_mul hj1, BTree.atIdx]
      have hdiv : 2 * j / 2 = j := by omega
      have hmod : 2 * j % 2 = 0 := by omega
      rw [hdiv, hmod]
      cases t.atIdx (Nat.log 2 j) j <;> simp
    have hright : t.nodeAt (2 * j + 1) =
        match t.nodeAt j with | .node _ _ r => r | x => x := by
      simp only [BTree.nodeAt, log2_two_mul_add_one hj1, BTree.atIdx]
      have hdiv : (2 * j + 1) / 2 = j := by omega
      have hmod : (2 * j + 1) % 2 = 1 := by omega
      rw [hdiv, hmod]
      cases t.atIdx (Nat.log 2 j) j <;> simp
    cases hnode : t.nodeAt j with
    | leaf v s =>
        rw [hnode] at hfull
        simp [BTree.FullOfDepth] at hfull
    | node b l r =>
        rw [hnode] at hleft hright
        cases b
        · simp [val, op, hnode, hleft, hright, BTree.eval]
        · simp [val, op, hnode, hleft, hright, BTree.eval]
  · intro S j hjlo hjhi
    have hj1 : 1 ≤ j := by
      have : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by norm_num)
      omega
    have hlog : Nat.log 2 j = D := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      exact ⟨hjlo, hjhi⟩
    have hfull : (t.nodeAt j).FullOfDepth 0 := by
      have h := BTree.atIdx_full ht (Nat.log 2 j) (by omega) j
      simpa [BTree.nodeAt, hlog] using h
    cases hnode : t.nodeAt j with
    | node b l r =>
        rw [hnode] at hfull
        simp [BTree.FullOfDepth] at hfull
    | leaf v s =>
        cases s
        · simp [val, lit, sgn, hnode, BTree.eval]
        · simp [val, lit, sgn, hnode, BTree.eval]
  · intro S
    simp [val, BTree.nodeAt, BTree.atIdx]

private noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sqrt5_bounds : (11 : ℝ) / 5 < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma phi_bounds : (3 : ℝ) / 5 < phi ∧ phi < 5 / 8 := by
  have ⟨h1, h2⟩ := sqrt5_bounds
  unfold phi
  constructor <;> linarith

private lemma phi_sq : phi ^ 2 = 1 - phi := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  nlinarith

private def amp (p : ℝ) : ℝ := 2 * p ^ 2 - p ^ 4

private lemma amp_eq (p : ℝ) : amp p = 1 - (1 - p ^ 2) ^ 2 := by
  unfold amp; ring

private lemma amp_phi : amp phi = phi := by
  have h := phi_sq
  unfold amp
  nlinarith

private lemma amp_mem_Icc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ amp p ∧ amp p ≤ 1 := by
  rw [amp_eq]
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hp20 : 0 ≤ p ^ 2 := sq_nonneg p
  have hsq : (1 - p ^ 2) ^ 2 ≤ 1 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (1 - p ^ 2)]

private lemma amp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    amp a ≤ amp b := by
  rw [amp_eq, amp_eq]
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

private lemma amp_iter_mem_Icc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ m : ℕ, 0 ≤ amp^[m] p ∧ amp^[m] p ≤ 1 := by
  intro m
  induction m with
  | zero => exact ⟨h0, h1⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact amp_mem_Icc ih.1 ih.2

private lemma amp_iter_ge_phi {p : ℝ} (hlo : phi ≤ p) (hhi : p ≤ 1) :
    ∀ m : ℕ, phi ≤ amp^[m] p ∧ amp^[m] p ≤ 1 := by
  intro m
  have hphi0 : 0 ≤ phi := by linarith [phi_bounds.1]
  induction m with
  | zero => exact ⟨hlo, hhi⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, (amp_mem_Icc (by linarith [ih.1, hphi0]) ih.2).2⟩
      calc phi = amp phi := amp_phi.symm
        _ ≤ amp (amp^[m] p) := amp_mono hphi0 ih.1 ih.2

private lemma amp_iter_le_phi {p : ℝ} (hlo : 0 ≤ p) (hhi : p ≤ phi) :
    ∀ m : ℕ, 0 ≤ amp^[m] p ∧ amp^[m] p ≤ phi := by
  intro m
  have hphi1 : phi ≤ 1 := by linarith [phi_bounds.2]
  induction m with
  | zero => exact ⟨hlo, hhi⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(amp_mem_Icc ih.1 (by linarith [ih.2, hphi1])).1, ?_⟩
      calc amp (amp^[m] p) ≤ amp phi := amp_mono ih.1 ih.2 hphi1
        _ = phi := amp_phi

private lemma amp_sub_phi (p : ℝ) :
    amp p - phi = (p - phi) * ((p + phi) * (2 - p ^ 2 - phi ^ 2)) := by
  have h := amp_phi
  unfold amp at h ⊢
  nlinarith

private lemma mult_ge_eleven_tenths {p : ℝ} (hlo : (1 : ℝ) / 3 ≤ p) (hhi : p ≤ 7 / 8) :
    (11 : ℝ) / 10 ≤ (p + phi) * (2 - p ^ 2 - phi ^ 2) := by
  have ⟨hph1, hph2⟩ := phi_bounds
  have hpsq : phi ^ 2 = 1 - phi := phi_sq
  have hpsq_hi : phi ^ 2 < 2 / 5 := by linarith
  by_cases h1 : p ≤ 3 / 5
  · have hA : (14 : ℝ) / 15 ≤ p + phi := by linarith
    have hB : (31 : ℝ) / 25 ≤ 2 - p ^ 2 - phi ^ 2 := by nlinarith
    nlinarith
  · by_cases h2 : p ≤ 3 / 4
    · have hA : (6 : ℝ) / 5 ≤ p + phi := by linarith
      have hB : (83 : ℝ) / 80 ≤ 2 - p ^ 2 - phi ^ 2 := by nlinarith
      nlinarith
    · have hA : (27 : ℝ) / 20 ≤ p + phi := by linarith
      have hB : (267 : ℝ) / 320 ≤ 2 - p ^ 2 - phi ^ 2 := by nlinarith
      nlinarith

private lemma amp_iter_upper_escape {p : ℝ} (hlo : phi ≤ p) (hhi : p ≤ 1) :
    ∀ m : ℕ, 7 / 8 < amp^[m] p ∨ ((11 : ℝ) / 10) ^ m * (p - phi) ≤ amp^[m] p - phi := by
  intro m
  induction m with
  | zero => right; simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hmem := amp_iter_ge_phi hlo hhi m
      rcases ih with hgt | hgrow
      · left
        have h78 : (7 : ℝ) / 8 < amp (7 / 8) := by unfold amp; norm_num
        have hmon : amp (7 / 8) ≤ amp (amp^[m] p) :=
          amp_mono (by norm_num) (le_of_lt hgt) hmem.2
        linarith
      · by_cases hcur : 7 / 8 < amp^[m] p
        · left
          have h78 : (7 : ℝ) / 8 < amp (7 / 8) := by unfold amp; norm_num
          have hmon : amp (7 / 8) ≤ amp (amp^[m] p) :=
            amp_mono (by norm_num) (le_of_lt hcur) hmem.2
          linarith
        · right
          have hle : amp^[m] p ≤ 7 / 8 := not_lt.mp hcur
          have hge13 : (1 : ℝ) / 3 ≤ amp^[m] p := by linarith [phi_bounds.1, hmem.1]
          have hm11 := mult_ge_eleven_tenths hge13 hle
          have hstep := amp_sub_phi (amp^[m] p)
          have hnonneg : 0 ≤ amp^[m] p - phi := by linarith [hmem.1]
          have h1 : (11 : ℝ) / 10 * (amp^[m] p - phi) ≤ amp (amp^[m] p) - phi := by
            rw [hstep]
            nlinarith
          rw [pow_succ']
          nlinarith

private lemma amp_iter_lower_escape {p : ℝ} (hlo : 0 ≤ p) (hhi : p ≤ phi) :
    ∀ m : ℕ, amp^[m] p < 1 / 3 ∨ ((11 : ℝ) / 10) ^ m * (phi - p) ≤ phi - amp^[m] p := by
  intro m
  induction m with
  | zero => right; simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hmem := amp_iter_le_phi hlo hhi m
      rcases ih with hlt | hgrow
      · left
        have h13 : amp (1 / 3) < (1 : ℝ) / 3 := by unfold amp; norm_num
        have hmon : amp (amp^[m] p) ≤ amp (1 / 3) :=
          amp_mono hmem.1 (le_of_lt hlt) (by norm_num)
        linarith
      · by_cases hcur : amp^[m] p < 1 / 3
        · left
          have h13 : amp (1 / 3) < (1 : ℝ) / 3 := by unfold amp; norm_num
          have hmon : amp (amp^[m] p) ≤ amp (1 / 3) :=
            amp_mono hmem.1 (le_of_lt hcur) (by norm_num)
          linarith
        · right
          have hge : (1 : ℝ) / 3 ≤ amp^[m] p := not_lt.mp hcur
          have hle78 : amp^[m] p ≤ 7 / 8 := by linarith [phi_bounds.2, hmem.2]
          have hm11 := mult_ge_eleven_tenths hge hle78
          have hstep := amp_sub_phi (amp^[m] p)
          have hnonneg : 0 ≤ phi - amp^[m] p := by linarith [hmem.2]
          have h1 : (11 : ℝ) / 10 * (phi - amp^[m] p) ≤ phi - amp (amp^[m] p) := by
            nlinarith
          rw [pow_succ']
          nlinarith

private lemma amp_iter_lower_tail {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1 / 4) :
    ∀ k : ℕ, amp^[k] p ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]; linarith
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hnonneg : 0 ≤ amp^[k] p := (amp_iter_mem_Icc h0 (by linarith) k).1
      have hamp : amp (amp^[k] p) ≤ 2 * (amp^[k] p) ^ 2 := by
        change 2 * (amp^[k] p) ^ 2 - (amp^[k] p) ^ 4 ≤ 2 * (amp^[k] p) ^ 2
        have : 0 ≤ (amp^[k] p) ^ 4 := by positivity
        linarith
      have hsq : (amp^[k] p) ^ 2 ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := by
        nlinarith
      have hpow : 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ (k + 1)) := by
        have h2 : (1 / 2 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
        rw [h2]; ring
      linarith

private lemma amp_iter_upper_tail {p : ℝ} (hp : 7 / 8 ≤ p) (h1 : p ≤ 1) :
    ∀ k : ℕ, 1 - amp^[k] p ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]; linarith
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := amp_iter_mem_Icc (by linarith) h1 k
      have hamp : 1 - amp (amp^[k] p) ≤ 4 * (1 - amp^[k] p) ^ 2 := by
        rw [amp_eq]
        have hfac : (1 - (amp^[k] p) ^ 2) ^ 2 =
            (1 - amp^[k] p) ^ 2 * (1 + amp^[k] p) ^ 2 := by ring
        have hle4 : (1 + amp^[k] p) ^ 2 ≤ 4 := by nlinarith [hmem.1, hmem.2]
        have hsq0 : 0 ≤ (1 - amp^[k] p) ^ 2 := sq_nonneg _
        nlinarith
      have hq0 : 0 ≤ 1 - amp^[k] p := by linarith [hmem.2]
      have hsq : (1 - amp^[k] p) ^ 2 ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := by
        nlinarith
      have hpow : 4 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 =
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ (k + 1)) := by
        have h2 : (1 / 2 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
        rw [h2]; ring
      linarith

private inductive Sample (n : ℕ) : ℕ → Type
  | base (i : Fin (n + 2)) : Sample n 0
  | step {r : ℕ} (a b c d : Sample n r) : Sample n (r + 1)

private def atom (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 2)) : BTree n :=
  if h : i.val < n then
    .node false (.leaf ⟨i.val, h⟩ false) (.leaf ⟨i.val, h⟩ false)
  else if i.val = n then
    .node false (.leaf ⟨0, hn⟩ true) (.leaf ⟨0, hn⟩ false)
  else
    .node true (.leaf ⟨0, hn⟩ true) (.leaf ⟨0, hn⟩ false)

private lemma atom_full (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 2)) :
    (atom n hn i).FullOfDepth 1 := by
  unfold atom
  split_ifs <;> simp [BTree.FullOfDepth]

private lemma atom_eval_lt (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (i : Fin (n + 2))
    (h : i.val < n) : (atom n hn i).eval S = decide (⟨i.val, h⟩ ∉ S) := by
  unfold atom
  rw [dif_pos h]
  simp [BTree.eval]

private lemma atom_eval_true (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (i : Fin (n + 2))
    (h : i.val = n) : (atom n hn i).eval S = true := by
  unfold atom
  have hlt : ¬ i.val < n := by omega
  rw [dif_neg hlt, if_pos h]
  simp [BTree.eval]

private lemma atom_eval_false (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) (i : Fin (n + 2))
    (h : i.val = n + 1) : (atom n hn i).eval S = false := by
  unfold atom
  have hlt : ¬ i.val < n := by omega
  have hne : i.val ≠ n := by omega
  rw [dif_neg hlt, if_neg hne]
  simp [BTree.eval]

private def Sample.toBTree {n : ℕ} (hn : 1 ≤ n) : {r : ℕ} → Sample n r → BTree n
  | 0, .base i => atom n hn i
  | _ + 1, .step a b c d =>
      .node false (.node true (a.toBTree hn) (b.toBTree hn))
                  (.node true (c.toBTree hn) (d.toBTree hn))

private lemma Sample.toBTree_full {n : ℕ} (hn : 1 ≤ n) :
    ∀ {r : ℕ} (s : Sample n r), (s.toBTree hn).FullOfDepth (2 * r + 1)
  | 0, .base i => atom_full n hn i
  | r + 1, .step a b c d => by
      change (BTree.node false (BTree.node true (a.toBTree hn) (b.toBTree hn))
        (BTree.node true (c.toBTree hn) (d.toBTree hn))).FullOfDepth ((2 * r + 1) + 1 + 1)
      simp only [BTree.FullOfDepth]
      exact ⟨⟨a.toBTree_full hn, b.toBTree_full hn⟩, ⟨c.toBTree_full hn, d.toBTree_full hn⟩⟩

private def avg {n : ℕ} (w : Fin (n + 2) → ℝ) : {r : ℕ} → (Sample n r → ℝ) → ℝ
  | 0, F => ∑ i : Fin (n + 2), w i * F (.base i)
  | _ + 1, F =>
      avg w (fun a => avg w (fun b => avg w (fun c => avg w (fun d => F (.step a b c d)))))

private lemma avg_const {n : ℕ} {w : Fin (n + 2) → ℝ} (hsum : ∑ i, w i = 1) :
    ∀ {r : ℕ} (c : ℝ), avg w (r := r) (fun _ => c) = c
  | 0, c => by
      simp only [avg, ← Finset.sum_mul, hsum, one_mul]
  | r + 1, c => by
      simp only [avg, avg_const hsum]

private lemma avg_add {n : ℕ} {w : Fin (n + 2) → ℝ} :
    ∀ {r : ℕ} (F G : Sample n r → ℝ),
      avg w (fun s => F s + G s) = avg w F + avg w G
  | 0, F, G => by
      simp only [avg, mul_add, Finset.sum_add_distrib]
  | r + 1, F, G => by
      simp only [avg, avg_add]

private lemma avg_sub {n : ℕ} {w : Fin (n + 2) → ℝ} :
    ∀ {r : ℕ} (F G : Sample n r → ℝ),
      avg w (fun s => F s - G s) = avg w F - avg w G
  | 0, F, G => by
      simp only [avg, mul_sub, Finset.sum_sub_distrib]
  | r + 1, F, G => by
      simp only [avg, avg_sub]

private lemma avg_mul_const {n : ℕ} {w : Fin (n + 2) → ℝ} :
    ∀ {r : ℕ} (c : ℝ) (F : Sample n r → ℝ),
      avg w (fun s => c * F s) = c * avg w F
  | 0, c, F => by
      simp only [avg, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
  | r + 1, c, F => by
      simp only [avg, avg_mul_const]

private lemma avg_const_mul {n : ℕ} {w : Fin (n + 2) → ℝ} :
    ∀ {r : ℕ} (F : Sample n r → ℝ) (c : ℝ),
      avg w (fun s => F s * c) = avg w F * c := by
  intro r F c
  simpa [mul_comm] using avg_mul_const (w := w) c F

private lemma avg_mono {n : ℕ} {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ {r : ℕ} {F G : Sample n r → ℝ}, (∀ s, F s ≤ G s) → avg w F ≤ avg w G
  | 0, F, G, hFG => by
      simp only [avg]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hFG _) (hw i))
  | r + 1, F, G, hFG => by
      simp only [avg]
      refine avg_mono hw (fun a => avg_mono hw (fun b => avg_mono hw (fun c =>
        avg_mono hw (fun d => hFG (.step a b c d)))))

private lemma avg_sum {n : ℕ} {w : Fin (n + 2) → ℝ} {α : Type*} (U : Finset α) :
    ∀ {r : ℕ} (F : α → Sample n r → ℝ),
      avg w (fun s => ∑ u ∈ U, F u s) = ∑ u ∈ U, avg w (F u) := by
  classical
  intro r
  induction U using Finset.induction with
  | empty =>
      intro F
      simp only [Finset.sum_empty]
      have h0 : avg w (r := r) (fun _ => (0 : ℝ)) = 0 := by
        simpa using avg_mul_const (w := w) (r := r) 0 (fun _ => (1 : ℝ))
      exact h0
  | @insert a U ha ih =>
      intro F
      simp only [Finset.sum_insert ha]
      rw [avg_add, ih]

private lemma exists_lt_of_avg_lt {n : ℕ} {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) {r : ℕ}
    {F : Sample n r → ℝ} {c : ℝ} (hlt : avg w F < c) :
    ∃ s : Sample n r, F s < c := by
  by_contra h
  push_neg at h
  have hge : c ≤ avg w F := by
    calc c = avg w (fun _ => c) := (avg_const hsum c).symm
      _ ≤ avg w F := avg_mono hw h
  linarith

private def bInd (b : Bool) : ℝ := if b then 1 else 0

private lemma bInd_valiant (a b c d : Bool) :
    bInd ((a && b) || (c && d)) =
      bInd a * bInd b + bInd c * bInd d - (bInd a * bInd b) * (bInd c * bInd d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bInd]

private lemma avg_eval_eq_amp {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 2) → ℝ)
    (hsum : ∑ i, w i = 1) (S : Finset (Fin n)) :
    ∀ r : ℕ,
      avg w (r := r) (fun s => bInd ((s.toBTree hn).eval S)) =
        amp^[r] (avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S))) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      set p := avg w (r := r) (fun s => bInd ((s.toBTree hn).eval S))
      have hstep : avg w (r := r + 1) (fun s => bInd ((s.toBTree hn).eval S)) = amp p := by
        simp only [avg, Sample.toBTree, BTree.eval, bInd_valiant]
        have hinner : ∀ a b c : Sample n r,
            avg w (r := r) (fun d : Sample n r =>
              bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S) +
              bInd ((c.toBTree hn).eval S) * bInd ((d.toBTree hn).eval S) -
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
              (bInd ((c.toBTree hn).eval S) * bInd ((d.toBTree hn).eval S))) =
            bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S) +
            bInd ((c.toBTree hn).eval S) * p -
            (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
            (bInd ((c.toBTree hn).eval S) * p) := by
          intro a b c
          rw [avg_sub, avg_add, avg_const hsum, avg_mul_const]
          have hr : (fun d : Sample n r =>
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
              (bInd ((c.toBTree hn).eval S) * bInd ((d.toBTree hn).eval S))) =
              (fun d : Sample n r =>
                ((bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
                  bInd ((c.toBTree hn).eval S)) * bInd ((d.toBTree hn).eval S)) := by
            funext d; ring
          rw [hr, avg_mul_const]
          ring
        simp_rw [hinner]
        have hinner2 : ∀ a b : Sample n r,
            avg w (r := r) (fun c : Sample n r =>
              bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S) +
              bInd ((c.toBTree hn).eval S) * p -
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
              (bInd ((c.toBTree hn).eval S) * p)) =
            bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S) + p * p -
            (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) * (p * p) := by
          intro a b
          rw [avg_sub, avg_add, avg_const hsum, avg_const_mul]
          have hr : (fun c : Sample n r =>
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) *
              (bInd ((c.toBTree hn).eval S) * p)) =
              (fun c : Sample n r =>
                ((bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) * p) *
                  bInd ((c.toBTree hn).eval S)) := by
            funext c; ring
          rw [hr, avg_mul_const]
          ring
        simp_rw [hinner2]
        have hinner3 : ∀ a : Sample n r,
            avg w (r := r) (fun b : Sample n r =>
              bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S) + p * p -
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) * (p * p)) =
            bInd ((a.toBTree hn).eval S) * p + p * p -
            (bInd ((a.toBTree hn).eval S) * p) * (p * p) := by
          intro a
          rw [avg_sub, avg_add, avg_mul_const, avg_const hsum]
          have hr : (fun b : Sample n r =>
              (bInd ((a.toBTree hn).eval S) * bInd ((b.toBTree hn).eval S)) * (p * p)) =
              (fun b : Sample n r =>
                (bInd ((a.toBTree hn).eval S) * (p * p)) * bInd ((b.toBTree hn).eval S)) := by
            funext b; ring
          rw [hr, avg_mul_const]
          ring
        simp_rw [hinner3]
        rw [avg_sub, avg_add, avg_const_mul, avg_const hsum]
        have hr : (fun a : Sample n r => (bInd ((a.toBTree hn).eval S) * p) * (p * p)) =
            (fun a : Sample n r => bInd ((a.toBTree hn).eval S) * (p * (p * p))) := by
          funext a; ring
        rw [hr, avg_const_mul]
        unfold amp; ring
      rw [hstep, ih]

private lemma pow11_10_eight : (2 : ℝ) < ((11 : ℝ) / 10) ^ 8 := by norm_num

private lemma exists_separating_formula (n l g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∃ (D : ℕ) (op sgn : ℕ → Prop) (lit : ℕ → Fin n) (val : Finset (Fin n) → ℕ → Prop),
      D ≤ 96 * (g + Nat.log 2 n) ∧
      (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
        (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
          (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) ∧
      (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
        (val S j ↔ (lit j ∈ S ↔ sgn j))) ∧
      (∀ S : Finset (Fin n), S.card = l → val S 1) ∧
      (∀ S : Finset (Fin n), S.card = l + g → ¬ val S 1) := by
  by_cases hbig : n < l + g
  ·
    let t : BTree n := .node false (.leaf ⟨0, hn⟩ true) (.leaf ⟨0, hn⟩ false)
    have ht : t.FullOfDepth 1 := by simp [t, BTree.FullOfDepth]
    rcases embed_btree hn t ht with ⟨op, sgn, lit, val, hint, hleaf, hroot⟩
    refine ⟨1, op, sgn, lit, val, by omega, hint, hleaf, ?_, ?_⟩
    · intro S _
      rw [hroot]
      simp [t, BTree.eval]
    · intro S hcard
      have hle : S.card ≤ n := by
        simpa using S.card_le_univ
      omega
  · push_neg at hbig
    by_cases hl0 : l = 0
    ·
      let D := Nat.log 2 n + 1
      have hpow : n < 2 ^ D := Nat.lt_pow_succ_log_self (by norm_num) n
      let op : ℕ → Prop := fun _ => True
      let sgn : ℕ → Prop := fun _ => False
      let lit : ℕ → Fin n := fun j =>
        if h : j - 2 ^ D < n then ⟨j - 2 ^ D, h⟩ else ⟨0, hn⟩

      let val : Finset (Fin n) → ℕ → Prop := fun S j =>
        ∀ k : ℕ, 2 ^ D ≤ k → k < 2 ^ (D + 1) →
          k / 2 ^ (D - Nat.log 2 j) = j → lit k ∉ S
      have hD : D ≤ 96 * (g + Nat.log 2 n) := by omega
      refine ⟨D, op, sgn, lit, val, hD, ?_, ?_, ?_, ?_⟩
      · intro S j hj1 hjD
        have hlog : Nat.log 2 j < D := Nat.log_lt_of_lt_pow (by omega) hjD
        have hsub : D - Nat.log 2 j = (D - (Nat.log 2 j + 1)) + 1 := by omega
        have hlogL : Nat.log 2 (2 * j) = Nat.log 2 j + 1 := log2_two_mul hj1
        have hlogR : Nat.log 2 (2 * j + 1) = Nat.log 2 j + 1 := log2_two_mul_add_one hj1
        simp only [op, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · intro hval
          constructor
          · intro k hk1 hk2 hdiv
            apply hval k hk1 hk2
            rw [hlogL] at hdiv
            rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
            omega
          · intro k hk1 hk2 hdiv
            apply hval k hk1 hk2
            rw [hlogR] at hdiv
            rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
            omega
        · rintro ⟨hL, hR⟩ k hk1 hk2 hdiv
          have hm : k / 2 ^ (D - (Nat.log 2 j + 1)) / 2 = j := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hsub]
            exact hdiv
          set q := k / 2 ^ (D - (Nat.log 2 j + 1))
          have hq : q = 2 * j ∨ q = 2 * j + 1 := by omega
          rcases hq with hqL | hqR
          · exact hL k hk1 hk2 (by rw [hlogL]; exact hqL)
          · exact hR k hk1 hk2 (by rw [hlogR]; exact hqR)
      · intro S j hj1 hj2
        have hlog : Nat.log 2 j = D := by
          have hj_pos : 1 ≤ j := by
            have : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by norm_num)
            omega
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
          exact ⟨hj1, hj2⟩
        simp only [val, sgn, iff_false, hlog, Nat.sub_self, pow_zero, Nat.div_one]
        constructor
        · intro h; exact h j hj1 hj2 rfl
        · intro h k _ _ hkj; rwa [hkj]
      · intro S hcard
        have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hS
        intro k _ _ _
        simp
      · intro S hcard hval
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨x, hx⟩
        let k := 2 ^ D + x.val
        have hk1 : 2 ^ D ≤ k := by omega
        have hk2 : k < 2 ^ (D + 1) := by rw [pow_succ]; omega
        have hdiv : k / 2 ^ (D - Nat.log 2 1) = 1 := by
          simp only [Nat.log_one_right, Nat.sub_zero, k]
          have hpos : 0 < 2 ^ D := by positivity
          have hxlt : x.val < 2 ^ D := by omega
          rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hxlt]
        have hlit : lit k = x := by
          simp only [lit, k, Nat.add_sub_cancel_left]
          rw [dif_pos x.isLt]
        have hnot := hval k hk1 hk2 hdiv
        rw [hlit] at hnot
        exact hnot hx
    ·
      have hl1 : 1 ≤ l := by omega
      have hn2 : 2 ≤ n := by omega
      have hlogn1 : 1 ≤ Nat.log 2 n := by
        have h1 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn2
        have h2 : Nat.log 2 2 = 1 := by decide
        omega

      let q0 : ℝ := ((n - l : ℕ) : ℝ) / (n : ℝ)
      let q1 : ℝ := ((n - (l + g) : ℕ) : ℝ) / (n : ℝ)
      let mid : ℝ := (q0 + q1) / 2
      let wT : ℝ := phi - (1 / 3 : ℝ) * mid
      let wF : ℝ := (2 / 3 : ℝ) - phi + (1 / 3 : ℝ) * mid
      let w : Fin (n + 2) → ℝ := fun i =>
        if i.val < n then 1 / (3 * (n : ℝ))
        else if i.val = n then wT
        else wF
      have hnR : (0 : ℝ) < (n : ℝ) := by positivity
      have hq0_le : q0 ≤ 1 := by
        unfold q0
        rw [div_le_one hnR]
        exact_mod_cast Nat.sub_le n l
      have hq1_nonneg : 0 ≤ q1 := by unfold q1; positivity
      have hq_gap : (1 : ℝ) / (n : ℝ) ≤ q0 - q1 := by
        unfold q0 q1
        rw [← sub_div, div_le_div_iff_of_pos_right hnR]
        have hnat : 1 + (n - (l + g)) ≤ n - l := by omega
        have hcast : (1 : ℝ) + ((n - (l + g) : ℕ) : ℝ) ≤ ((n - l : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hq0_nonneg : 0 ≤ q0 := by unfold q0; positivity
      have hq1_le : q1 ≤ 1 := by
        unfold q1
        rw [div_le_one hnR]
        exact_mod_cast Nat.sub_le n (l + g)
      have hmid_lo : 0 ≤ mid := by unfold mid; linarith
      have hmid_hi : mid ≤ 1 := by unfold mid; linarith
      have hwT_pos : 0 ≤ wT := by
        unfold wT
        linarith [phi_bounds.1]
      have hwF_pos : 0 ≤ wF := by
        unfold wF
        linarith [phi_bounds.2]
      have hw_nonneg : ∀ i : Fin (n + 2), 0 ≤ w i := by
        intro i
        unfold w
        split_ifs
        · positivity
        · exact hwT_pos
        · exact hwF_pos
      have hsum_w : ∑ i : Fin (n + 2), w i = 1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have h1 : ∀ i : Fin n, w i.castSucc.castSucc = 1 / (3 * (n : ℝ)) := by
          intro i
          simp [w, i.isLt]
        have h2 : w (Fin.last n).castSucc = wT := by
          simp [w]
        have h3 : w (Fin.last (n + 1)) = wF := by
          simp [w]
        simp_rw [h1]
        rw [h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
        have hmul : (n : ℝ) * (1 / (3 * (n : ℝ))) = 1 / 3 := by field_simp
        rw [hmul]
        unfold wT wF
        ring

      have hbase_eval : ∀ S : Finset (Fin n),
          avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S)) =
            (1 / 3 : ℝ) * (((n - S.card : ℕ) : ℝ) / (n : ℝ)) + wT := by
        intro S
        simp only [avg, Sample.toBTree]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hT : w (Fin.last n).castSucc * bInd ((atom n hn (Fin.last n).castSucc).eval S) = wT := by
          rw [atom_eval_true n hn S _ (by simp)]
          simp [w, bInd]
        have hF : w (Fin.last (n + 1)) * bInd ((atom n hn (Fin.last (n + 1))).eval S) = 0 := by
          rw [atom_eval_false n hn S _ (by simp)]
          simp [bInd]
        rw [hT, hF, add_zero]
        have hmain : ∑ i : Fin n,
            w i.castSucc.castSucc * bInd ((atom n hn i.castSucc.castSucc).eval S) =
            (1 / 3 : ℝ) * (((n - S.card : ℕ) : ℝ) / (n : ℝ)) := by
          have hterm : ∀ i : Fin n,
              w i.castSucc.castSucc * bInd ((atom n hn i.castSucc.castSucc).eval S) =
              (1 / (3 * (n : ℝ))) * (if i ∉ S then (1 : ℝ) else 0) := by
            intro i
            have hev := atom_eval_lt n hn S i.castSucc.castSucc (by simp [i.isLt])
            simp only [Fin.val_castSucc] at hev
            rw [hev]
            have hwi : w i.castSucc.castSucc = 1 / (3 * (n : ℝ)) := by simp [w, i.isLt]
            rw [hwi]
            by_cases hi : i ∈ S <;> simp [bInd, hi]
          simp_rw [hterm]
          rw [← Finset.mul_sum, Finset.sum_boole]
          have hcard_compl : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
            have h1 : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by
              ext i; simp
            rw [h1, Finset.card_compl, Fintype.card_fin]
          rw [hcard_compl]
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
          field_simp
        rw [hmain]

      let m := 8 * (Nat.log 2 n + 4)
      let k := Nat.log 2 n + 2
      let r := m + 1 + k

      have hpow_m : (6 : ℝ) * (n : ℝ) < ((11 : ℝ) / 10) ^ m := by
        have h1 : (2 : ℝ) ^ (Nat.log 2 n + 4) < ((11 : ℝ) / 10) ^ m := by
          unfold m
          rw [pow_mul]
          exact pow_lt_pow_left₀ pow11_10_eight (by norm_num) (by omega)
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
        have h2 : (6 : ℝ) * (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 4) := by
          have : (2 : ℝ) ^ (Nat.log 2 n + 4) = 8 * (2 : ℝ) ^ (Nat.log 2 n + 1) := by
            rw [show Nat.log 2 n + 4 = (Nat.log 2 n + 1) + 3 by omega, pow_add]; ring
          linarith
        linarith

      have h2k_ge : n + 1 ≤ 2 ^ k := by
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have hk : 2 ^ k = 2 * 2 ^ (Nat.log 2 n + 1) := by
          unfold k; rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, pow_succ]; ring
        omega
      have hhalf_pow : (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h2k_ge

      have hgood_l : ∀ S : Finset (Fin n), S.card = l →
          1 - amp^[r] (avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S))) ≤
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
        intro S hcard
        set p0 := avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S))
        have hp0_eq : p0 = phi + (1 / 3 : ℝ) * (q0 - mid) := by
          show avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S)) = _
          rw [hbase_eval S, hcard]
          unfold q0 wT
          ring
        have hp0_gap : 1 / (6 * (n : ℝ)) ≤ p0 - phi := by
          rw [hp0_eq]
          have hqm : 1 / (2 * (n : ℝ)) ≤ q0 - mid := by
            unfold mid
            have : q0 - (q0 + q1) / 2 = (q0 - q1) / 2 := by ring
            rw [this]
            have : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
            rw [this]
            linarith
          have : 1 / (6 * (n : ℝ)) = (1 / 3 : ℝ) * (1 / (2 * (n : ℝ))) := by ring
          linarith
        have hp0_lo : phi ≤ p0 := by
          have : (0 : ℝ) < 1 / (6 * (n : ℝ)) := by positivity
          linarith
        have hp0_hi : p0 ≤ 1 := by
          rw [hp0_eq]
          have : q0 - mid ≤ 1 := by linarith
          linarith [phi_bounds.2]
        have hm_gt : 7 / 8 < amp^[m] p0 := by
          rcases amp_iter_upper_escape hp0_lo hp0_hi m with h | h
          · exact h
          · exfalso
            have hle78 : amp^[m] p0 ≤ 1 := (amp_iter_ge_phi hp0_lo hp0_hi m).2
            have hbig_prod : (1 : ℝ) < ((11 : ℝ) / 10) ^ m * (p0 - phi) := by
              have hpos : (0 : ℝ) < 1 / (6 * (n : ℝ)) := by positivity
              have hprod : (6 * (n : ℝ)) * (1 / (6 * (n : ℝ))) = 1 := by
                have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
                field_simp
              have h1 : (6 * (n : ℝ)) * (1 / (6 * (n : ℝ))) <
                  ((11 : ℝ) / 10) ^ m * (1 / (6 * (n : ℝ))) :=
                mul_lt_mul_of_pos_right hpow_m hpos
              have h2 : ((11 : ℝ) / 10) ^ m * (1 / (6 * (n : ℝ))) ≤
                  ((11 : ℝ) / 10) ^ m * (p0 - phi) :=
                mul_le_mul_of_nonneg_left hp0_gap (by positivity)
              linarith
            linarith [phi_bounds.1]
        have hm1_ge : 7 / 8 ≤ amp^[m + 1] p0 := by
          rw [Function.iterate_succ_apply']
          have hmem := amp_iter_ge_phi hp0_lo hp0_hi m
          have h78 : (7 : ℝ) / 8 ≤ amp (7 / 8) := by unfold amp; norm_num
          have hmon := amp_mono (by norm_num) (le_of_lt hm_gt) hmem.2
          linarith
        have hm1_le : amp^[m + 1] p0 ≤ 1 := (amp_iter_ge_phi hp0_lo hp0_hi (m + 1)).2
        have htail : 1 - amp^[k] (amp^[m + 1] p0) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k) :=
          amp_iter_upper_tail hm1_ge hm1_le k
        have hr_eq : amp^[r] p0 = amp^[k] (amp^[m + 1] p0) := by
          unfold r
          rw [add_comm (m + 1) k, Function.iterate_add_apply]
        rw [hr_eq]
        nlinarith

      have hgood_lg : ∀ S : Finset (Fin n), S.card = l + g →
          amp^[r] (avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S))) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
        intro S hcard
        set p1 := avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S))
        have hp1_eq : p1 = phi - (1 / 3 : ℝ) * (mid - q1) := by
          show avg w (r := 0) (fun s => bInd ((s.toBTree hn).eval S)) = _
          rw [hbase_eval S, hcard]
          unfold q1 wT
          ring
        have hp1_gap : 1 / (6 * (n : ℝ)) ≤ phi - p1 := by
          rw [hp1_eq]
          have hmq : 1 / (2 * (n : ℝ)) ≤ mid - q1 := by
            unfold mid
            have : (q0 + q1) / 2 - q1 = (q0 - q1) / 2 := by ring
            rw [this]
            have : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
            rw [this]
            linarith
          have : 1 / (6 * (n : ℝ)) = (1 / 3 : ℝ) * (1 / (2 * (n : ℝ))) := by ring
          linarith
        have hp1_hi : p1 ≤ phi := by
          have : (0 : ℝ) < 1 / (6 * (n : ℝ)) := by positivity
          linarith
        have hp1_lo : 0 ≤ p1 := by
          rw [hp1_eq]
          have : mid - q1 ≤ 1 := by linarith
          linarith [phi_bounds.1]
        have hm_lt : amp^[m] p1 < 1 / 3 := by
          rcases amp_iter_lower_escape hp1_lo hp1_hi m with h | h
          · exact h
          · exfalso
            have hge0 : 0 ≤ amp^[m] p1 := (amp_iter_le_phi hp1_lo hp1_hi m).1
            have hbig_prod : (1 : ℝ) < ((11 : ℝ) / 10) ^ m * (phi - p1) := by
              have hpos : (0 : ℝ) < 1 / (6 * (n : ℝ)) := by positivity
              have hprod : (6 * (n : ℝ)) * (1 / (6 * (n : ℝ))) = 1 := by
                have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
                field_simp
              have h1 : (6 * (n : ℝ)) * (1 / (6 * (n : ℝ))) <
                  ((11 : ℝ) / 10) ^ m * (1 / (6 * (n : ℝ))) :=
                mul_lt_mul_of_pos_right hpow_m hpos
              have h2 : ((11 : ℝ) / 10) ^ m * (1 / (6 * (n : ℝ))) ≤
                  ((11 : ℝ) / 10) ^ m * (phi - p1) :=
                mul_le_mul_of_nonneg_left hp1_gap (by positivity)
              linarith
            linarith [phi_bounds.2]
        have hm1_le : amp^[m + 1] p1 ≤ 1 / 4 := by
          rw [Function.iterate_succ_apply']
          have hmem := amp_iter_le_phi hp1_lo hp1_hi m
          have h13 : amp (1 / 3) ≤ (1 : ℝ) / 4 := by unfold amp; norm_num
          have hmon := amp_mono hmem.1 (le_of_lt hm_lt) (by norm_num)
          linarith
        have hm1_lo : 0 ≤ amp^[m + 1] p1 := (amp_iter_le_phi hp1_lo hp1_hi (m + 1)).1
        have htail : amp^[k] (amp^[m + 1] p1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ k) :=
          amp_iter_lower_tail hm1_lo hm1_le k
        have hr_eq : amp^[r] p1 = amp^[k] (amp^[m + 1] p1) := by
          unfold r
          rw [add_comm (m + 1) k, Function.iterate_add_apply]
        rw [hr_eq]
        nlinarith

      let err : Finset (Fin n) → Sample n r → ℝ := fun S s =>
        if S.card = l then 1 - bInd ((s.toBTree hn).eval S)
        else if S.card = l + g then bInd ((s.toBTree hn).eval S)
        else 0
      have herr_avg : avg w (fun s => ∑ S : Finset (Fin n), err S s) < 1 := by
        rw [avg_sum]
        have hterm : ∀ S : Finset (Fin n), avg w (err S) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
          intro S
          by_cases h1 : S.card = l
          · have hfun : err S = fun s => 1 - bInd ((s.toBTree hn).eval S) := by
              funext s; simp [err, h1]
            rw [hfun, avg_sub, avg_const hsum_w, avg_eval_eq_amp hn w hsum_w S r]
            have hgl := hgood_l S h1
            have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
            linarith
          · by_cases h2 : S.card = l + g
            · have hfun : err S = fun s => bInd ((s.toBTree hn).eval S) := by
                funext s
                show (if S.card = l then 1 - bInd ((s.toBTree hn).eval S)
                      else if S.card = l + g then bInd ((s.toBTree hn).eval S) else 0) = _
                rw [if_neg h1, if_pos h2]
              rw [hfun, avg_eval_eq_amp hn w hsum_w S r]
              exact hgood_lg S h2
            · have hfun : err S = fun _ => (0 : ℝ) := by
                funext s; simp [err, h1, h2]
              rw [hfun, avg_const hsum_w]
              positivity
        calc ∑ S : Finset (Fin n), avg w (err S)
            ≤ ∑ _S : Finset (Fin n), ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
              Finset.sum_le_sum (fun S _ => hterm S)
          _ = (2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; rfl
          _ = 1 / 4 := by
              rw [pow_succ]
              have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)))
                  = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 4 : ℝ) := by ring
                _ = 1 / 4 := by rw [h2]; norm_num
          _ < 1 := by norm_num
      rcases exists_lt_of_avg_lt hw_nonneg hsum_w herr_avg with ⟨s0, hs0⟩

      have herr_nonneg : ∀ S : Finset (Fin n), 0 ≤ err S s0 := by
        intro S
        simp only [err]
        split_ifs <;> cases ((s0.toBTree hn).eval S) <;> norm_num [bInd]
      have herr_zero : ∀ S : Finset (Fin n), err S s0 = 0 := by
        intro S
        have hle : err S s0 ≤ ∑ T : Finset (Fin n), err T s0 :=
          Finset.single_le_sum (fun T _ => herr_nonneg T) (Finset.mem_univ S)
        have hlt1 : err S s0 < 1 := lt_of_le_of_lt hle hs0
        simp only [err] at hlt1 ⊢
        split_ifs at hlt1 ⊢ <;> cases h : ((s0.toBTree hn).eval S) <;> simp_all [bInd]
      let t := s0.toBTree hn
      have ht : t.FullOfDepth (2 * r + 1) := s0.toBTree_full hn
      rcases embed_btree hn t ht with ⟨op, sgn, lit, val, hint, hleaf, hroot⟩
      have hD : 2 * r + 1 ≤ 96 * (g + Nat.log 2 n) := by
        change 2 * (8 * (Nat.log 2 n + 4) + 1 + (Nat.log 2 n + 2)) + 1 ≤
          96 * (g + Nat.log 2 n)
        omega
      refine ⟨2 * r + 1, op, sgn, lit, val, hD, hint, hleaf, ?_, ?_⟩
      · intro S hcard
        rw [hroot]
        have hz := herr_zero S
        simp only [err, if_pos hcard] at hz
        cases h : (t.eval S)
        · simp [t, h, bInd] at hz
        · rfl
      · intro S hcard
        rw [hroot]
        have hne : S.card ≠ l := by omega
        have hz := herr_zero S
        simp only [err, if_neg hne, if_pos hcard] at hz
        cases h : (t.eval S)
        · simp
        · simp [t, h, bInd] at hz

end PEqualNP.Outside.L_clb_771

theorem PEqualNP.Outside.L_clb_771 :
(∃ C : ℕ, ∀ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ S : Finset (Fin n), S.card = l → f S → val S 1) →
  (∀ S : Finset (Fin n), S.card = l + g → ¬ f S → ¬ val S 1) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ D + C * (g + Nat.log 2 n) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y) ↔
(∃ C : ℕ, ∀ (n l g : ℕ) (f : Finset (Fin n) → Prop), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ C * (g + Nat.log 2 n) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + 96, fun n l g f hn hg hmono => ?_⟩
    rcases PEqualNP.Outside.L_clb_771.exists_separating_formula n l g hn hg with
      ⟨D, op, sgn, lit, val, hD, hint, hleaf, hval_l, hval_lg⟩
    rcases hC n l g D f op sgn lit val hn hg hmono hint hleaf
      (fun S hcard _ => hval_l S hcard)
      (fun S hcard _ => hval_lg S hcard) with
      ⟨d, τ, o, hd, hprot, hcorr⟩
    refine ⟨d, τ, o, ?_, hprot, hcorr⟩
    have : D + C * (g + Nat.log 2 n) ≤ (C + 96) * (g + Nat.log 2 n) := by
      have : (C + 96) * (g + Nat.log 2 n) = C * (g + Nat.log 2 n) + 96 * (g + Nat.log 2 n) := by
        ring
      omega
    omega
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n l g D f op sgn lit val hn hg hmono _ _ _ _ => ?_⟩
    rcases hC n l g f hn hg hmono with ⟨d, τ, o, hd, hprot, hcorr⟩
    exact ⟨d, τ, o, by omega, hprot, hcorr⟩
