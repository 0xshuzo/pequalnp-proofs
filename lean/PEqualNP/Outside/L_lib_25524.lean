import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25524 : ∀ n : ℕ,
  let Col := {col : Fin (n + 1) → Fin (n + 1) → Fin 3 //
    (∀ i j i' j' : Fin (n + 1), ((i.val + 1 = i'.val ∧ j = j') ∨ (i = i' ∧ j.val + 1 = j'.val)) → col i j ≠ col i' j') ∧
    ∀ j : Fin (n + 1), (col 0 j).val = j.val % 3 ∧ (col j 0).val = j.val % 3 ∧
      (col (Fin.last n) j).val = (n - j.val) % 3 ∧ (col j (Fin.last n)).val = (n - j.val) % 3}
  let Asm := {M : Fin n → Fin n → ℤ //
    (∀ i j : Fin n, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧ (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
    (∀ (i : Fin n) (t : ℕ), (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t), M i j = 0) ∨ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t), M i j = 1)) ∧
    (∀ (j : Fin n) (t : ℕ), (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), M i j = 0) ∨ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), M i j = 1))}
  ∃ e : Col ≃ Asm, ∀ (col : Col) (i j : Fin n),
    (e col).1 i j ≠ 0 ↔
      ({col.1 i.castSucc j.castSucc, col.1 i.succ j.castSucc, col.1 i.castSucc j.succ, col.1 i.succ j.succ} : Finset (Fin 3)).card = 2 := by
  intro n
  dsimp only
  let Col := {col : Fin (n + 1) → Fin (n + 1) → Fin 3 //
    (∀ i j i' j' : Fin (n + 1), ((i.val + 1 = i'.val ∧ j = j') ∨ (i = i' ∧ j.val + 1 = j'.val)) → col i j ≠ col i' j') ∧
    ∀ j : Fin (n + 1), (col 0 j).val = j.val % 3 ∧ (col j 0).val = j.val % 3 ∧
      (col (Fin.last n) j).val = (n - j.val) % 3 ∧ (col j (Fin.last n)).val = (n - j.val) % 3}
  let Asm := {M : Fin n → Fin n → ℤ //
    (∀ i j : Fin n, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧ (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
    (∀ (i : Fin n) (t : ℕ), (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t), M i j = 0) ∨ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t), M i j = 1)) ∧
    (∀ (j : Fin n) (t : ℕ), (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), M i j = 0) ∨ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), M i j = 1))}
  let st : Fin 3 → Fin 3 → ℤ := fun a b => if b.val = (a.val + 1) % 3 then 1 else -1
  have hst_pm : ∀ a b : Fin 3, st a b = 1 ∨ st a b = -1 := by
    intro a b; dsimp only [st]; split_ifs <;> simp
  have hst_mod : ∀ a b : Fin 3, a ≠ b → ((b.val : ℤ) - (a.val : ℤ) - st a b) % 3 = 0 := by
    intro a b hab
    have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha := a.isLt; have hb := b.isLt
    dsimp only [st]; split_ifs <;> omega
  have hst_inj : ∀ a b b' : Fin 3, a ≠ b → a ≠ b' → st a b = st a b' → b = b' := by
    intro a b b' h1 h2 hs
    have hv1 : a.val ≠ b.val := fun h => h1 (Fin.ext h)
    have hv2 : a.val ≠ b'.val := fun h => h2 (Fin.ext h)
    have ha := a.isLt; have hb := b.isLt; have hb' := b'.isLt
    dsimp only [st] at hs
    apply Fin.ext
    split_ifs at hs <;> omega
  have hst_sq : ∀ a b c d : Fin 3, a ≠ b → b ≠ d → a ≠ c → c ≠ d →
      st a b - st c d = st a c - st b d := by
    intro a b c d h1 h2 h3 h4
    have m1 := hst_mod a b h1; have m2 := hst_mod b d h2
    have m3 := hst_mod a c h3; have m4 := hst_mod c d h4
    have p1 := hst_pm a b; have p2 := hst_pm b d
    have p3 := hst_pm a c; have p4 := hst_pm c d
    omega
  have hst_card2 : ∀ a b c d : Fin 3, a ≠ b → b ≠ d → a ≠ c → c ≠ d →
      (st a b ≠ st c d ↔ ({a, c, b, d} : Finset (Fin 3)).card = 2) := by
    intro a b c d hab hbd hac hcd
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    have vab : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have vbd : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    have vac : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have vcd : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    by_cases hbc : b = c
    · subst hbc
      by_cases had : a = d
      · subst had
        have hset : ({a, b, b, a} : Finset (Fin 3)) = {a, b} := by ext x; simp; tauto
        rw [hset, Finset.card_pair hab]
        dsimp only [st]
        constructor
        · intro _; rfl
        · intro _; split_ifs <;> omega
      · have vad : a.val ≠ d.val := fun h => had (Fin.ext h)
        have hset : ({a, b, b, d} : Finset (Fin 3)) = {a, b, d} := by ext x; simp
        have hc3 : ({a, b, d} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
          simp [hab, had]
        rw [hset, hc3]
        dsimp only [st]
        constructor
        · intro hne; exfalso; apply hne; split_ifs <;> omega
        · intro h; omega
    · have vbc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have had : d = a := by apply Fin.ext; omega
      rw [had]
      have hset : ({a, c, b, a} : Finset (Fin 3)) = {a, c, b} := by ext x; simp; tauto
      have hc3 : ({a, c, b} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hbc)]
        simp [hac, hab]
      rw [hset, hc3]
      dsimp only [st]
      constructor
      · intro hne; exfalso; apply hne; split_ifs <;> omega
      · intro h; omega
  have hsum_filter_lt : ∀ (f : Fin (n + 1) → ℤ) (t : ℕ),
      ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < t), (f i.succ - f i.castSucc) =
        f ⟨min t n, by omega⟩ - f 0 := by
    intro f t
    induction t with
    | zero =>
      have hemp : Finset.univ.filter (fun x : Fin n => x.val < 0) = ∅ := by
        ext x; simp
      rw [hemp, Finset.sum_empty]
      have h0 : (⟨min 0 n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [h0, sub_self]
    | succ t ih =>
      by_cases ht : t < n
      · have hfilt : Finset.univ.filter (fun x : Fin n => x.val < t + 1) =
            insert ⟨t, ht⟩ (Finset.univ.filter (fun x : Fin n => x.val < t)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨t, ht⟩ : Fin n) ∉ Finset.univ.filter (fun x : Fin n => x.val < t) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ih]
        have hm1 : (⟨min t n, by omega⟩ : Fin (n + 1)) = (⟨t, ht⟩ : Fin n).castSucc :=
          Fin.ext (by simp [Nat.min_eq_left (le_of_lt ht)])
        have hm2 : (⟨min (t + 1) n, by omega⟩ : Fin (n + 1)) = (⟨t, ht⟩ : Fin n).succ :=
          Fin.ext (by simp [Nat.min_eq_left (Nat.succ_le_of_lt ht)])
        rw [hm1, hm2]
        ring
      · have hfilt : Finset.univ.filter (fun x : Fin n => x.val < t + 1) =
            Finset.univ.filter (fun x : Fin n => x.val < t) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := x.isLt; omega
        have hm : (⟨min (t + 1) n, by omega⟩ : Fin (n + 1)) = ⟨min t n, by omega⟩ :=
          Fin.ext (by simp [Nat.min_eq_right (by omega : n ≤ t), Nat.min_eq_right (by omega : n ≤ t + 1)])
        rw [hfilt, ih, hm]
  have hsum_all_eq : ∀ (g : Fin n → ℤ),
      ∑ i : Fin n, g i = ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < n), g i := by
    intro g
    have : Finset.univ.filter (fun x : Fin n => x.val < n) = Finset.univ := by
      ext x; simp [x.isLt]
    rw [this]
  let dh : Col → Fin (n + 1) → Fin n → ℤ := fun col i j => st (col.1 i j.castSucc) (col.1 i j.succ)
  let dv : Col → Fin n → Fin (n + 1) → ℤ := fun col i j => st (col.1 i.castSucc j) (col.1 i.succ j)
  let p : Col → Fin (n + 1) → Fin n → ℤ := fun col i j => (1 - dh col i j) / 2
  let q : Col → Fin n → Fin (n + 1) → ℤ := fun col i j => (1 - dv col i j) / 2
  have hp_01 : ∀ col i j, p col i j = 0 ∨ p col i j = 1 := by
    intro col i j; dsimp only [p, dh]; rcases hst_pm (col.1 i j.castSucc) (col.1 i j.succ) with h | h <;> rw [h] <;> omega
  have hq_01 : ∀ col i j, q col i j = 0 ∨ q col i j = 1 := by
    intro col i j; dsimp only [q, dv]; rcases hst_pm (col.1 i.castSucc j) (col.1 i.succ j) with h | h <;> rw [h] <;> omega
  have hdh_0 : ∀ col j, dh col 0 j = 1 := by
    intro col j
    have h1 := (col.2.2 j.castSucc).1
    have h2 := (col.2.2 j.succ).1
    dsimp only [dh, st]
    have hmod : (j.val + 1) % 3 = (j.val % 3 + 1) % 3 := by omega
    rw [h1, h2, Fin.val_castSucc, Fin.val_succ, hmod, if_pos rfl]
  have hdh_last : ∀ col j, dh col (Fin.last n) j = -1 := by
    intro col j
    have h1 := (col.2.2 j.castSucc).2.2.1
    have h2 := (col.2.2 j.succ).2.2.1
    have hj := j.isLt
    dsimp only [dh, st]
    rw [h1, h2, Fin.val_castSucc, Fin.val_succ]
    have hne : (n - (j.val + 1)) % 3 ≠ ((n - j.val) % 3 + 1) % 3 := by omega
    rw [if_neg hne]
  have hdv_0 : ∀ col i, dv col i 0 = 1 := by
    intro col i
    have h1 := (col.2.2 i.castSucc).2.1
    have h2 := (col.2.2 i.succ).2.1
    dsimp only [dv, st]
    have hmod : (i.val + 1) % 3 = (i.val % 3 + 1) % 3 := by omega
    rw [h1, h2, Fin.val_castSucc, Fin.val_succ, hmod, if_pos rfl]
  have hdv_last : ∀ col i, dv col i (Fin.last n) = -1 := by
    intro col i
    have h1 := (col.2.2 i.castSucc).2.2.2
    have h2 := (col.2.2 i.succ).2.2.2
    have hi := i.isLt
    dsimp only [dv, st]
    rw [h1, h2, Fin.val_castSucc, Fin.val_succ]
    have hne : (n - (i.val + 1)) % 3 ≠ ((n - i.val) % 3 + 1) % 3 := by omega
    rw [if_neg hne]
  have hM_eq_p : ∀ col (i j : Fin n),
      (dh col i.castSucc j - dh col i.succ j) / 2 = p col i.succ j - p col i.castSucc j := by
    intro col i j
    dsimp only [p]
    rcases hst_pm (col.1 i.castSucc j.castSucc) (col.1 i.castSucc j.succ) with h1 | h1 <;>
    rcases hst_pm (col.1 i.succ j.castSucc) (col.1 i.succ j.succ) with h2 | h2 <;>
    dsimp only [dh] <;> rw [h1, h2] <;> omega
  have hM_eq_q : ∀ col (i j : Fin n),
      (dh col i.castSucc j - dh col i.succ j) / 2 = q col i j.succ - q col i j.castSucc := by
    intro col i j
    have h1 := col.2.1 i.castSucc j.castSucc i.castSucc j.succ (Or.inr ⟨rfl, by simp⟩)
    have h2 := col.2.1 i.castSucc j.succ i.succ j.succ (Or.inl ⟨by simp, rfl⟩)
    have h3 := col.2.1 i.castSucc j.castSucc i.succ j.castSucc (Or.inl ⟨by simp, rfl⟩)
    have h4 := col.2.1 i.succ j.castSucc i.succ j.succ (Or.inr ⟨rfl, by simp⟩)
    have hsq := hst_sq _ _ _ _ h1 h2 h3 h4
    dsimp only [dh, dv, q]
    rw [hsq]
    rcases hst_pm (col.1 i.castSucc j.castSucc) (col.1 i.succ j.castSucc) with e1 | e1 <;>
    rcases hst_pm (col.1 i.castSucc j.succ) (col.1 i.succ j.succ) with e2 | e2 <;>
    rw [e1, e2] <;> omega
  let toAsm : Col → Asm := fun col =>
    ⟨fun i j => (dh col i.castSucc j - dh col i.succ j) / 2, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        dsimp only
        rw [hM_eq_p col i j]
        rcases hp_01 col i.succ j with h1 | h1 <;> rcases hp_01 col i.castSucc j with h2 | h2 <;> omega
      · intro i
        rw [hsum_all_eq]
        have hcongr : ∑ j ∈ Finset.univ.filter (fun x : Fin n => x.val < n),
            (dh col i.castSucc j - dh col i.succ j) / 2 =
            ∑ j ∈ Finset.univ.filter (fun x : Fin n => x.val < n),
              (q col i j.succ - q col i j.castSucc) :=
          Finset.sum_congr rfl (fun j _ => hM_eq_q col i j)
        rw [hcongr, hsum_filter_lt (fun j => q col i j) n]
        have hlast : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
        rw [hlast]
        dsimp only [q]; rw [hdv_last, hdv_0]; norm_num
      · intro j
        rw [hsum_all_eq]
        have hcongr : ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < n),
            (dh col i.castSucc j - dh col i.succ j) / 2 =
            ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < n),
              (p col i.succ j - p col i.castSucc j) :=
          Finset.sum_congr rfl (fun i _ => hM_eq_p col i j)
        rw [hcongr, hsum_filter_lt (fun i => p col i j) n]
        have hlast : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
        rw [hlast]
        dsimp only [p]; rw [hdh_last, hdh_0]; norm_num
      · intro i t
        have hcongr : ∑ j ∈ Finset.univ.filter (fun x : Fin n => x.val < t),
            (dh col i.castSucc j - dh col i.succ j) / 2 =
            ∑ j ∈ Finset.univ.filter (fun x : Fin n => x.val < t),
              (q col i j.succ - q col i j.castSucc) :=
          Finset.sum_congr rfl (fun j _ => hM_eq_q col i j)
        rw [hcongr, hsum_filter_lt (fun j => q col i j) t]
        have hq0 : q col i 0 = 0 := by dsimp only [q]; rw [hdv_0]; norm_num
        rw [hq0, sub_zero]
        exact hq_01 col i ⟨min t n, by omega⟩
      · intro j t
        have hcongr : ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < t),
            (dh col i.castSucc j - dh col i.succ j) / 2 =
            ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.val < t),
              (p col i.succ j - p col i.castSucc j) :=
          Finset.sum_congr rfl (fun i _ => hM_eq_p col i j)
        rw [hcongr, hsum_filter_lt (fun i => p col i j) t]
        have hp0 : p col 0 j = 0 := by dsimp only [p]; rw [hdh_0]; norm_num
        rw [hp0, sub_zero]
        exact hp_01 col ⟨min t n, by omega⟩ j⟩
  let H : Asm → Fin (n + 1) → Fin (n + 1) → ℤ := fun M i j =>
    (i.val : ℤ) + (j.val : ℤ) -
      2 * ∑ i' ∈ Finset.univ.filter (fun x : Fin n => x.val < i.val),
          ∑ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val), M.1 i' j'
  have hH_horiz : ∀ (M : Asm) (i : Fin (n + 1)) (j : Fin n),
      H M i j.succ - H M i j.castSucc =
        1 - 2 * ∑ i' ∈ Finset.univ.filter (fun x : Fin n => x.val < i.val), M.1 i' j := by
    intro M i j
    have hfilt : Finset.univ.filter (fun y : Fin n => y.val < j.succ.val) =
        insert j (Finset.univ.filter (fun y : Fin n => y.val < j.castSucc.val)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    have hnm : j ∉ Finset.univ.filter (fun y : Fin n => y.val < j.castSucc.val) := by simp
    dsimp only [H]
    simp_rw [hfilt, Finset.sum_insert hnm, Finset.sum_add_distrib, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hH_vert : ∀ (M : Asm) (i : Fin n) (j : Fin (n + 1)),
      H M i.succ j - H M i.castSucc j =
        1 - 2 * ∑ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val), M.1 i j' := by
    intro M i j
    have hfilt : Finset.univ.filter (fun x : Fin n => x.val < i.succ.val) =
        insert i (Finset.univ.filter (fun x : Fin n => x.val < i.castSucc.val)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    have hnm : i ∉ Finset.univ.filter (fun x : Fin n => x.val < i.castSucc.val) := by simp
    dsimp only [H]
    rw [hfilt, Finset.sum_insert hnm]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  let mod3 : ℤ → Fin 3 := fun z => ⟨(z % 3).toNat, by omega⟩
  have hmod3_step : ∀ z1 z2 : ℤ, (z2 - z1 = 1 ∨ z2 - z1 = -1) →
      mod3 z1 ≠ mod3 z2 ∧ st (mod3 z1) (mod3 z2) = z2 - z1 := by
    intro z1 z2 h
    constructor
    · intro heq
      have hv : (mod3 z1).val = (mod3 z2).val := congrArg Fin.val heq
      dsimp only [mod3] at hv
      omega
    · dsimp only [st, mod3]
      split_ifs <;> omega
  let toCol : Asm → Col := fun M =>
    ⟨fun i j => mod3 (H M i j), by
      refine ⟨?_, ?_⟩
      · intro i j i' j' h
        rcases h with ⟨hi, rfl⟩ | ⟨rfl, hj⟩
        · have hi_lt : i.val < n := by have := i'.isLt; omega
          let k : Fin n := ⟨i.val, hi_lt⟩
          have hk1 : i = k.castSucc := Fin.ext rfl
          have hk2 : i' = k.succ := Fin.ext (by simp [k, hi])
          rw [hk1, hk2]
          have hpm : H M k.succ j - H M k.castSucc j = 1 ∨ H M k.succ j - H M k.castSucc j = -1 := by
            rw [hH_vert]
            rcases M.2.2.2.2.1 k j.val with h0 | h0 <;> rw [h0] <;> simp
          exact (hmod3_step _ _ hpm).1
        · have hj_lt : j.val < n := by have := j'.isLt; omega
          let k : Fin n := ⟨j.val, hj_lt⟩
          have hk1 : j = k.castSucc := Fin.ext rfl
          have hk2 : j' = k.succ := Fin.ext (by simp [k, hj])
          rw [hk1, hk2]
          have hpm : H M i k.succ - H M i k.castSucc = 1 ∨ H M i k.succ - H M i k.castSucc = -1 := by
            rw [hH_horiz]
            rcases M.2.2.2.2.2 k i.val with h0 | h0 <;> rw [h0] <;> simp
          exact (hmod3_step _ _ hpm).1
      · intro j
        have h0j : H M 0 j = j.val := by
          dsimp only [H]
          have hemp : Finset.univ.filter (fun x : Fin n => x.val < (0 : Fin (n + 1)).val) = ∅ := by
            ext x; simp
          rw [hemp, Finset.sum_empty]; simp
        have hj0 : H M j 0 = j.val := by
          dsimp only [H]
          have hemp : Finset.univ.filter (fun y : Fin n => y.val < (0 : Fin (n + 1)).val) = ∅ := by
            ext y; simp
          simp [hemp]
        have hnj : H M (Fin.last n) j = (n : ℤ) - (j.val : ℤ) := by
          dsimp only [H]
          have hall : Finset.univ.filter (fun x : Fin n => x.val < (Fin.last n).val) = Finset.univ := by
            ext x; simp [x.isLt]
          rw [hall, Finset.sum_comm]
          have hinner : ∀ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val),
              ∑ i' : Fin n, M.1 i' j' = 1 := fun j' _ => M.2.2.2.1 j'
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (fun y : Fin n => y.val < j.val)).card = j.val := by
            have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
            have hbij : (Finset.univ.filter (fun y : Fin n => y.val < j.val)).card = (Finset.range j.val).card := by
              refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
              · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact Finset.mem_range.mpr hy
              · intro y1 _ y2 _ h; exact Fin.ext h
              · intro k hk; have hk' := Finset.mem_range.mp hk
                exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
            rw [hbij, Finset.card_range]
          rw [hcard]; simp only [Fin.val_last]; ring
        have hjn : H M j (Fin.last n) = (n : ℤ) - (j.val : ℤ) := by
          dsimp only [H]
          have hall : Finset.univ.filter (fun y : Fin n => y.val < (Fin.last n).val) = Finset.univ := by
            ext y; simp [y.isLt]
          simp_rw [hall]
          have hinner : ∀ i' ∈ Finset.univ.filter (fun x : Fin n => x.val < j.val),
              ∑ j' : Fin n, M.1 i' j' = 1 := fun i' _ => M.2.2.1 i'
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (fun x : Fin n => x.val < j.val)).card = j.val := by
            have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
            have hbij : (Finset.univ.filter (fun x : Fin n => x.val < j.val)).card = (Finset.range j.val).card := by
              refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact Finset.mem_range.mpr hx
              · intro x1 _ x2 _ h; exact Fin.ext h
              · intro k hk; have hk' := Finset.mem_range.mp hk
                exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
            rw [hbij, Finset.card_range]
          rw [hcard]; simp only [Fin.val_last]; ring
        have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [mod3]
        · rw [h0j]; omega
        · rw [hj0]; omega
        · rw [hnj]; omega
        · rw [hjn]; omega⟩
  have hdh_toCol : ∀ (M : Asm) (i : Fin (n + 1)) (j : Fin n),
      dh (toCol M) i j = 1 - 2 * ∑ i' ∈ Finset.univ.filter (fun x : Fin n => x.val < i.val), M.1 i' j := by
    intro M i j
    have hpm : H M i j.succ - H M i j.castSucc = 1 ∨ H M i j.succ - H M i j.castSucc = -1 := by
      rw [hH_horiz]
      rcases M.2.2.2.2.2 j i.val with h0 | h0 <;> rw [h0] <;> simp
    have hst := (hmod3_step _ _ hpm).2
    rw [hH_horiz] at hst
    exact hst
  have hdv_toCol : ∀ (M : Asm) (i : Fin n) (j : Fin (n + 1)),
      dv (toCol M) i j = 1 - 2 * ∑ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val), M.1 i j' := by
    intro M i j
    have hpm : H M i.succ j - H M i.castSucc j = 1 ∨ H M i.succ j - H M i.castSucc j = -1 := by
      rw [hH_vert]
      rcases M.2.2.2.2.1 i j.val with h0 | h0 <;> rw [h0] <;> simp
    have hst := (hmod3_step _ _ hpm).2
    rw [hH_vert] at hst
    exact hst
  have hright : Function.RightInverse toCol toAsm := by
    intro M
    apply Subtype.ext
    funext i j
    dsimp only [toAsm]
    rw [hdh_toCol M i.castSucc j, hdh_toCol M i.succ j]
    have hfilt : Finset.univ.filter (fun x : Fin n => x.val < i.succ.val) =
        insert i (Finset.univ.filter (fun x : Fin n => x.val < i.castSucc.val)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    have hnm : i ∉ Finset.univ.filter (fun x : Fin n => x.val < i.castSucc.val) := by simp
    rw [hfilt, Finset.sum_insert hnm]
    omega
  have hleft : Function.LeftInverse toCol toAsm := by
    intro col
    apply Subtype.ext
    funext i j
    have hdv_eq : ∀ (k : Fin n), dv (toCol (toAsm col)) k j = dv col k j := by
      intro k
      rw [hdv_toCol (toAsm col) k j]
      dsimp only [toAsm]
      have hcongr : ∑ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val),
          (dh col k.castSucc j' - dh col k.succ j') / 2 =
          ∑ j' ∈ Finset.univ.filter (fun y : Fin n => y.val < j.val),
            (q col k j'.succ - q col k j'.castSucc) :=
        Finset.sum_congr rfl (fun j' _ => hM_eq_q col k j')
      rw [hcongr, hsum_filter_lt (fun y => q col k y) j.val]
      have hmin : (⟨min j.val n, by omega⟩ : Fin (n + 1)) = j := by
        apply Fin.ext; simp [Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
      rw [hmin]
      have hq0 : q col k 0 = 0 := by dsimp only [q]; rw [hdv_0]; norm_num
      rw [hq0, sub_zero]
      dsimp only [q]
      rcases hst_pm (col.1 k.castSucc j) (col.1 k.succ j) with h | h <;> dsimp only [dv] <;> rw [h] <;> omega
    rcases i with ⟨iv, hiv⟩
    induction iv with
    | zero =>
      apply Fin.ext
      have h1 := ((toCol (toAsm col)).2.2 j).1
      have h2 := (col.2.2 j).1
      exact h1.trans h2.symm
    | succ iv ih =>
      have hiv' : iv < n := by omega
      let k : Fin n := ⟨iv, hiv'⟩
      have hk_cast : (⟨iv, by omega⟩ : Fin (n + 1)) = k.castSucc := Fin.ext rfl
      have hk_succ : (⟨iv + 1, hiv⟩ : Fin (n + 1)) = k.succ := Fin.ext rfl
      have hprev : (toCol (toAsm col)).1 k.castSucc j = col.1 k.castSucc j := ih (by omega)
      have h1 := (toCol (toAsm col)).2.1 k.castSucc j k.succ j (Or.inl ⟨by simp, rfl⟩)
      have h2 := col.2.1 k.castSucc j k.succ j (Or.inl ⟨by simp, rfl⟩)
      have hdv := hdv_eq k
      dsimp only [dv] at hdv
      rw [hprev] at h1 hdv
      rw [hk_succ]
      exact hst_inj (col.1 k.castSucc j) ((toCol (toAsm col)).1 k.succ j) (col.1 k.succ j) h1 h2 hdv
  refine ⟨⟨toAsm, toCol, hleft, hright⟩, ?_⟩
  intro col i j
  dsimp only [toAsm]
  have h1 := col.2.1 i.castSucc j.castSucc i.castSucc j.succ (Or.inr ⟨rfl, by simp⟩)
  have h2 := col.2.1 i.castSucc j.succ i.succ j.succ (Or.inl ⟨by simp, rfl⟩)
  have h3 := col.2.1 i.castSucc j.castSucc i.succ j.castSucc (Or.inl ⟨by simp, rfl⟩)
  have h4 := col.2.1 i.succ j.castSucc i.succ j.succ (Or.inr ⟨rfl, by simp⟩)
  rw [← hst_card2 _ _ _ _ h1 h2 h3 h4]
  have e1 := hst_pm (col.1 i.castSucc j.castSucc) (col.1 i.castSucc j.succ)
  have e2 := hst_pm (col.1 i.succ j.castSucc) (col.1 i.succ j.succ)
  change (st (col.1 i.castSucc j.castSucc) (col.1 i.castSucc j.succ) -
          st (col.1 i.succ j.castSucc) (col.1 i.succ j.succ)) / 2 ≠ 0 ↔
         st (col.1 i.castSucc j.castSucc) (col.1 i.castSucc j.succ) ≠
          st (col.1 i.succ j.castSucc) (col.1 i.succ j.succ)
  constructor <;> intro h <;> omega
