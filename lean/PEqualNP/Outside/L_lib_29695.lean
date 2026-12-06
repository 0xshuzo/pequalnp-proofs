import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29695

section G
variable {V : Type*}

def W (E : V → V → Prop) (f : ℕ → V) (k : ℕ) : Prop := ∀ i, i < k → E (f i) (f (i+1))

def cat (f g : ℕ → V) (k1 : ℕ) : ℕ → V := fun i => if i ≤ k1 then f i else g (i - k1)

theorem W_cat {E : V → V → Prop} {f g : ℕ → V} {k1 k2 : ℕ} (hf : W E f k1) (hg : W E g k2)
    (h : f k1 = g 0) : W E (cat f g k1) (k1 + k2) := by
  intro i hi
  unfold cat
  by_cases h1 : i + 1 ≤ k1
  · have h2 : i ≤ k1 := by omega
    simp only [h1, h2, if_true]; exact hf i (by omega)
  · by_cases h2 : i ≤ k1
    · have : i = k1 := by omega
      subst this
      simp only [h1, h2, if_true, if_false]
      rw [show i + 1 - i = 0 + 1 by omega, h]; exact hg 0 (by omega)
    · simp only [h1, h2, if_false]
      rw [show i + 1 - k1 = i - k1 + 1 by omega]
      exact hg (i - k1) (by omega)

theorem W_shift {E : V → V → Prop} {f : ℕ → V} {k m n : ℕ} (hf : W E f k) (hn : n ≤ k) :
    W E (fun i => f (m + i)) (n - m) := by
  intro i hi
  show E (f (m + i)) (f (m + (i + 1)))
  rw [← Nat.add_assoc]; exact hf (m + i) (by omega)

theorem W_mono {E : V → V → Prop} {f : ℕ → V} {k k' : ℕ} (hf : W E f k) (h : k' ≤ k) :
    W E f k' := fun i hi => hf i (by omega)

theorem cat_end {f g : ℕ → V} {k1 k2 : ℕ} (h : 0 < k2) : cat f g k1 (k1 + k2) = g k2 := by
  unfold cat; rw [if_neg (by omega)]; congr 1; omega

theorem cat_zero {f g : ℕ → V} {k1 : ℕ} : cat f g k1 0 = f 0 := by
  unfold cat; rw [if_pos (Nat.zero_le _)]

theorem exists_simple {E : V → V → Prop} {r z : V} (h : ∃ f k, f 0 = r ∧ f k = z ∧ W E f k) :
    ∃ f k, f 0 = r ∧ f k = z ∧ W E f k ∧ ∀ i j, i < j → j ≤ k → f i ≠ f j := by
  classical
  have hex : ∃ k, ∃ f : ℕ → V, f 0 = r ∧ f k = z ∧ W E f k := by
    obtain ⟨f, k, h⟩ := h; exact ⟨k, f, h⟩
  obtain ⟨f, h0, hk, hw⟩ := Nat.find_spec hex
  refine ⟨f, Nat.find hex, h0, hk, hw, ?_⟩
  intro i j hij hj heq
  apply Nat.find_min hex (show Nat.find hex - (j - i) < Nat.find hex by omega)
  refine ⟨fun l => if l ≤ i then f l else f (l + (j - i)), by simp [h0], ?_, ?_⟩
  · show (if Nat.find hex - (j - i) ≤ i then f (Nat.find hex - (j - i))
      else f (Nat.find hex - (j - i) + (j - i))) = z
    split_ifs with h1
    · rw [show Nat.find hex - (j - i) = i by omega, heq, show j = Nat.find hex by omega, hk]
    · rw [show Nat.find hex - (j - i) + (j - i) = Nat.find hex by omega, hk]
  · intro l hl
    show E (if l ≤ i then f l else f (l + (j - i))) (if l + 1 ≤ i then f (l + 1) else f (l + 1 + (j - i)))
    split_ifs with h1 h2 h2
    · exact hw l (by omega)
    · have : l = i := by omega
      subst this
      rw [heq, show l + 1 + (j - l) = j + 1 by omega]; exact hw j (by omega)
    · omega
    · rw [show l + 1 + (j - i) = l + (j - i) + 1 by omega]; exact hw _ (by omega)

theorem last_first (R : ℕ → V) (kR : ℕ) (Old Tgt : V → Prop) (h0 : Old (R 0))
    (hk : ¬ Old (R kR)) (ht : Tgt (R kR)) :
    ∃ m n, m < n ∧ n ≤ kR ∧ Old (R m) ∧ Tgt (R n) ∧ (∀ i, m < i → i ≤ kR → ¬ Old (R i)) ∧
      (∀ i, m < i → i < n → ¬ Tgt (R i)) := by
  classical
  have hm : Old (R (Nat.findGreatest (fun i => Old (R i)) kR)) :=
    Nat.findGreatest_spec (P := fun i => Old (R i)) (Nat.zero_le kR) h0
  have hmle : Nat.findGreatest (fun i => Old (R i)) kR ≤ kR := Nat.findGreatest_le kR
  have hmax : ∀ i, Nat.findGreatest (fun i => Old (R i)) kR < i → i ≤ kR → ¬ Old (R i) :=
    fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hmlt : Nat.findGreatest (fun i => Old (R i)) kR < kR := by
    rcases lt_or_eq_of_le hmle with h | h
    · exact h
    · rw [h] at hm; exact absurd hm hk
  have hex : ∃ n, Nat.findGreatest (fun i => Old (R i)) kR < n ∧ n ≤ kR ∧ Tgt (R n) :=
    ⟨kR, hmlt, le_rfl, ht⟩
  have hs := Nat.find_spec hex
  refine ⟨_, Nat.find hex, hs.1, hs.2.1, hm, hs.2.2, hmax, ?_⟩
  intro i h1 h2 h3
  exact Nat.find_min hex h2 ⟨h1, by omega, h3⟩


theorem cat_le {f g : ℕ → V} {k1 x : ℕ} (h : x ≤ k1) : cat f g k1 x = f x := by
  unfold cat; rw [if_pos h]

theorem cat_gt {f g : ℕ → V} {k1 x : ℕ} (h : k1 < x) : cat f g k1 x = g (x - k1) := by
  unfold cat; rw [if_neg (by omega)]

theorem W_one {E : V → V → Prop} {f : ℕ → V} {k i : ℕ} (hf : W E f k) (hi : i < k) :
    W E (fun x => f (i + x)) 1 := by
  intro x hx; obtain rfl : x = 0 := by omega
  simpa using hf i hi

theorem two_paths {E : V → V → Prop} {r z : V} (hrz : ¬ E r z) (hne : r ≠ z)
    (h0 : ∃ f k, f 0 = r ∧ f k = z ∧ W E f k)
    (hsep : ∀ x, x ≠ r → x ≠ z → ∃ f k, f 0 = r ∧ f k = z ∧ W E f k ∧ ∀ i, i ≤ k → f i ≠ x) :
    ∃ F kF G kG, F 0 = r ∧ F kF = z ∧ W E F kF ∧ G 0 = r ∧ G kG = z ∧ W E G kG ∧
      ∀ x y, 0 < x → x < kF → 0 < y → y < kG → F x ≠ G y := by
  obtain ⟨P, k, hP0, hPk, hPw, hPs⟩ := exists_simple h0
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exact absurd (hP0.symm.trans hPk) hne
      · have := hPw 0 (by omega)
        simp only [zero_add, hP0, hPk] at this
        exact absurd this hrz
    · exact h
  have hPne : ∀ i j, i ≤ k → j ≤ k → i ≠ j → P i ≠ P j := by
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hPs i j h hj
    · exact fun e => hPs j i h hi e.symm
  let Inv : ℕ → Prop := fun i => ∃ (A : ℕ → V) (kA : ℕ) (B : ℕ → V) (kB j : ℕ),
    A 0 = r ∧ A kA = P i ∧ W E A kA ∧ B 0 = r ∧ B kB = P j ∧ W E B kB ∧ i < j ∧ j ≤ k ∧
    (∀ m, 0 < m → m < kA → ∀ l, i ≤ l → l ≤ k → A m ≠ P l) ∧
    (∀ m, 0 < m → m < kB → ∀ l, i ≤ l → l ≤ k → B m ≠ P l) ∧
    (∀ m m', 0 < m → m < kA → 0 < m' → m' < kB → A m ≠ B m')
  have base : Inv 1 := by
    have h1r : P 1 ≠ r := by rw [← hP0]; exact hPne 1 0 (by omega) (by omega) (by omega)
    have h1z : P 1 ≠ z := by rw [← hPk]; exact hPne 1 k (by omega) le_rfl (by omega)
    obtain ⟨R, kR, hR0, hRk, hRw, hRav⟩ := hsep (P 1) h1r h1z
    obtain ⟨m, n, hmn, hnk, hm, hn, hmax, hmin⟩ := last_first R kR (fun v => v = r)
      (fun v => ∃ l, 2 ≤ l ∧ l ≤ k ∧ v = P l) hR0
      (by show ¬ R kR = r; rw [hRk]; exact Ne.symm hne)
      ⟨k, hk2, le_rfl, hRk.trans hPk.symm⟩
    obtain ⟨l, hl2, hlk, hl⟩ := hn
    refine ⟨P, 1, fun i => R (m + i), n - m, l, hP0, rfl, W_mono hPw (by omega),
      by simpa using hm, ?_, W_shift hRw hnk, by omega, hlk, ?_, ?_, ?_⟩
    · show R (m + (n - m)) = P l
      rw [show m + (n - m) = n by omega]; exact hl
    · intro x hx1 hx2; omega
    · intro x hx1 hx2 l' hl1 hl2 he
      rcases Nat.lt_or_ge l' 2 with h | h
      · have : l' = 1 := by omega
        subst this; exact hRav (m + x) (by omega) he
      · exact hmin (m + x) (by omega) (by omega) ⟨l', h, hl2, he⟩
    · intro x y _ hx2; omega
  have step : ∀ i, 1 ≤ i → i + 1 < k → Inv i → Inv (i+1) := by
    rintro i hi1 hik ⟨A, kA, B, kB, j, hA0, hAk, hAw, hB0, hBk, hBw, hij, hjk, hAi, hBi, hAB⟩
    have hAP : ∀ m, m ≤ kA → ∀ l, i < l → l ≤ k → A m ≠ P l := by
      intro m hm l hl1 hl2
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, hA0, ← hP0]; exact hPne 0 l (by omega) hl2 (by omega)
      rcases Nat.lt_or_ge m kA with h | h
      · exact hAi m h0 h l (by omega) hl2
      · rw [show m = kA by omega, hAk]; exact hPne i l (by omega) hl2 (by omega)
    by_cases hj : i + 1 < j
    · refine ⟨cat A (fun x => P (i + x)) kA, kA + 1, B, kB, j, by rw [cat_zero, hA0], ?_,
        W_cat hAw (W_one hPw (by omega)) (by simp [hAk]), hB0, hBk, hBw, hj, hjk, ?_, ?_, ?_⟩
      · rw [cat_end (by omega)]
      · intro x hx1 hx2 l hl1 hl2
        rw [cat_le (by omega)]; exact hAP x (by omega) l (by omega) hl2
      · intro x hx1 hx2 l hl1 hl2; exact hBi x hx1 hx2 l (by omega) hl2
      · intro x y hx1 hx2 hy1 hy2
        rw [cat_le (by omega)]
        rcases Nat.lt_or_ge x kA with h | h
        · exact hAB x y hx1 h hy1 hy2
        · rw [show x = kA by omega, hAk]; exact fun e => hBi y hy1 hy2 i le_rfl (by omega) e.symm
    have hj' : j = i + 1 := by omega
    subst hj'
    have h1r : P (i+1) ≠ r := by rw [← hP0]; exact hPne _ 0 (by omega) (by omega) (by omega)
    have h1z : P (i+1) ≠ z := by rw [← hPk]; exact hPne _ k (by omega) le_rfl (by omega)
    have hBP : ∀ m, m ≤ kB → ∀ l, i ≤ l → l ≤ k → l ≠ i + 1 → B m ≠ P l := by
      intro m hm l hl1 hl2 hl3
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, hB0, ← hP0]; exact hPne 0 l (by omega) hl2 (by omega)
      rcases Nat.lt_or_ge m kB with h | h
      · exact hBi m h0 h l hl1 hl2
      · rw [show m = kB by omega, hBk]; exact hPne _ l (by omega) hl2 (Ne.symm hl3)
    obtain ⟨R, kR, hR0, hRk, hRw, hRav⟩ := hsep (P (i+1)) h1r h1z
    obtain ⟨m, n, hmn, hnk, hm, hn, hmax, hmin⟩ := last_first R kR
      (fun v => (∃ m, m ≤ kA ∧ A m = v) ∨ (∃ m, m ≤ kB ∧ B m = v))
      (fun v => ∃ l, i + 2 ≤ l ∧ l ≤ k ∧ v = P l)
      (Or.inl ⟨0, Nat.zero_le _, hA0.trans hR0.symm⟩)
      (by
        rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
        · exact hAP x hx k (by omega) le_rfl (he.trans (hRk.trans hPk.symm))
        · exact hBP x hx k (by omega) le_rfl (by omega) (he.trans (hRk.trans hPk.symm)))
      ⟨k, by omega, le_rfl, hRk.trans hPk.symm⟩
    obtain ⟨l, hl2, hlk, hl⟩ := hn
    have hRP : ∀ y, m < y → y < n → ∀ l', i + 1 ≤ l' → l' ≤ k → R y ≠ P l' := by
      intro y hy1 hy2 l' hl1 hl2 he
      rcases Nat.lt_or_ge (i + 1) l' with h | h
      · exact hmin y hy1 hy2 ⟨l', by omega, hl2, he⟩
      · rw [show l' = i + 1 by omega] at he; exact hRav y (by omega) he
    have hRA : ∀ y, m < y → y ≤ kR → ∀ x, x ≤ kA → A x ≠ R y :=
      fun y hy1 hy2 x hx he => hmax y hy1 hy2 (Or.inl ⟨x, hx, he⟩)
    have hRB : ∀ y, m < y → y ≤ kR → ∀ x, x ≤ kB → B x ≠ R y :=
      fun y hy1 hy2 x hx he => hmax y hy1 hy2 (Or.inr ⟨x, hx, he⟩)
    have hBend : cat A (fun x => R (m + x)) 0 (0 + (n - m)) = P l := by
      rw [cat_end (by omega)]; show R (m + (n - m)) = P l
      rw [show m + (n - m) = n by omega]; exact hl
    clear hBend
    rcases hm with ⟨ma, hma, hmeq⟩ | ⟨mb, hmb, hmeq⟩
    · refine ⟨B, kB, cat A (fun x => R (m + x)) ma, ma + (n - m), l, hB0, hBk, hBw,
        by rw [cat_zero, hA0], ?_, W_cat (W_mono hAw hma) (W_shift hRw hnk) (by simp [hmeq]),
        by omega, hlk, ?_, ?_, ?_⟩
      · rw [cat_end (by omega)]; show R (m + (n - m)) = P l
        rw [show m + (n - m) = n by omega]; exact hl
      · intro x hx1 hx2 l' hl1 hl2; exact hBi x hx1 hx2 l' (by omega) hl2
      · intro y hy1 hy2 l' hl1 hl2
        by_cases hy : y ≤ ma
        · rw [cat_le hy]; exact hAP y (by omega) l' (by omega) hl2
        · rw [cat_gt (by omega)]; exact hRP (m + (y - ma)) (by omega) (by omega) l' hl1 hl2
      · intro x y hx1 hx2 hy1 hy2
        by_cases hy : y ≤ ma
        · rw [cat_le hy]
          rcases Nat.lt_or_ge y kA with h | h
          · exact fun e => hAB y x hy1 h hx1 hx2 e.symm
          · rw [show y = kA by omega, hAk]
            exact hBi x hx1 hx2 i le_rfl (by omega)
        · rw [cat_gt (by omega)]
          exact hRB (m + (y - ma)) (by omega) (by omega) x (by omega)
    · have hmb' : mb < kB := by
        rcases Nat.lt_or_ge mb kB with h | h
        · exact h
        · exfalso; rw [show mb = kB by omega, hBk] at hmeq; exact hRav m (by omega) hmeq.symm
      refine ⟨cat A (fun x => P (i + x)) kA, kA + 1, cat B (fun x => R (m + x)) mb,
        mb + (n - m), l, by rw [cat_zero, hA0], ?_,
        W_cat hAw (W_one hPw (by omega)) (by simp [hAk]), by rw [cat_zero, hB0], ?_,
        W_cat (W_mono hBw hmb) (W_shift hRw hnk) (by simp [hmeq]), by omega, hlk, ?_, ?_, ?_⟩
      · rw [cat_end (by omega)]
      · rw [cat_end (by omega)]; show R (m + (n - m)) = P l
        rw [show m + (n - m) = n by omega]; exact hl
      · intro x hx1 hx2 l' hl1 hl2
        rw [cat_le (by omega)]; exact hAP x (by omega) l' (by omega) hl2
      · intro y hy1 hy2 l' hl1 hl2
        by_cases hy : y ≤ mb
        · rw [cat_le hy]; exact hBi y hy1 (by omega) l' (by omega) hl2
        · rw [cat_gt (by omega)]; exact hRP (m + (y - mb)) (by omega) (by omega) l' hl1 hl2
      · intro x y hx1 hx2 hy1 hy2
        rw [cat_le (show x ≤ kA by omega)]
        by_cases hy : y ≤ mb
        · rw [cat_le hy]
          rcases Nat.lt_or_ge x kA with h | h
          · exact hAB x y hx1 h hy1 (by omega)
          · rw [show x = kA by omega, hAk]
            exact fun e => hBi y hy1 (by omega) i le_rfl (by omega) e.symm
        · rw [cat_gt (by omega)]
          exact hRA (m + (y - mb)) (by omega) (by omega) x (by omega)
  have hInv : ∀ d, d + 2 ≤ k → Inv (d + 1) := by
    intro d
    induction d with
    | zero => intro _; exact base
    | succ d ih => intro h; exact step (d + 1) (by omega) (by omega) (ih (by omega))
  obtain ⟨A, kA, B, kB, j, hA0, hAk, hAw, hB0, hBk, hBw, hij, hjk, hAi, hBi, hAB⟩ :=
    hInv (k - 2) (by omega)
  have hj : j = k := by omega
  have hBk' : B kB = z := by rw [hBk, hj, hPk]
  refine ⟨cat A (fun x => P (k - 2 + 1 + x)) kA, kA + 1, B, kB, by rw [cat_zero, hA0], ?_,
    W_cat hAw (W_one hPw (by omega)) (by simp [hAk]), hB0, hBk', hBw, ?_⟩
  · rw [cat_end (by omega)]; show P (k - 2 + 1 + 1) = z
    rw [show k - 2 + 1 + 1 = k by omega]; exact hPk
  · intro x y hx1 hx2 hy1 hy2
    rw [cat_le (show x ≤ kA by omega)]
    rcases Nat.lt_or_ge x kA with h | h
    · exact hAB x y hx1 h hy1 hy2
    · rw [show x = kA by omega, hAk]
      exact fun e => hBi y hy1 hy2 (k - 2 + 1) le_rfl (by omega) e.symm

end G
end PEqualNP.Outside.L_lib_29695

namespace PEqualNP.Outside.L_lib_29695

inductive VV | R | A | B | Z | v (n : ℕ)

def EE (N : List (List ℕ)) (s t : ℕ) (C1 C2 : ℕ → Prop) : VV → VV → Prop
  | .R, .v x => x = s ∨ x = t
  | .v x, .v y => ¬ C1 x ∧ ¬ C2 x ∧ y ∈ N.getD x []
  | .v x, .A => C1 x
  | .v x, .B => C2 x
  | .A, .Z => True
  | .B, .Z => True
  | _, _ => False

def unv : VV → ℕ
  | .v n => n
  | _ => 0

section I
variable {N : List (List ℕ)} {s t : ℕ} {C1 C2 : ℕ → Prop}

theorem EE_R (x : VV) : ¬ EE N s t C1 C2 x .R := by cases x <;> simp [EE]
theorem EE_Z (x : VV) : ¬ EE N s t C1 C2 .Z x := by cases x <;> simp [EE]
theorem EE_A (x : VV) (h : EE N s t C1 C2 .A x) : x = .Z := by cases x <;> simp_all [EE]
theorem EE_B (x : VV) (h : EE N s t C1 C2 .B x) : x = .Z := by cases x <;> simp_all [EE]
theorem EE_toZ (x : VV) (h : EE N s t C1 C2 x .Z) : x = .A ∨ x = .B := by
  cases x <;> simp_all [EE]

theorem lift (u : ℕ) (hu : u = s ∨ u = t) (r : ℕ → ℕ) (k : ℕ) (hr0 : r 0 = u)
    (hrk : C1 (r k) ∨ C2 (r k)) (hst : ∀ i, i < k → r (i+1) ∈ N.getD (r i) []) :
    ∃ f kf, f 0 = VV.R ∧ f kf = VV.Z ∧ W (EE N s t C1 C2) f kf ∧ ∀ i, i ≤ kf →
      (f i = .R ∨ f i = .Z ∨ (∃ i0, i0 ≤ k ∧ f i = .v (r i0)) ∨
        (f i = .A ∧ ∃ i0, i0 ≤ k ∧ C1 (r i0)) ∨ (f i = .B ∧ ∃ i0, i0 ≤ k ∧ C2 (r i0))) := by
  classical
  have hex : ∃ i, i ≤ k ∧ (C1 (r i) ∨ C2 (r i)) := ⟨k, le_rfl, hrk⟩
  obtain ⟨hk0, hC⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → ¬ C1 (r i) ∧ ¬ C2 (r i) := by
    intro i hi
    have := Nat.find_min hex hi
    exact ⟨fun h => this ⟨by omega, Or.inl h⟩, fun h => this ⟨by omega, Or.inr h⟩⟩
  set k0 := Nat.find hex with hk0def
  let e : VV := if C1 (r k0) then .A else .B
  have he : (e = .A ∧ C1 (r k0)) ∨ (e = .B ∧ C2 (r k0)) := by
    by_cases h : C1 (r k0)
    · left; exact ⟨if_pos h, h⟩
    · right; exact ⟨if_neg h, hC.resolve_left h⟩
  let f : ℕ → VV := fun i =>
    if i = 0 then .R else if i ≤ k0 + 1 then .v (r (i - 1)) else if i = k0 + 2 then e else .Z
  refine ⟨f, k0 + 3, by simp [f], by simp [f], ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have : f (0 + 1) = .v (r 0) := by simp [f]
      rw [this]; simp only [f, if_pos rfl, EE]; rw [hr0]; exact hu
    rcases Nat.lt_or_ge i (k0 + 1) with h1 | h1
    · have e1 : f i = .v (r (i - 1)) := by simp only [f]; rw [if_neg (by omega), if_pos (by omega)]
      have e2 : f (i + 1) = .v (r i) := by
        simp only [f]; rw [if_neg (by omega), if_pos (by omega)]; congr 2
      rw [e1, e2]
      have := hmin (i - 1) (by omega)
      refine ⟨this.1, this.2, ?_⟩
      have := hst (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    rcases Nat.lt_or_ge i (k0 + 2) with h2 | h2
    · have e1 : f i = .v (r k0) := by
        simp only [f]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
      have e2 : f (i + 1) = e := by
        simp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [e1, e2]
      rcases he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> exact h'
    · have e1 : f i = e := by
        simp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : f (i + 1) = .Z := by
        simp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e1, e2]
      rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> trivial
  · intro i hi
    simp only [f]
    split_ifs with h1 h2 h3
    · left; rfl
    · right; right; left; exact ⟨i - 1, by omega, rfl⟩
    · rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
      · right; right; right; left; exact ⟨h, k0, hk0, h'⟩
      · right; right; right; right; exact ⟨h, k0, hk0, h'⟩
    · right; left; rfl

theorem decode {F : ℕ → VV} {kF : ℕ} (hF0 : F 0 = .R) (hFk : F kF = .Z)
    (hW : W (EE N s t C1 C2) F kF) :
    ∃ (w : ℕ → ℕ) (kw : ℕ), kF = kw + 3 ∧ (w 0 = s ∨ w 0 = t) ∧ (∀ i, i ≤ kw → F (i+1) = .v (w i)) ∧
      (∀ i, i < kw → ¬ C1 (w i) ∧ ¬ C2 (w i) ∧ w (i+1) ∈ N.getD (w i) []) ∧
      ((F (kw + 2) = .A ∧ C1 (w kw)) ∨ (F (kw + 2) = .B ∧ C2 (w kw))) := by
  have hnoR : ∀ i, i < kF → F (i+1) ≠ .R := fun i hi h => EE_R _ (h ▸ hW i hi)
  have hnoZ : ∀ i, i < kF → F i ≠ .Z := fun i hi h => EE_Z _ (h ▸ hW i hi)
  have hnoA : ∀ i, i + 1 < kF → F i ≠ .A := fun i hi h =>
    hnoZ (i+1) hi (EE_A _ (h ▸ hW i (by omega)))
  have hnoB : ∀ i, i + 1 < kF → F i ≠ .B := fun i hi h =>
    hnoZ (i+1) hi (EE_B _ (h ▸ hW i (by omega)))
  have hkF : 3 ≤ kF := by
    rcases Nat.lt_or_ge kF 3 with h | h
    · exfalso
      interval_cases kF
      · rw [hF0] at hFk; cases hFk
      · have := hW 0 (by omega); rw [hF0] at this; simp only [zero_add, hFk] at this
        simp [EE] at this
      · have h1 := hW 0 (by omega); have h2 := hW 1 (by omega)
        rw [hF0] at h1; simp only [zero_add] at h1; rw [hFk] at h2
        rcases EE_toZ _ h2 with h | h <;> rw [h] at h1 <;> simp [EE] at h1
    · exact h
  have hv : ∀ i, 1 ≤ i → i + 1 < kF → F i = .v (unv (F i)) := by
    intro i hi1 hi2
    have a1 := hnoR (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at a1
    have a2 := hnoZ i (by omega); have a3 := hnoA i hi2; have a4 := hnoB i hi2
    revert a1 a2 a3 a4; cases F i <;> simp [unv]
  refine ⟨fun i => unv (F (i+1)), kF - 3, by omega, ?_, ?_, ?_, ?_⟩
  · have h1 := hW 0 (by omega); rw [hF0, hv 1 le_rfl (by omega)] at h1
    exact h1
  · intro i hi; exact hv (i+1) (by omega) (by omega)
  · intro i hi
    have h1 := hW (i+1) (by omega)
    rw [hv (i+1) (by omega) (by omega), hv (i+1+1) (by omega) (by omega)] at h1
    exact h1
  · have h2 := hW (kF - 3 + 2) (by omega)
    rw [show kF - 3 + 2 + 1 = kF by omega, hFk] at h2
    have h1 := hW (kF - 3 + 1) (by omega)
    rw [hv (kF - 3 + 1) (by omega) (by omega)] at h1
    rcases EE_toZ _ h2 with h | h <;> rw [h] at h1
    · left; exact ⟨h, h1⟩
    · right; exact ⟨h, h1⟩

end I
end PEqualNP.Outside.L_lib_29695

namespace PEqualNP.Outside.L_lib_29695

theorem mem_flat {N : List (List ℕ)} {x y : ℕ} (h : y ∈ N.getD x []) : y ∈ N.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : N[x]? with
  | none => simp [hx] at h
  | some l =>
    simp only [hx, Option.getD_some] at h
    exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? hx, h⟩

theorem lasso {N : List (List ℕ)} (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ N.getD (p i) []) :
    ∃ i0 a, 0 < a ∧ p (i0 + a) = p i0 := by
  classical
  let g : ℕ → {y // y ∈ N.flatten.toFinset} :=
    fun i => ⟨p (i+1), List.mem_toFinset.2 (mem_flat (hp i))⟩
  obtain ⟨i, j, hij, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have he : p (i+1) = p (j+1) := congrArg Subtype.val hg
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨i+1, j - i, by omega, by rw [show i + 1 + (j - i) = j + 1 by omega]; exact he.symm⟩
  · exact ⟨j+1, i - j, by omega, by rw [show j + 1 + (i - j) = i + 1 by omega]; exact he⟩

theorem cyc {N : List (List ℕ)} (p : ℕ → ℕ) (hp : ∀ i, p (i+1) ∈ N.getD (p i) [])
    (i0 a : ℕ) (ha : 0 < a) (hpa : p (i0 + a) = p i0) :
    (∀ n, p (i0 + (n+1) % a) ∈ N.getD (p (i0 + n % a)) []) ∧
      (∀ n, p (i0 + (n + a) % a) = p (i0 + n % a)) := by
  refine ⟨fun n => ?_, fun n => by rw [Nat.add_mod_right]⟩
  have hlt := Nat.mod_lt n ha
  rw [← Nat.mod_add_mod n a 1]
  by_cases h : n % a + 1 < a
  · rw [Nat.mod_eq_of_lt h, ← Nat.add_assoc]; exact hp _
  · rw [show n % a + 1 = a by omega, Nat.mod_self, Nat.add_zero, ← hpa,
      show i0 + a = i0 + n % a + 1 by omega]; exact hp _

theorem walk_out {N : List (List ℕ)} (ca : ℕ → ℕ) (hca : ∀ i, ca (i+1) ∈ N.getD (ca i) [])
    (w : ℕ → ℕ) (kw : ℕ) (hws : ∀ i, i < kw → w (i+1) ∈ N.getD (w i) [])
    (hwe : ∃ j, ca j = w kw) :
    ∃ p : ℕ → ℕ, p 0 = w 0 ∧ (∀ i, p (i+1) ∈ N.getD (p i) []) ∧
      ∀ i, (∃ j, j ≤ kw ∧ p i = w j) ∨ (∃ j, p i = ca j) := by
  obtain ⟨j0, hj0⟩ := hwe
  refine ⟨fun i => if i ≤ kw then w i else ca (j0 + (i - kw)), by simp, ?_, ?_⟩
  · intro i
    show (if i + 1 ≤ kw then w (i+1) else ca (j0 + (i + 1 - kw))) ∈
      N.getD (if i ≤ kw then w i else ca (j0 + (i - kw))) []
    by_cases h1 : i + 1 ≤ kw
    · rw [if_pos h1, if_pos (by omega)]; exact hws i (by omega)
    · rw [if_neg h1]
      by_cases h2 : i ≤ kw
      · rw [if_pos h2]
        have : i = kw := by omega
        subst this
        rw [← hj0, show i + 1 - i = 1 by omega]; exact hca j0
      · rw [if_neg h2, show j0 + (i + 1 - kw) = j0 + (i - kw) + 1 by omega]; exact hca _
  · intro i
    by_cases h : i ≤ kw
    · left; exact ⟨i, h, by simp [h]⟩
    · right; exact ⟨j0 + (i - kw), by simp [h]⟩

theorem fin2 {N : List (List ℕ)} (ca cb : ℕ → ℕ) (hca : ∀ i, ca (i+1) ∈ N.getD (ca i) [])
    (hcb : ∀ i, cb (i+1) ∈ N.getD (cb i) []) (hdis : ∀ i j, ca i ≠ cb j)
    (w : ℕ → ℕ) (kw : ℕ) (w' : ℕ → ℕ) (kw' : ℕ)
    (hw : ∀ i, i < kw → (¬ ∃ j, cb j = w i) ∧ w (i+1) ∈ N.getD (w i) [])
    (hwe : ∃ j, ca j = w kw)
    (hw' : ∀ i, i < kw' → (¬ ∃ j, ca j = w' i) ∧ w' (i+1) ∈ N.getD (w' i) [])
    (hwe' : ∃ j, cb j = w' kw')
    (hww : ∀ i j, i ≤ kw → j ≤ kw' → w i ≠ w' j) :
    ∃ p q : ℕ → ℕ, p 0 = w 0 ∧ q 0 = w' 0 ∧
      (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
  obtain ⟨p, hp0, hps, hpv⟩ := walk_out ca hca w kw (fun i hi => (hw i hi).2) hwe
  obtain ⟨q, hq0, hqs, hqv⟩ := walk_out cb hcb w' kw' (fun i hi => (hw' i hi).2) hwe'
  refine ⟨p, q, hp0, hq0, fun i => ⟨hps i, hqs i⟩, fun i j => ?_⟩
  rcases hpv i with ⟨i', hi', hp⟩ | ⟨i', hp⟩ <;> rcases hqv j with ⟨j', hj', hq⟩ | ⟨j', hq⟩ <;>
    rw [hp, hq]
  · exact hww i' j' hi' hj'
  · rcases Nat.lt_or_ge i' kw with h | h
    · exact fun e => (hw i' h).1 ⟨j', e.symm⟩
    · obtain ⟨j0, hj0⟩ := hwe
      rw [show i' = kw by omega, ← hj0]; exact hdis _ _
  · rcases Nat.lt_or_ge j' kw' with h | h
    · exact fun e => (hw' j' h).1 ⟨i', e⟩
    · obtain ⟨j0, hj0⟩ := hwe'
      rw [show j' = kw' by omega, ← hj0]; exact hdis _ _
  · exact hdis _ _

end PEqualNP.Outside.L_lib_29695

open PEqualNP.Outside.L_lib_29695 in
theorem PEqualNP.Outside.L_lib_29695 : ∀ (N : List (List ℕ)) (s t : ℕ),
  let Reach : ℕ → (ℕ → Prop) → (ℕ → Prop) → Prop := fun u Avoid Goal =>
    ∃ (r : ℕ → ℕ) (k : ℕ), r 0 = u ∧ Goal (r k) ∧
      (∀ i : ℕ, i < k → r (i + 1) ∈ N.getD (r i) []) ∧ (∀ i : ℕ, i ≤ k → ¬ Avoid (r i))
  (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) ↔
  (∃ (c1 c2 : ℕ → ℕ) (a b : ℕ), 0 < a ∧ 0 < b ∧
     (∀ i : ℕ, (c1 (i + 1) ∈ N.getD (c1 i) [] ∧ c2 (i + 1) ∈ N.getD (c2 i) [])) ∧
     (∀ i : ℕ, (c1 (i + a) = c1 i ∧ c2 (i + b) = c2 i)) ∧
     (∀ i j : ℕ, c1 i ≠ c2 j) ∧
     (∀ x : ℕ, (∀ i : ℕ, c1 i ≠ x) → (∀ i : ℕ, c2 i ≠ x) →
        ∃ u : ℕ, (u = s ∨ u = t) ∧ u ≠ x ∧
          Reach u (fun v => v = x) (fun v => ∃ i : ℕ, (c1 i = v ∨ c2 i = v))) ∧
     (∃ u : ℕ, (u = s ∨ u = t) ∧ (∀ i : ℕ, c1 i ≠ u) ∧
        Reach u (fun v => ∃ i : ℕ, c1 i = v) (fun v => ∃ i : ℕ, c2 i = v)) ∧
     (∃ u : ℕ, (u = s ∨ u = t) ∧ (∀ i : ℕ, c2 i ≠ u) ∧
        Reach u (fun v => ∃ i : ℕ, c2 i = v) (fun v => ∃ i : ℕ, c1 i = v))) := by
  intro N s t
  dsimp only
  constructor
  · rintro ⟨p, q, hp0, hq0, hst, hpq⟩
    obtain ⟨i0, a, ha, hpa⟩ := lasso p (fun i => (hst i).1)
    obtain ⟨j0, b, hb, hqb⟩ := lasso q (fun i => (hst i).2)
    obtain ⟨hc1s, hc1p⟩ := cyc p (fun i => (hst i).1) i0 a ha hpa
    obtain ⟨hc2s, hc2p⟩ := cyc q (fun i => (hst i).2) j0 b hb hqb
    refine ⟨fun n => p (i0 + n % a), fun n => q (j0 + n % b), a, b, ha, hb,
      fun i => ⟨hc1s i, hc2s i⟩, fun i => ⟨hc1p i, hc2p i⟩, fun i j => hpq _ _, ?_, ?_, ?_⟩
    · intro x _ _
      by_cases hpx : ∃ i, p i = x
      · obtain ⟨i', hi'⟩ := hpx
        refine ⟨t, Or.inr rfl, ?_, q, j0, hq0, ⟨0, Or.inr (by simp)⟩, fun i _ => (hst i).2,
          fun i _ => ?_⟩
        · rw [← hq0, ← hi']; exact fun e => hpq _ _ e.symm
        · rw [← hi']; exact fun e => hpq _ _ e.symm
      · push_neg at hpx
        refine ⟨s, Or.inl rfl, ?_, p, i0, hp0, ⟨0, Or.inl (by simp)⟩, fun i _ => (hst i).1,
          fun i _ => hpx i⟩
        rw [← hp0]; exact hpx 0
    · refine ⟨t, Or.inr rfl, fun i => ?_, q, j0, hq0, ⟨0, by simp⟩, fun i _ => (hst i).2,
        fun i _ => ?_⟩
      · rw [← hq0]; exact hpq _ _
      · rintro ⟨l, hl⟩; exact hpq _ _ hl
    · refine ⟨s, Or.inl rfl, fun i => ?_, p, i0, hp0, ⟨0, by simp⟩, fun i _ => (hst i).1,
        fun i _ => ?_⟩
      · rw [← hp0]; exact fun e => hpq _ _ e.symm
      · rintro ⟨l, hl⟩; exact hpq _ _ hl.symm
  · rintro ⟨c1, c2, a, b, ha, hb, hcs, hcp, hdis, hx, ⟨u2, hu2, hu2c, r2, k2, hr20, hr2g, hr2s,
      hr2a⟩, ⟨u3, hu3, hu3c, r3, k3, hr30, hr3g, hr3s, hr3a⟩⟩
    obtain ⟨f2, k2', hf20, hf2k, hf2w, hf2v⟩ := lift (N := N) (s := s) (t := t)
      (C1 := fun x => ∃ i, c1 i = x) (C2 := fun x => ∃ i, c2 i = x) u2 hu2 r2 k2 hr20
      (Or.inr hr2g) hr2s
    obtain ⟨f3, k3', hf30, hf3k, hf3w, hf3v⟩ := lift (N := N) (s := s) (t := t)
      (C1 := fun x => ∃ i, c1 i = x) (C2 := fun x => ∃ i, c2 i = x) u3 hu3 r3 k3 hr30
      (Or.inl hr3g) hr3s
    have use2 : ∀ x, (x = VV.A ∨ ∃ y, x = VV.v y ∧ ∃ i, c1 i = y) →
        ∃ f k, f 0 = VV.R ∧ f k = VV.Z ∧
          W (EE N s t (fun x => ∃ i, c1 i = x) (fun x => ∃ i, c2 i = x)) f k ∧
          ∀ i, i ≤ k → f i ≠ x := by
      intro x hx'
      refine ⟨f2, k2', hf20, hf2k, hf2w, fun i hi => ?_⟩
      rcases hf2v i hi with h | h | ⟨i0, hi0, h⟩ | ⟨h, i0, hi0, h'⟩ | ⟨h, _⟩ <;> rw [h] <;>
        rcases hx' with rfl | ⟨y, rfl, j, rfl⟩ <;> (try simp) <;>
        first
          | exact fun e => hr2a i0 hi0 ⟨j, e.symm⟩
          | exact (hr2a i0 hi0 h').elim
    have use3 : ∀ x, (x = VV.B ∨ ∃ y, x = VV.v y ∧ ∃ i, c2 i = y) →
        ∃ f k, f 0 = VV.R ∧ f k = VV.Z ∧
          W (EE N s t (fun x => ∃ i, c1 i = x) (fun x => ∃ i, c2 i = x)) f k ∧
          ∀ i, i ≤ k → f i ≠ x := by
      intro x hx'
      refine ⟨f3, k3', hf30, hf3k, hf3w, fun i hi => ?_⟩
      rcases hf3v i hi with h | h | ⟨i0, hi0, h⟩ | ⟨h, _⟩ | ⟨h, i0, hi0, h'⟩ <;> rw [h] <;>
        rcases hx' with rfl | ⟨y, rfl, j, rfl⟩ <;> (try simp) <;>
        first
          | exact fun e => hr3a i0 hi0 ⟨j, e.symm⟩
          | exact (hr3a i0 hi0 h').elim
    have hsep : ∀ x, x ≠ VV.R → x ≠ VV.Z → ∃ f k, f 0 = VV.R ∧ f k = VV.Z ∧
        W (EE N s t (fun x => ∃ i, c1 i = x) (fun x => ∃ i, c2 i = x)) f k ∧
        ∀ i, i ≤ k → f i ≠ x := by
      intro x hxR hxZ
      cases x with
      | R => exact absurd rfl hxR
      | Z => exact absurd rfl hxZ
      | A => exact use2 _ (Or.inl rfl)
      | B => exact use3 _ (Or.inl rfl)
      | v y =>
        by_cases hy1 : ∃ i, c1 i = y
        · exact use2 _ (Or.inr ⟨y, rfl, hy1⟩)
        by_cases hy2 : ∃ i, c2 i = y
        · exact use3 _ (Or.inr ⟨y, rfl, hy2⟩)
        obtain ⟨u, hu, huy, r, k, hr0, hrg, hrs, hra⟩ :=
          hx y (fun i h => hy1 ⟨i, h⟩) (fun i h => hy2 ⟨i, h⟩)
        have hrk : (∃ i, c1 i = r k) ∨ (∃ i, c2 i = r k) := by
          obtain ⟨i, h | h⟩ := hrg
          · exact Or.inl ⟨i, h⟩
          · exact Or.inr ⟨i, h⟩
        obtain ⟨f, kf, hf0, hfk, hfw, hfv⟩ := lift (N := N) (s := s) (t := t)
          (C1 := fun x => ∃ i, c1 i = x) (C2 := fun x => ∃ i, c2 i = x) u hu r k hr0 hrk hrs
        refine ⟨f, kf, hf0, hfk, hfw, fun i hi => ?_⟩
        rcases hfv i hi with h | h | ⟨i0, hi0, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> (try simp)
        exact hra i0 hi0
    have h0 : ∃ f k, f 0 = VV.R ∧ f k = VV.Z ∧
        W (EE N s t (fun x => ∃ i, c1 i = x) (fun x => ∃ i, c2 i = x)) f k := by
      obtain ⟨f, k, h1, h2, h3, _⟩ := hsep VV.A (by simp) (by simp)
      exact ⟨f, k, h1, h2, h3⟩
    obtain ⟨F, kF, G, kG, hF0, hFk, hFw, hG0, hGk, hGw, hFG⟩ :=
      two_paths (by simp [EE]) (by simp) h0 hsep
    obtain ⟨w, kw, hkF, hw0, hwF, hws, hwe⟩ := decode hF0 hFk hFw
    obtain ⟨w', kw', hkG, hw'0, hw'G, hw's, hw'e⟩ := decode hG0 hGk hGw
    have hww : ∀ i j, i ≤ kw → j ≤ kw' → w i ≠ w' j := fun i j hi hj e =>
      hFG (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)
        (by rw [hwF i hi, hw'G j hj, e])
    have h00 : w 0 ≠ w' 0 := hww 0 0 (by omega) (by omega)
    have hends : F (kw+2) ≠ G (kw'+2) := hFG _ _ (by omega) (by omega) (by omega) (by omega)
    have hc1s : ∀ i, c1 (i+1) ∈ N.getD (c1 i) [] := fun i => (hcs i).1
    have hc2s : ∀ i, c2 (i+1) ∈ N.getD (c2 i) [] := fun i => (hcs i).2
    have fin : ∀ p q : ℕ → ℕ, (p 0 = s ∨ p 0 = t) → (q 0 = s ∨ q 0 = t) → p 0 ≠ q 0 →
        (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) → (∀ i j, p i ≠ q j) →
        ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
          (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
      intro p q hp hq hne hst hd
      rcases hp with h | h <;> rcases hq with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact ⟨p, q, h, h', hst, hd⟩
      · exact ⟨q, p, h', h, fun i => ⟨(hst i).2, (hst i).1⟩, fun i j e => hd j i e.symm⟩
      · exact absurd (h.trans h'.symm) hne
    rcases hwe with ⟨hFA, hwC⟩ | ⟨hFB, hwC⟩ <;> rcases hw'e with ⟨hGA, hw'C⟩ | ⟨hGB, hw'C⟩
    · exact absurd (hFA.trans hGA.symm) hends
    · obtain ⟨p, q, hp0, hq0, hst, hd⟩ := fin2 c1 c2 hc1s hc2s hdis w kw w' kw'
        (fun i hi => ⟨(hws i hi).2.1, (hws i hi).2.2⟩) hwC
        (fun i hi => ⟨(hw's i hi).1, (hw's i hi).2.2⟩) hw'C hww
      exact fin p q (by rw [hp0]; exact hw0) (by rw [hq0]; exact hw'0) (by rw [hp0, hq0]; exact h00) hst hd
    · obtain ⟨p, q, hp0, hq0, hst, hd⟩ := fin2 c1 c2 hc1s hc2s hdis w' kw' w kw
        (fun i hi => ⟨(hw's i hi).2.1, (hw's i hi).2.2⟩) hw'C
        (fun i hi => ⟨(hws i hi).1, (hws i hi).2.2⟩) hwC (fun i j hi hj e => hww j i hj hi e.symm)
      exact fin p q (by rw [hp0]; exact hw'0) (by rw [hq0]; exact hw0) (by rw [hp0, hq0]; exact Ne.symm h00) hst hd
    · exact absurd (hFB.trans hGB.symm) hends
