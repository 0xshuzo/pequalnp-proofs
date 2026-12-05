import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24648_aux
open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (b : ℕ) :
    Nat.testBit (maskOf N p) b = (decide (b < N) && p b) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N+1) p = (if p N then maskOf N p ||| (1 <<< N) else maskOf N p) := by
      simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    rcases Nat.lt_trichotomy b N with hb | hb | hb
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, hb, show b < N + 1 by omega, show N ≠ b by omega]
    · subst hb; split_ifs with hp <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, hp]
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, show ¬ b < N by omega, show ¬ b < N + 1 by omega, show N ≠ b by omega]

theorem getRel_append (c : List ℕ) (a i : ℕ) :
    getRel (c ++ [a]) i = if i - 1 < c.length then getRel c i else if i - 1 = c.length then a else 0 := by
  unfold getRel
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · simp [List.getD_eq_getElem?_getD, h2]
  · rw [List.getD_eq_default]; simp; omega

theorem getRel_take (c : List ℕ) (L i : ℕ) (h : i - 1 < L) : getRel (c.take L) i = getRel c i := by
  unfold getRel
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]


def BLE (s t : List ℕ) : Prop :=
  ∀ i b, Nat.testBit (getRel s i) b = true → Nat.testBit (getRel t i) b = true

def Bnd (N : ℕ) (s : List ℕ) : Prop := ∀ i b, Nat.testBit (getRel s i) b = true → b < N

def stp (n r m : ℕ) (prv : List ℕ) (cur : List ℕ) (rl : Rule) : List ℕ :=
  cur ++ [evalRule n r m prv cur rl]

theorem round_fold (n r m : ℕ) (R : List Rule) (prv : List ℕ) :
    round n r m R prv = R.foldl (stp n r m prv) [] := rfl

theorem fold_length (n r m : ℕ) (prv : List ℕ) (R : List Rule) :
    ∀ c, (R.foldl (stp n r m prv) c).length = c.length + R.length := by
  induction R with
  | nil => intro c; simp
  | cons rl R ih => intro c; simp [List.foldl_cons, ih, stp]; omega

theorem fold_prefix (n r m : ℕ) (prv : List ℕ) (R : List Rule) :
    ∀ c, ∃ d, R.foldl (stp n r m prv) c = c ++ d := by
  induction R with
  | nil => intro c; exact ⟨[], by simp⟩
  | cons rl R ih =>
    intro c
    obtain ⟨d, hd⟩ := ih (stp n r m prv c rl)
    exact ⟨evalRule n r m prv c rl :: d, by rw [List.foldl_cons, hd]; simp [stp]⟩

theorem fold_congr (n r m : ℕ) (p1 p2 : List ℕ) (R : List Rule)
    (h : ∀ rl ∈ R, ∀ c, evalRule n r m p1 c rl = evalRule n r m p2 c rl) :
    ∀ c, R.foldl (stp n r m p1) c = R.foldl (stp n r m p2) c := by
  induction R with
  | nil => intro c; rfl
  | cons rl R ih =>
    intro c
    simp only [List.foldl_cons]
    have e : stp n r m p1 c rl = stp n r m p2 c rl := by
      simp [stp, h rl List.mem_cons_self c]
    rw [e]; exact ih (fun rl' hm c' => h rl' (List.mem_cons_of_mem _ hm) c') _

theorem ble_append (c1 c2 : List ℕ) (a1 a2 : ℕ) (hc : BLE c1 c2) (hl : c1.length = c2.length)
    (ha : ∀ b, Nat.testBit a1 b = true → Nat.testBit a2 b = true) :
    BLE (c1 ++ [a1]) (c2 ++ [a2]) := by
  intro i b
  rw [getRel_append, getRel_append, ← hl]
  split_ifs
  · exact hc i b
  · exact ha b
  · exact id

theorem bnd_append (N : ℕ) (c : List ℕ) (a : ℕ) (hc : Bnd N c)
    (ha : ∀ b, Nat.testBit a b = true → b < N) : Bnd N (c ++ [a]) := by
  intro i b
  rw [getRel_append]
  split_ifs
  · exact hc i b
  · exact ha b
  · simp

theorem eval_mono (n r m : ℕ) (rl : Rule) (hn : ∀ i, rl ≠ Rule.not i) (p1 p2 c1 c2 : List ℕ)
    (hp : BLE p1 p2) (hc : BLE c1 c2) :
    ∀ b, Nat.testBit (evalRule n r m p1 c1 rl) b = true →
      Nat.testBit (evalRule n r m p2 c2 rl) b = true := by
  cases rl with
  | E a b => intro x h; exact h
  | eq a b => intro x h; exact h
  | lt a b => intro x h; exact h
  | and i k =>
    intro x h; simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at h ⊢
    exact ⟨hc i x h.1, hc k x h.2⟩
  | or i k =>
    intro x h; simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hc i x h)
    · exact Or.inr (hc k x h)
  | ex a i =>
    intro x h; simp only [evalRule, testBit_maskOf, Bool.and_eq_true, List.any_eq_true] at h ⊢
    obtain ⟨h1, v, hv, h2⟩ := h
    exact ⟨h1, v, hv, hc i _ h2⟩
  | not i => exact absurd rfl (hn i)
  | prev i => intro x h; exact hp i x h

theorem eval_bnd (n r m : ℕ) (rl : Rule) (p c : List ℕ) (hp : Bnd (n ^ r) p) (hc : Bnd (n ^ r) c) :
    ∀ b, Nat.testBit (evalRule n r m p c rl) b = true → b < n ^ r := by
  cases rl with
  | E a b => intro x h; simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | eq a b => intro x h; simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | lt a b => intro x h; simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | ex a i => intro x h; simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | and i k =>
    intro x h; simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at h
    exact hc i x h.1
  | or i k =>
    intro x h; simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hc i x h
    · exact hc k x h
  | not i =>
    intro x h
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at h
    by_contra hx
    have h2 : Nat.testBit (getRel c i) x = false := by
      cases e : Nat.testBit (getRel c i) x
      · rfl
      · exact absurd (hc i x e) hx
    rw [h2] at h; simp [hx] at h
  | prev i => intro x h; exact hp i x h

theorem fold_bnd (n r m : ℕ) (p : List ℕ) (hp : Bnd (n ^ r) p) (R : List Rule) :
    ∀ c, Bnd (n ^ r) c → Bnd (n ^ r) (R.foldl (stp n r m p) c) := by
  induction R with
  | nil => intro c hc; exact hc
  | cons rl R ih =>
    intro c hc
    exact ih _ (bnd_append _ _ _ hc (eval_bnd n r m rl p c hp hc))

theorem fold_mono (n r m : ℕ) (p1 p2 : List ℕ) (hp : BLE p1 p2) (R : List Rule)
    (hR : ∀ i, Rule.not i ∉ R) :
    ∀ c1 c2, BLE c1 c2 → c1.length = c2.length →
      BLE (R.foldl (stp n r m p1) c1) (R.foldl (stp n r m p2) c2) := by
  induction R with
  | nil => intro c1 c2 hc _; exact hc
  | cons rl R ih =>
    intro c1 c2 hc hl
    have hrl : ∀ i, rl ≠ Rule.not i := by
      intro i h; subst h; exact hR i List.mem_cons_self
    apply ih (fun i hi => hR i (List.mem_cons_of_mem _ hi))
    · exact ble_append _ _ _ _ hc hl (eval_mono n r m rl hrl p1 p2 c1 c2 hp hc)
    · simp [stp, hl]


theorem iter_succ' (n r m : ℕ) (R : List Rule) :
    ∀ k s, iter n r m R (k + 1) s = round n r m R (iter n r m R k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih]; rfl

theorem round_take (n r m : ℕ) (R : List Rule) (L : ℕ)
    (h : ∀ i, Rule.prev i ∈ R → i - 1 < L) (prv : List ℕ) :
    round n r m R prv = round n r m R (prv.take L) := by
  rw [round_fold, round_fold]
  apply fold_congr
  intro rl hrl c
  cases rl with
  | prev i => simp only [evalRule]; rw [getRel_take _ _ _ (h i hrl)]
  | _ => rfl

def mu (L N : ℕ) (x : List ℕ) : ℕ :=
  ((Finset.range L ×ˢ Finset.range N).filter
    (fun q => Nat.testBit (getRel x (q.1 + 1)) q.2 = true)).card

theorem mu_le (L N : ℕ) (x : List ℕ) : mu L N x ≤ L * N := by
  unfold mu
  calc _ ≤ (Finset.range L ×ˢ Finset.range N).card := Finset.card_filter_le _ _
    _ = L * N := by simp

theorem mu_lt (L N : ℕ) (x y : List ℕ) (hxy : BLE x y) (hne : x ≠ y) (hx : Bnd N x) (hy : Bnd N y)
    (hlx : x.length = L) (hly : y.length = L) : mu L N x < mu L N y := by
  unfold mu
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hxy _ _ hq.2⟩
  · intro heq
    apply hne
    apply List.ext_getElem (by rw [hlx, hly])
    intro i hi1 hi2
    have hg : ∀ (z : List ℕ) (hz : i < z.length), getRel z (i + 1) = z[i] := by
      intro z hz; simp [getRel, List.getD_eq_getElem?_getD, hz]
    rw [← hg x hi1, ← hg y hi2]
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < N
    · have hmem : ∀ z : List ℕ, Nat.testBit (getRel z (i + 1)) b = true ↔
          (i, b) ∈ (Finset.range L ×ˢ Finset.range N).filter
            (fun q => Nat.testBit (getRel z (q.1 + 1)) q.2 = true) := by
        intro z; simp [Finset.mem_filter, hb, show i < L by omega]
      apply Bool.eq_iff_iff.mpr
      rw [hmem x, hmem y, heq]
    · have h1 : Nat.testBit (getRel x (i + 1)) b = false := by
        cases e : Nat.testBit (getRel x (i + 1)) b
        · rfl
        · exact absurd (hx _ _ e) hb
      have h2 : Nat.testBit (getRel y (i + 1)) b = false := by
        cases e : Nat.testBit (getRel y (i + 1)) b
        · rfl
        · exact absurd (hy _ _ e) hb
      rw [h1, h2]

theorem mu_mono (L N : ℕ) (x y : List ℕ) (hxy : BLE x y) : mu L N x ≤ mu L N y := by
  unfold mu
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, hxy _ _ hq.2⟩

end PEqualNP.Outside.L_lib_24648_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24648_aux in
theorem PEqualNP.Outside.L_lib_24648 : (
  ∀ (n r m : ℕ) (S A B : List PEqualNP.UniformTemplate.Rule), 1 ≤ n →
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∉ S) →
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ A) →
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∈ A → i ≤ S.length + A.length) →
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∉ B) →
    let T : List PEqualNP.UniformTemplate.Rule := S ++ A ++ B;
    ∀ k : ℕ, T.length * n ^ r ≤ k →
      PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0) = PEqualNP.UniformTemplate.iter n r m T (T.length * n ^ r) (T.map fun _ => 0)
  ) := by
  intro n r m S A B hn hS hA hAp hB T k hk
  have hT : T = S ++ A ++ B := rfl
  clear_value T
  set L := S.length + A.length with hL
  set N := n ^ r with hN
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hn
  set s0 : List ℕ := T.map fun _ => 0 with hs0
  have hprevT : ∀ i, Rule.prev i ∈ T → i - 1 < L := by
    intro i hi
    simp only [hT, List.mem_append, or_assoc] at hi
    rcases hi with hi | hi | hi
    · exact absurd hi (hS i)
    · have h1 := hAp i hi
      have h2 : 0 < A.length := List.length_pos_of_mem hi
      omega
    · exact absurd hi (hB i)
  have hprevSA : ∀ i, Rule.prev i ∈ S ++ A → i - 1 < L := by
    intro i hi; apply hprevT; rw [hT]; exact List.mem_append_left _ hi
  have hlenSA : (S ++ A).length = L := by simp [hL]
  have hpre : ∀ prv, (round n r m T prv).take L = round n r m (S ++ A) prv := by
    intro prv
    rw [round_fold, round_fold, hT, List.foldl_append]
    obtain ⟨d, hd⟩ := fold_prefix n r m prv B (List.foldl (stp n r m prv) [] (S ++ A))
    rw [hd]
    have : (List.foldl (stp n r m prv) [] (S ++ A)).length = L := by
      rw [fold_length]; simp [hL]
    rw [List.take_left' this]
  let x : ℕ → List ℕ := fun k => iter n r m (S ++ A) k (s0.take L)
  have hxs : ∀ k, x (k + 1) = round n r m (S ++ A) (x k) := fun k => iter_succ' _ _ _ _ _ _
  have hx : ∀ k, (iter n r m T k s0).take L = x k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ', hpre, hxs, ← ih, ← round_take _ _ _ _ _ hprevSA]
  have hs : ∀ k, iter n r m T (k + 1) s0 = round n r m T (x k) := by
    intro k; rw [iter_succ', round_take _ _ _ _ _ hprevT, hx]
  have hlen : ∀ k, (x k).length = L := by
    intro k
    cases k with
    | zero => simp [x, iter, hs0, hT, hL]
    | succ k => rw [hxs, round_fold, fold_length]; simp [hL]
  have hbnd : ∀ k, Bnd N (x k) := by
    intro k
    induction k with
    | zero =>
      intro i b h
      have : getRel (x 0) i = 0 := by
        simp only [x, iter, hs0, getRel, List.getD_eq_getElem?_getD, List.getElem?_take,
          List.getElem?_map]
        split_ifs <;> cases (T[i-1]?) <;> rfl
      rw [this] at h; simp at h
    | succ k ih =>
      rw [hxs, round_fold]
      exact fold_bnd n r m _ ih _ [] (by intro i b h; simp [getRel] at h)
  have hmono0 : BLE (x 0) (x 1) := by
    intro i b h
    have : getRel (x 0) i = 0 := by
      simp only [x, iter, hs0, getRel, List.getD_eq_getElem?_getD, List.getElem?_take,
        List.getElem?_map]
      split_ifs <;> cases (T[i-1]?) <;> rfl
    rw [this] at h; simp at h
  have hFmono : ∀ p1 p2, BLE p1 p2 → BLE (round n r m (S ++ A) p1) (round n r m (S ++ A) p2) := by
    intro p1 p2 hp
    rw [round_fold, round_fold, List.foldl_append, List.foldl_append]
    have hSeq : List.foldl (stp n r m p1) [] S = List.foldl (stp n r m p2) [] S := by
      apply fold_congr
      intro rl hrl c
      cases rl with
      | prev i => exact absurd hrl (hS i)
      | _ => rfl
    rw [hSeq]
    apply fold_mono n r m p1 p2 hp A hA
    · intro i b h; exact h
    · rfl
  have hmono : ∀ k, BLE (x k) (x (k + 1)) := by
    intro k
    induction k with
    | zero => exact hmono0
    | succ k ih =>
      have h := hFmono _ _ ih
      rw [← hxs k, ← hxs (k + 1)] at h
      exact h
  have hex : ∃ j ≤ L * N, x j = x (j + 1) := by
    by_contra hcon
    push_neg at hcon
    have hgrow : ∀ j, j ≤ L * N + 1 → j ≤ mu L N (x j) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := mu_lt L N (x j) (x (j + 1)) (hmono j) (hcon j (by omega)) (hbnd j) (hbnd (j + 1))
          (hlen j) (hlen (j + 1))
        omega
    have := hgrow (L * N + 1) le_rfl
    have := mu_le L N (x (L * N + 1))
    omega
  obtain ⟨j, hj, hjeq⟩ := hex
  have hstab : ∀ k, j ≤ k → x k = x j := by
    intro k hk
    induction k with
    | zero => have : j = 0 := by omega
              subst this; rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk with h | h
      · rw [← h]
      · rw [hxs, ih (by omega), ← hxs, ← hjeq]
  have hTlen : T.length = L + B.length := by rw [hT]; simp [hL]; omega
  by_cases hBe : B = []
  · have hsx : ∀ k, iter n r m T k s0 = x k := by
      intro k
      rw [← hx k, List.take_of_length_le]
      have : (iter n r m T k s0).length = T.length := by
        cases k with
        | zero => simp [iter, hs0]
        | succ k => rw [iter_succ', round_fold, fold_length]; simp
      rw [this, hTlen, hBe]; simp
    have hM : T.length * N = L * N := by rw [hTlen, hBe]; simp
    show iter n r m T k s0 = iter n r m T (T.length * N) s0
    rw [hsx, hsx, hstab k (by rw [hM] at hk; omega), hstab (T.length * N) (by rw [hM]; omega)]
  · have hB1 : 1 ≤ B.length := List.length_pos_iff.mpr hBe
    have hM : L * N + N ≤ T.length * N := by rw [hTlen, Nat.add_mul]; nlinarith
    show iter n r m T k s0 = iter n r m T (T.length * N) s0
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨M', hM'⟩ : ∃ M', T.length * N = M' + 1 := ⟨T.length * N - 1, by omega⟩
    rw [hM', hs, hs, hstab k' (by omega), hstab M' (by omega)]
