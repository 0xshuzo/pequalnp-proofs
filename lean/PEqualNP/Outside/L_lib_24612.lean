import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24612_aux

open PEqualNP.UniformTemplate

def Ble (x y : List ℕ) : Prop :=
  ∀ i t, Nat.testBit (getRel x i) t = true → Nat.testBit (getRel y i) t = true

def Bnd (N : ℕ) (x : List ℕ) : Prop :=
  ∀ i t, Nat.testBit (getRel x i) t = true → t < N

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N + 1) p = (if p N then maskOf N p ||| (1 <<< N) else maskOf N p) := by
      simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : N ≠ t := by omega
        simp [h1, this, show t < N + 1 by omega]
      · by_cases h2 : t = N
        · subst h2; simp [hp]
        · have : N ≠ t := fun e => h2 e.symm
          simp [h1, this, show ¬ t < N + 1 by omega]
    · rw [if_neg hp, ih]
      by_cases h1 : t < N
      · simp [h1, show t < N + 1 by omega]
      · by_cases h2 : t = N
        · subst h2; simp [hp]
        · simp [h1, show ¬ t < N + 1 by omega]

lemma getRel_snoc (c : List ℕ) (v i : ℕ) :
    getRel (c ++ [v]) i = if i - 1 < c.length then getRel c i else if i - 1 = c.length then v else 0 := by
  unfold getRel
  by_cases h1 : i - 1 < c.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1, List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : i - 1 = c.length
    · rw [if_pos h2, h2, Nat.sub_self]; rfl
    · rw [if_neg h2]
      obtain ⟨k, hk⟩ : ∃ k, i - 1 - c.length = k + 1 := ⟨i - 1 - c.length - 1, by omega⟩
      rw [hk]; rfl

lemma getRel_zeros {α : Type} (L : List α) (i : ℕ) : getRel (L.map fun _ => (0 : ℕ)) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i - 1]? <;> rfl

lemma ble_snoc {c c' : List ℕ} {v v' : ℕ} (hc : Ble c c') (hl : c.length = c'.length)
    (hv : ∀ t, Nat.testBit v t = true → Nat.testBit v' t = true) : Ble (c ++ [v]) (c' ++ [v']) := by
  intro i t h
  rw [getRel_snoc] at h ⊢
  rw [← hl]
  split_ifs at h ⊢ with h1 h2
  · exact hc i t h
  · exact hv t h
  · simp at h

lemma bnd_snoc {N : ℕ} {c : List ℕ} {v : ℕ} (hc : Bnd N c) (hv : ∀ t, Nat.testBit v t = true → t < N) :
    Bnd N (c ++ [v]) := by
  intro i t h
  rw [getRel_snoc] at h
  split_ifs at h with h1 h2
  · exact hc i t h
  · exact hv t h
  · simp at h

lemma eval_mono (n r m : ℕ) (rl : Rule) (hrl : ∀ i, rl ≠ Rule.not i) {prv prv' cur cur' : List ℕ}
    (hp : Ble prv prv') (hc : Ble cur cur') :
    ∀ t, Nat.testBit (evalRule n r m prv cur rl) t = true → Nat.testBit (evalRule n r m prv' cur' rl) t = true := by
  intro t h
  cases rl with
  | E a b => simpa [evalRule] using h
  | eq a b => simpa [evalRule] using h
  | lt a b => simpa [evalRule] using h
  | and i k =>
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at h ⊢
    exact ⟨hc i t h.1, hc k t h.2⟩
  | or i k =>
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hc i t h)
    · exact Or.inr (hc k t h)
  | ex a i =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
    obtain ⟨ht, v, hv, hb⟩ := h
    exact ⟨ht, v, hv, hc i _ hb⟩
  | not i => exact absurd rfl (hrl i)
  | prev i => exact hp i t h

lemma eval_bnd (n r m : ℕ) (rl : Rule) (hrl : ∀ i, rl ≠ Rule.not i) {prv cur : List ℕ}
    (hp : Bnd (n ^ r) prv) (hc : Bnd (n ^ r) cur) :
    ∀ t, Nat.testBit (evalRule n r m prv cur rl) t = true → t < n ^ r := by
  intro t h
  cases rl with
  | E a b =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | eq a b =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | lt a b =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | and i k =>
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at h
    exact hc i t h.1
  | or i k =>
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hc i t h
    · exact hc k t h
  | ex a i =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | not i => exact absurd rfl (hrl i)
  | prev i => exact hp i t h

lemma fold_mono (n r m : ℕ) (L : List Rule) (hL : ∀ i, Rule.not i ∉ L) {prv prv' : List ℕ}
    (hp : Ble prv prv') : ∀ (cur cur' : List ℕ), Ble cur cur' → cur.length = cur'.length →
    Ble (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (L.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur') ∧
    (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length =
        (L.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur').length := by
  induction L with
  | nil => intro cur cur' hc hl; exact ⟨hc, hl⟩
  | cons rl L ih =>
    intro cur cur' hc hl
    simp only [List.foldl_cons]
    have hrl : ∀ i, rl ≠ Rule.not i := fun i e => hL i (e ▸ List.mem_cons_self ..)
    have hL' : ∀ i, Rule.not i ∉ L := fun i h => hL i (List.mem_cons_of_mem _ h)
    exact ih hL' _ _ (ble_snoc hc hl (eval_mono n r m rl hrl hp hc)) (by simp [hl])

lemma fold_bnd (n r m : ℕ) (L : List Rule) (hL : ∀ i, Rule.not i ∉ L) {prv : List ℕ}
    (hp : Bnd (n ^ r) prv) : ∀ (cur : List ℕ), Bnd (n ^ r) cur →
    Bnd (n ^ r) (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur) := by
  induction L with
  | nil => intro cur hc; exact hc
  | cons rl L ih =>
    intro cur hc
    simp only [List.foldl_cons]
    have hrl : ∀ i, rl ≠ Rule.not i := fun i e => hL i (e ▸ List.mem_cons_self ..)
    have hL' : ∀ i, Rule.not i ∉ L := fun i h => hL i (List.mem_cons_of_mem _ h)
    exact ih hL' _ (bnd_snoc hc (eval_bnd n r m rl hrl hp hc))

lemma fold_len (g : List ℕ → Rule → ℕ) (L : List Rule) :
    ∀ c : List ℕ, (L.foldl (fun cur rl => cur ++ [g cur rl]) c).length = c.length + L.length := by
  induction L with
  | nil => intro c; simp
  | cons rl L ih => intro c; simp only [List.foldl_cons]; rw [ih]; simp; omega

lemma round_len (n r m : ℕ) (L : List Rule) (prv : List ℕ) : (PEqualNP.UniformTemplate.round n r m L prv).length = L.length := by
  unfold PEqualNP.UniformTemplate.round; rw [fold_len]; simp

lemma fold_congr (n r m : ℕ) {prv prv' : List ℕ} (L : List Rule)
    (h : ∀ i, Rule.prev i ∈ L → getRel prv i = getRel prv' i) : ∀ cur : List ℕ,
    L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur =
    L.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur := by
  induction L with
  | nil => intro cur; rfl
  | cons rl L ih =>
    intro cur
    simp only [List.foldl_cons]
    have h' : ∀ i, Rule.prev i ∈ L → getRel prv i = getRel prv' i :=
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    have e : evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
      cases rl with
      | prev i => exact h i (List.mem_cons_self ..)
      | _ => rfl
    rw [e]; exact ih h' _

def tailRun (n r m : ℕ) (B : List Rule) (c : List ℕ) : List ℕ :=
  B.foldl (fun cur rl => cur ++ [evalRule n r m [] cur rl]) c

lemma round_append (n r m : ℕ) (A B : List Rule) (hB : ∀ i, Rule.prev i ∉ B) (prv : List ℕ) :
    round n r m (A ++ B) prv = tailRun n r m B (PEqualNP.UniformTemplate.round n r m A prv) := by
  unfold PEqualNP.UniformTemplate.round tailRun
  rw [List.foldl_append]
  generalize A.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) [] = c
  induction B generalizing c with
  | nil => rfl
  | cons rl B ih =>
    simp only [List.foldl_cons]
    have hB' : ∀ i, Rule.prev i ∉ B := fun i h => hB i (List.mem_cons_of_mem _ h)
    have e : evalRule n r m prv c rl = evalRule n r m [] c rl := by
      cases rl with
      | prev i => exact absurd (List.mem_cons_self ..) (hB i)
      | _ => rfl
    rw [e]; exact ih hB' _

lemma tailRun_prefix (n r m : ℕ) (B : List Rule) : ∀ c : List ℕ, ∃ d, tailRun n r m B c = c ++ d := by
  induction B with
  | nil => intro c; exact ⟨[], by simp [tailRun]⟩
  | cons rl B ih =>
    intro c
    obtain ⟨d, hd⟩ := ih (c ++ [evalRule n r m [] c rl])
    refine ⟨[evalRule n r m [] c rl] ++ d, ?_⟩
    simp only [tailRun, List.foldl_cons] at hd ⊢
    rw [hd, List.append_assoc]

lemma getRel_append_of_lt (c d : List ℕ) (i : ℕ) (h : i - 1 < c.length) : getRel (c ++ d) i = getRel c i := by
  unfold getRel; exact List.getD_append _ _ _ _ h

lemma iter_eq (n r m : ℕ) (T : List Rule) : ∀ (k : ℕ) (s : List ℕ), iter n r m T k s = (PEqualNP.UniformTemplate.round n r m T)^[k] s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih, Function.iterate_succ_apply]

def bits (a N : ℕ) (x : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range a ×ˢ Finset.range N).filter fun p => Nat.testBit (getRel x (p.1 + 1)) p.2 = true

lemma bits_card (a N : ℕ) (x : List ℕ) : (bits a N x).card ≤ a * N := by
  unfold bits
  calc _ ≤ (Finset.range a ×ˢ Finset.range N).card := Finset.card_filter_le _ _
    _ = a * N := by simp

lemma bits_mono {a N : ℕ} {x y : List ℕ} (h : Ble x y) : bits a N x ⊆ bits a N y := by
  intro p hp
  simp only [bits, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h _ _ hp.2⟩

lemma eq_of_bits {N : ℕ} {x y : List ℕ} (hl : x.length = y.length) (hx : Bnd N x) (hy : Bnd N y)
    (hb : bits x.length N x = bits x.length N y) : x = y := by
  apply List.ext_getElem hl
  intro j hj hj'
  apply Nat.eq_of_testBit_eq
  intro t
  have gx : getRel x (j + 1) = x[j] := by
    unfold getRel; simp [List.getD_eq_getElem?_getD, hj]
  have gy : getRel y (j + 1) = y[j] := by
    unfold getRel; simp [List.getD_eq_getElem?_getD, hj']
  by_cases ht : t < N
  · have hm := congrArg (fun s => (j, t) ∈ s) hb
    simp only [bits, Finset.mem_filter, Finset.mem_product, Finset.mem_range, eq_iff_iff] at hm
    rw [gx, gy] at hm
    have := hm.1; have := hm.2
    cases hxt : Nat.testBit x[j] t <;> cases hyt : Nat.testBit y[j] t <;> simp_all
  · have h1 : Nat.testBit x[j] t = false := by
      cases e : Nat.testBit x[j] t
      · rfl
      · exact absurd (hx (j + 1) t (by rw [gx]; exact e)) ht
    have h2 : Nat.testBit y[j] t = false := by
      cases e : Nat.testBit y[j] t
      · rfl
      · exact absurd (hy (j + 1) t (by rw [gy]; exact e)) ht
    rw [h1, h2]

def xs (n r m : ℕ) (A : List Rule) (j : ℕ) : List ℕ :=
  (PEqualNP.UniformTemplate.round n r m A)^[j] (A.map fun _ => 0)

lemma xs_succ (n r m : ℕ) (A : List Rule) (j : ℕ) :
    xs n r m A (j + 1) = PEqualNP.UniformTemplate.round n r m A (xs n r m A j) :=
  Function.iterate_succ_apply' _ _ _

lemma xs_len (n r m : ℕ) (A : List Rule) (j : ℕ) : (xs n r m A j).length = A.length := by
  cases j with
  | zero => simp [xs]
  | succ j => rw [xs_succ]; exact round_len n r m A _

lemma ble_nil : Ble [] [] := fun _ _ h => h

lemma bnd_nil (N : ℕ) : Bnd N [] := by
  intro i t h; simp [getRel] at h

lemma xs_bnd (n r m : ℕ) (A : List Rule) (hA : ∀ i, Rule.not i ∉ A) (j : ℕ) : Bnd (n ^ r) (xs n r m A j) := by
  induction j with
  | zero =>
    intro i t h
    simp only [xs, Function.iterate_zero, id] at h
    rw [getRel_zeros] at h; simp at h
  | succ j ih =>
    rw [xs_succ]; unfold PEqualNP.UniformTemplate.round
    exact fold_bnd n r m A hA ih [] (bnd_nil _)

lemma xs_ble (n r m : ℕ) (A : List Rule) (hA : ∀ i, Rule.not i ∉ A) (j : ℕ) :
    Ble (xs n r m A j) (xs n r m A (j + 1)) := by
  induction j with
  | zero =>
    intro i t h
    simp only [xs, Function.iterate_zero, id] at h
    rw [getRel_zeros] at h; simp at h
  | succ j ih =>
    rw [xs_succ, xs_succ n r m A (j + 1)]; unfold PEqualNP.UniformTemplate.round
    exact (fold_mono n r m A hA ih [] [] ble_nil rfl).1

lemma xs_fix (n r m : ℕ) (A : List Rule) {j : ℕ} (h : xs n r m A j = xs n r m A (j + 1)) :
    ∀ k, j ≤ k → xs n r m A k = xs n r m A j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [xs_succ, ih, ← xs_succ]; exact h.symm

lemma xs_chain (n r m : ℕ) (A : List Rule) (hA : ∀ i, Rule.not i ∉ A) : ∀ k,
    (∃ j < k, xs n r m A j = xs n r m A (j + 1)) ∨ k ≤ (bits A.length (n ^ r) (xs n r m A k)).card := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, e⟩ | hc
    · left; exact ⟨j, by omega, e⟩
    · by_cases e : xs n r m A k = xs n r m A (k + 1)
      · left; exact ⟨k, by omega, e⟩
      · right
        have hs := bits_mono (a := A.length) (N := n ^ r) (xs_ble n r m A hA k)
        have hlt : (bits A.length (n ^ r) (xs n r m A k)).card < (bits A.length (n ^ r) (xs n r m A (k + 1))).card := by
          apply Finset.card_lt_card
          refine ⟨hs, fun hsup => e ?_⟩
          have hb := Finset.Subset.antisymm hs hsup
          have hl := xs_len n r m A k
          apply eq_of_bits (N := n ^ r) (by rw [hl, xs_len]) (xs_bnd n r m A hA k) (xs_bnd n r m A hA (k + 1))
          rw [hl]; exact hb
        omega

lemma xs_stable (n r m : ℕ) (A : List Rule) (hA : ∀ i, Rule.not i ∉ A) :
    ∀ k, A.length * n ^ r ≤ k → xs n r m A k = xs n r m A (A.length * n ^ r) := by
  rcases xs_chain n r m A hA (A.length * n ^ r + 1) with ⟨j, hj, e⟩ | hc
  · intro k hk
    rw [xs_fix n r m A e k (by omega), xs_fix n r m A e (A.length * n ^ r) (by omega)]
  · exact absurd (le_trans hc (bits_card _ _ _)) (by omega)

lemma run_rel (n r m : ℕ) (A B : List Rule) (hpA : ∀ i, Rule.prev i ∈ A → i ≤ A.length)
    (hpB : ∀ i, Rule.prev i ∉ B) : ∀ k,
    (PEqualNP.UniformTemplate.round n r m (A ++ B))^[k + 1] ((A ++ B).map fun _ => 0) =
      tailRun n r m B (xs n r m A (k + 1)) ∧
    ∀ i, Rule.prev i ∈ A →
      getRel ((PEqualNP.UniformTemplate.round n r m (A ++ B))^[k + 1] ((A ++ B).map fun _ => 0)) i =
        getRel (xs n r m A (k + 1)) i := by
  have step : ∀ s : List ℕ, (∀ i, Rule.prev i ∈ A → getRel s i = getRel (xs n r m A 0) i) ∨ True →
      True := fun _ _ => trivial
  clear step
  have key : ∀ (k : ℕ) (s : List ℕ), (∀ i, Rule.prev i ∈ A → getRel s i = getRel (xs n r m A k) i) →
      PEqualNP.UniformTemplate.round n r m (A ++ B) s = tailRun n r m B (xs n r m A (k + 1)) ∧
      ∀ i, Rule.prev i ∈ A →
        getRel (PEqualNP.UniformTemplate.round n r m (A ++ B) s) i = getRel (xs n r m A (k + 1)) i := by
    intro k s hs
    have e1 : PEqualNP.UniformTemplate.round n r m (A ++ B) s = tailRun n r m B (xs n r m A (k + 1)) := by
      rw [round_append n r m A B hpB, xs_succ]
      congr 1
      unfold PEqualNP.UniformTemplate.round
      exact fold_congr n r m A hs []
    refine ⟨e1, fun i hi => ?_⟩
    rw [e1]
    obtain ⟨d, hd⟩ := tailRun_prefix n r m B (xs n r m A (k + 1))
    rw [hd]
    apply getRel_append_of_lt
    have h1 := hpA i hi
    have h2 : 0 < A.length := List.length_pos_of_mem hi
    rw [xs_len]; omega
  intro k
  induction k with
  | zero =>
    rw [Function.iterate_one]
    apply key 0
    intro i _
    simp only [xs, Function.iterate_zero, id, getRel_zeros]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact key (k + 1) _ ih.2

end PEqualNP.Outside.L_lib_24612_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24612_aux in
theorem PEqualNP.Outside.L_lib_24612 : (∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule), 1 ≤ n →
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ A) →
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∈ A → i ≤ A.length) →
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∉ B) →
  let T : List PEqualNP.UniformTemplate.Rule := A ++ B;
  ∀ k : ℕ, T.length * n ^ r ≤ k →
    PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0) = PEqualNP.UniformTemplate.iter n r m T (T.length * n ^ r) (T.map fun _ => 0)) := by
  intro n r m A B hn hA hpA hpB
  dsimp only
  intro k hk
  rw [iter_eq, iter_eq]
  by_cases hT : A ++ B = []
  · rw [hT]
    have hfix : PEqualNP.UniformTemplate.round n r m [] [] = [] := rfl
    simp only [List.map_nil]
    rw [Function.iterate_fixed hfix, Function.iterate_fixed hfix]
  · have hTl : 0 < (A ++ B).length := List.length_pos_iff.mpr hT
    have hN : 0 < n ^ r := Nat.pow_pos (by omega)
    have hK : 1 ≤ (A ++ B).length * n ^ r := Nat.mul_pos hTl hN
    have hAT : A.length * n ^ r ≤ (A ++ B).length * n ^ r :=
      Nat.mul_le_mul_right _ (by simp)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨K', hK'⟩ : ∃ K', (A ++ B).length * n ^ r = K' + 1 := ⟨(A ++ B).length * n ^ r - 1, by omega⟩
    rw [hK', (run_rel n r m A B hpA hpB k').1, (run_rel n r m A B hpA hpB K').1]
    congr 1
    rw [xs_stable n r m A hA (k' + 1) (by omega), xs_stable n r m A hA (K' + 1) (by omega)]
