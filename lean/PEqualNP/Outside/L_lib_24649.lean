import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24649

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem round_concat (n r m : ℕ) (prv : List ℕ) (xs : List Rule) (x : Rule) :
    UniformTemplate.round n r m (xs ++ [x]) prv =
      UniformTemplate.round n r m xs prv ++ [evalRule n r m prv (UniformTemplate.round n r m xs prv) x] := by
  unfold UniformTemplate.round
  rw [List.foldl_append]
  rfl

theorem foldl_prefix (n r m : ℕ) (prv : List ℕ) (ys : List Rule) :
    ∀ acc : List ℕ, ∃ zs,
      ys.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc = acc ++ zs := by
  induction ys with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons y ys ih =>
    intro acc
    obtain ⟨zs, hz⟩ := ih (acc ++ [evalRule n r m prv acc y])
    exact ⟨evalRule n r m prv acc y :: zs, by simp [List.foldl_cons, hz]⟩

theorem foldl_length (n r m : ℕ) (prv : List ℕ) (ys : List Rule) :
    ∀ acc : List ℕ,
      (ys.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).length
        = acc.length + ys.length := by
  induction ys with
  | nil => intro acc; simp
  | cons y ys ih => intro acc; simp only [List.foldl_cons, ih]; simp; omega

theorem round_length (n r m : ℕ) (prv : List ℕ) (xs : List Rule) :
    (UniformTemplate.round n r m xs prv).length = xs.length := by
  unfold UniformTemplate.round; rw [foldl_length]; simp

theorem round_prefix (n r m : ℕ) (prv : List ℕ) (xs ys : List Rule) :
    ∃ zs, UniformTemplate.round n r m (xs ++ ys) prv = UniformTemplate.round n r m xs prv ++ zs := by
  unfold UniformTemplate.round; rw [List.foldl_append]; exact foldl_prefix n r m prv ys _

theorem getRel_append_of_le (l zs : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    getRel (l ++ zs) i = getRel l i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getRel_round_take (n r m : ℕ) (prv : List ℕ) (T : List Rule) (i j : ℕ)
    (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ T.length) :
    getRel (UniformTemplate.round n r m (T.take j) prv) i = getRel (UniformTemplate.round n r m T prv) i := by
  obtain ⟨zs, hz⟩ := round_prefix n r m prv (T.take j) (T.drop j)
  rw [List.take_append_drop] at hz
  rw [hz, getRel_append_of_le _ _ _ h1 (by rw [round_length]; simp; omega)]

theorem getRel_round (n r m : ℕ) (prv : List ℕ) (T : List Rule) (j : ℕ) (hj : j < T.length) :
    getRel (UniformTemplate.round n r m T prv) (j + 1)
      = evalRule n r m prv (UniformTemplate.round n r m (T.take j) prv) T[j] := by
  rw [← getRel_round_take n r m prv T (j + 1) (j + 1) (by omega) le_rfl (by omega)]
  rw [List.take_succ_eq_append_getElem hj, round_concat]
  unfold getRel
  have hl : (UniformTemplate.round n r m (T.take j) prv).length = j := by
    rw [round_length]; simp; omega
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

theorem wf_or {r d : ℕ} {o : Bool} : ∀ (rs : List Rule) (j0 : ℕ), wfAux r d o j0 rs = true →
    ∀ idx (h : idx < rs.length) a b, rs[idx] = .or a b →
      1 ≤ a ∧ a ≤ j0 + idx ∧ 1 ≤ b ∧ b ≤ j0 + idx
  | [], _, _, idx, h, _, _, _ => by simp at h
  | rl :: rest, j0, hw, idx, h, a, b, he => by
    simp only [wfAux, Bool.and_eq_true] at hw
    cases idx with
    | zero =>
      simp at he; subst he; simp at hw; omega
    | succ idx =>
      have := wf_or rest (j0 + 1) hw.2 idx (by simpa using h) a b (by simpa using he)
      omega

theorem wf_prev {r d : ℕ} {o : Bool} : ∀ (rs : List Rule) (j0 : ℕ), wfAux r d o j0 rs = true →
    ∀ idx (h : idx < rs.length) t, rs[idx] = .prev t → 1 ≤ t ∧ t ≤ d
  | [], _, _, idx, h, _, _ => by simp at h
  | rl :: rest, j0, hw, idx, h, t, he => by
    simp only [wfAux, Bool.and_eq_true] at hw
    cases idx with
    | zero =>
      simp at he; subst he; simp at hw; omega
    | succ idx =>
      exact wf_prev rest (j0 + 1) hw.2 idx (by simpa using h) t (by simpa using he)

theorem target_mono (n r m : ℕ) (o : Bool) (T : List Rule) (hw : WellFormed r o T = true)
    (t a b : ℕ) (ht : T[t-1]? = some (.or a b))
    (hab : T[a-1]? = some (.prev t) ∨ T[b-1]? = some (.prev t)) (prv : List ℕ) (i : ℕ)
    (hi : (getRel prv t).testBit i = true) :
    (getRel (UniformTemplate.round n r m T prv) t).testBit i = true := by
  have hw' : wfAux r T.length o 0 T = true := by
    simp only [WellFormed, Bool.and_eq_true] at hw; exact hw.2
  have ht1 : 1 ≤ t := by
    rcases hab with h | h
    · obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
      exact (wf_prev T 0 hw' _ hl t he).1
    · obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
      exact (wf_prev T 0 hw' _ hl t he).1
  obtain ⟨htl, hte⟩ := List.getElem?_eq_some_iff.mp ht
  have hab' := wf_or T 0 hw' _ htl a b hte
  have key : ∀ c, 1 ≤ c → c ≤ t - 1 → T[c-1]? = some (.prev t) →
      getRel (UniformTemplate.round n r m (T.take (t - 1)) prv) c = getRel prv t := by
    intro c hc1 hc2 hc
    obtain ⟨hcl, hce⟩ := List.getElem?_eq_some_iff.mp hc
    rw [getRel_round_take n r m prv T c (t - 1) hc1 hc2 (by omega)]
    have := getRel_round n r m prv T (c - 1) hcl
    rw [show c - 1 + 1 = c by omega] at this
    rw [this, hce]
    rfl
  have e := getRel_round n r m prv T (t - 1) htl
  rw [show t - 1 + 1 = t by omega] at e
  rw [e, hte]
  show (getRel _ a ||| getRel _ b).testBit i = true
  rw [Nat.testBit_or]
  rcases hab with h | h
  · rw [key a hab'.1 (by omega) h, hi]; simp
  · rw [key b hab'.2.2.1 (by omega) h, hi]; simp

theorem foldl_congr_prv (n r m : ℕ) (prv prv' : List ℕ) (ys : List Rule)
    (h : ∀ t, Rule.prev t ∈ ys → getRel prv t = getRel prv' t) :
    ∀ acc, ys.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc
      = ys.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) acc := by
  induction ys with
  | nil => intro acc; rfl
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons]
    have hy : evalRule n r m prv acc y = evalRule n r m prv' acc y := by
      cases y with
      | prev i => exact h i (by simp)
      | _ => rfl
    rw [hy]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) _

theorem round_congr (n r m : ℕ) (T : List Rule) (prv prv' : List ℕ)
    (h : ∀ t, Rule.prev t ∈ T → getRel prv t = getRel prv' t) :
    UniformTemplate.round n r m T prv = UniformTemplate.round n r m T prv' := by
  unfold UniformTemplate.round; exact foldl_congr_prv n r m prv prv' T h []

def Bnd (N x : ℕ) : Prop := ∀ i, N ≤ i → x.testBit i = false

def AllB (N : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, Bnd N x

theorem getRel_bnd (N : ℕ) (l : List ℕ) (hl : AllB N l) (i : ℕ) : Bnd N (getRel l i) := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => intro j _; simp
  | some x => exact hl x (List.mem_of_getElem? h)

theorem evalRule_bnd (n r m : ℕ) (prv cur : List ℕ) (hc : AllB (n ^ r) cur)
    (hp : ∀ t, Bnd (n ^ r) (getRel prv t)) (rl : Rule) :
    Bnd (n ^ r) (evalRule n r m prv cur rl) := by
  intro i hi
  have hn : ¬ i < n ^ r := by omega
  cases rl with
  | E a b => simp only [evalRule]; rw [testBit_maskOf]; simp [hn]
  | eq a b => simp only [evalRule]; rw [testBit_maskOf]; simp [hn]
  | lt a b => simp only [evalRule]; rw [testBit_maskOf]; simp [hn]
  | ex a k => simp only [evalRule]; rw [testBit_maskOf]; simp [hn]
  | and j k =>
    simp only [evalRule]; rw [Nat.testBit_and, getRel_bnd _ _ hc j i hi]; simp
  | or j k =>
    simp only [evalRule]
    rw [Nat.testBit_or, getRel_bnd _ _ hc j i hi, getRel_bnd _ _ hc k i hi]; simp
  | not j =>
    simp only [evalRule]
    rw [Nat.testBit_xor, getRel_bnd _ _ hc j i hi, Nat.testBit_two_pow_sub_one]; simp [hn]
  | prev j => exact hp j i hi

theorem round_bnd (n r m : ℕ) (T : List Rule) (prv : List ℕ)
    (hp : ∀ t, Bnd (n ^ r) (getRel prv t)) : AllB (n ^ r) (UniformTemplate.round n r m T prv) := by
  unfold UniformTemplate.round
  have : ∀ (ys : List Rule) (acc : List ℕ), AllB (n ^ r) acc →
      AllB (n ^ r) (ys.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc) := by
    intro ys
    induction ys with
    | nil => intro acc h; exact h
    | cons y ys ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · simp at hx; subst hx; exact evalRule_bnd n r m prv acc h hp y
  exact this T [] (by intro x hx; simp at hx)

theorem iter_succ' (n r m : ℕ) (T : List Rule) :
    ∀ k s, iter n r m T (k + 1) s = UniformTemplate.round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    show iter n r m T (k + 1) (UniformTemplate.round n r m T s) = UniformTemplate.round n r m T (iter n r m T (k + 1) s)
    rw [iter_succ' n r m T k (UniformTemplate.round n r m T s)]
    rfl

def bits (N x : ℕ) : Finset ℕ := (Finset.range N).filter (fun i => x.testBit i = true)

theorem bits_eq (N x y : ℕ) (hx : Bnd N x) (hy : Bnd N y) (h : bits N x = bits N y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · have := congrArg (fun s => i ∈ s) h
    simp only [bits, Finset.mem_filter, Finset.mem_range, hi, true_and, eq_iff_iff] at this
    cases hx' : x.testBit i <;> cases hy' : y.testBit i <;> simp_all
  · rw [hx i (by omega), hy i (by omega)]

def ptgt : Rule → Option ℕ
  | .prev t => some t
  | _ => none

def P (T : List Rule) : Finset ℕ := (T.filterMap ptgt).toFinset

theorem mem_P (T : List Rule) (t : ℕ) : t ∈ P T ↔ Rule.prev t ∈ T := by
  simp only [P, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp [ptgt] at h
    subst h; exact hx
  · intro h; exact ⟨_, h, rfl⟩

theorem filterMap_lt : ∀ (l : List Rule), (∃ x ∈ l, ptgt x = none) →
    (l.filterMap ptgt).length < l.length
  | [], ⟨x, hx, _⟩ => by simp at hx
  | y :: ys, ⟨x, hx, hxn⟩ => by
    cases hy : ptgt y with
    | none =>
      simp only [List.filterMap_cons, hy, List.length_cons]
      have := List.length_filterMap_le ptgt ys
      omega
    | some v =>
      simp only [List.filterMap_cons, hy, List.length_cons]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with h | h
        · subst h; rw [hy] at hxn; simp at hxn
        · exact h
      have := filterMap_lt ys ⟨x, hx', hxn⟩
      omega

def pot (N : ℕ) (T : List Rule) (s : List ℕ) : ℕ := ∑ t ∈ P T, (bits N (getRel s t)).card

theorem exists_flat (f : ℕ → ℕ) (B : ℕ) (hm : ∀ k, f k ≤ f (k + 1)) (hb : ∀ k, f k ≤ B) :
    ∃ j ≤ B, f j = f (j + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ k, k ≤ B + 1 → k ≤ f k := by
    intro k
    induction k with
    | zero => intro; omega
    | succ k ih =>
      intro hk
      have h1 := hc k (by omega)
      have h2 := hm k
      have h3 := ih (by omega)
      omega
  have h1 := this (B + 1) le_rfl
  have h2 := hb (B + 1)
  omega

theorem main (n r m : ℕ) (o : Bool) (T : List Rule) (hn : 1 ≤ n)
    (hw : WellFormed r o T = true)
    (hT : ∀ t : ℕ, Rule.prev t ∈ T →
      ∃ a b : ℕ, T[t - 1]? = some (Rule.or a b) ∧
        (T[a - 1]? = some (Rule.prev t) ∨ T[b - 1]? = some (Rule.prev t)))
    (k : ℕ) (hk : T.length * n ^ r ≤ k) :
    iter n r m T k (T.map fun _ => 0) = iter n r m T (T.length * n ^ r) (T.map fun _ => 0) := by
  set N := n ^ r with hNdef
  set S : ℕ → List ℕ := fun k => iter n r m T k (T.map fun _ => 0) with hSdef
  have hS : ∀ k, S (k + 1) = UniformTemplate.round n r m T (S k) := fun k => iter_succ' n r m T k _
  have hB : ∀ k, AllB N (S k) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [S, iter, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      intro i _; simp
    | succ k ih => rw [hS]; exact round_bnd n r m T _ (getRel_bnd _ _ ih)
  have hsub : ∀ k, ∀ t ∈ P T, bits N (getRel (S k) t) ⊆ bits N (getRel (S (k + 1)) t) := by
    intro k t ht i hi
    obtain ⟨a, b, h1, h2⟩ := hT t ((mem_P T t).mp ht)
    simp only [bits, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rw [hS]
    exact target_mono n r m o T hw t a b h1 h2 (S k) i hi.2
  have hmono : ∀ k, pot N T (S k) ≤ pot N T (S (k + 1)) := by
    intro k
    apply Finset.sum_le_sum
    intro t ht
    exact Finset.card_le_card (hsub k t ht)
  have hbound : ∀ k, pot N T (S k) ≤ (P T).card * N := by
    intro k
    have := Finset.sum_le_card_nsmul (P T) (fun t => (bits N (getRel (S k) t)).card) N
      (by
        intro t _
        calc (bits N (getRel (S k) t)).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
          _ = N := Finset.card_range N)
    simpa [pot, smul_eq_mul] using this
  obtain ⟨j, hjB, hj⟩ := exists_flat (fun k => pot N T (S k)) _ hmono hbound
  have heq : ∀ t ∈ P T, getRel (S j) t = getRel (S (j + 1)) t := by
    have hall := (Finset.sum_eq_sum_iff_of_le (fun t ht => Finset.card_le_card (hsub j t ht))).mp hj
    intro t ht
    apply bits_eq N _ _ (getRel_bnd _ _ (hB j) t) (getRel_bnd _ _ (hB (j + 1)) t)
    exact Finset.eq_of_subset_of_card_le (hsub j t ht) (le_of_eq (hall t ht).symm)
  have hfix : S (j + 2) = S (j + 1) := by
    have hc := round_congr n r m T _ _ (fun t ht => heq t ((mem_P T t).mpr ht))
    rw [hS (j + 1), ← hc]
    exact (hS j).symm
  have hstab : ∀ d, S (j + 1 + d) = S (j + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, hS, ih, ← hS]
      exact hfix
  have hL : 1 ≤ T.length := by
    simp only [WellFormed, Bool.and_eq_true] at hw
    rcases T with _ | ⟨x, xs⟩
    · simp at hw
    · simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hj1 : j + 1 ≤ T.length * N := by
    by_cases hP : (P T).card = 0
    · rw [hP] at hjB
      have : 1 * 1 ≤ T.length * N := Nat.mul_le_mul hL hN
      omega
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hP)
      obtain ⟨a, b, h1, _⟩ := hT t ((mem_P T t).mp ht)
      have hlt := filterMap_lt T ⟨_, List.mem_of_getElem? h1, rfl⟩
      have hc : (P T).card ≤ T.length - 1 := by
        have := List.toFinset_card_le (T.filterMap ptgt)
        simp only [P]; omega
      obtain ⟨L', hL'⟩ : ∃ L', T.length = L' + 1 := ⟨T.length - 1, by omega⟩
      rw [hL'] at hc ⊢
      have h3 : (P T).card * N ≤ L' * N := Nat.mul_le_mul_right N (by omega)
      have h4 : (L' + 1) * N = L' * N + N := by ring
      omega
  show S k = S (T.length * N)
  have e1 := hstab (k - (j + 1))
  have e2 := hstab (T.length * N - (j + 1))
  rw [show j + 1 + (k - (j + 1)) = k by omega] at e1
  rw [show j + 1 + (T.length * N - (j + 1)) = T.length * N by omega] at e2
  rw [e1, e2]

end PEqualNP.Outside.L_lib_24649

theorem PEqualNP.Outside.L_lib_24649 :
  ∀ (n r m : ℕ) (o : Bool) (T : List PEqualNP.UniformTemplate.Rule), 1 ≤ n →
  PEqualNP.UniformTemplate.WellFormed r o T = true →
  (∀ t : ℕ, PEqualNP.UniformTemplate.Rule.prev t ∈ T →
    ∃ a b : ℕ, T[t - 1]? = some (PEqualNP.UniformTemplate.Rule.or a b) ∧
      (T[a - 1]? = some (PEqualNP.UniformTemplate.Rule.prev t) ∨ T[b - 1]? = some (PEqualNP.UniformTemplate.Rule.prev t))) →
  ∀ k : ℕ, T.length * n ^ r ≤ k →
    PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0) = PEqualNP.UniformTemplate.iter n r m T (T.length * n ^ r) (T.map fun _ => 0) := by
  intro n r m o T hn hw hT k hk
  exact PEqualNP.Outside.L_lib_24649.main n r m o T hn hw hT k hk
