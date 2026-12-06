import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3117

open PEqualNP.CircuitLowerBounds

def dg : Gate := ⟨GateOp.or, []⟩

def W (gs : List Gate) (inp : List Bool) : ℕ → List Bool
  | 0 => inp
  | k + 1 => W gs inp k ++
      [(gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false)]

theorem W_length (gs : List Gate) (inp : List Bool) : ∀ k, (W gs inp k).length = inp.length + k
  | 0 => rfl
  | k + 1 => by
    show (W gs inp k ++ [_]).length = _
    rw [List.length_append, W_length gs inp k]
    rfl

theorem take_succ' (gs : List Gate) :
    ∀ k, k < gs.length → gs.take (k + 1) = gs.take k ++ [gs.getD k dg] := by
  induction gs with
  | nil =>
    intro k hk
    simp at hk
  | cons g gs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k (by simpa using hk)
      simp [h]

theorem W_eq (gs : List Gate) (inp : List Bool) : ∀ k, k ≤ gs.length →
    W gs inp k = (gs.take k).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp
  | 0, _ => by simp [W]
  | k + 1, hk => by
    rw [take_succ' gs k hk, List.foldl_append, ← W_eq gs inp k (Nat.le_of_succ_le hk)]
    rfl

theorem eval_eq (C : Circuit) (inp : List Bool) :
    C.eval inp = (W C.gates inp C.gates.length).getD C.output false := by
  rw [W_eq C.gates inp _ le_rfl, List.take_length]
  rfl

theorem W_get_lt (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : w < inp.length + k) :
    (W gs inp (k + 1)).getD w false = (W gs inp k).getD w false := by
  show (W gs inp k ++ [_]).getD w false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [W_length]; exact hw),
    ← List.getD_eq_getElem?_getD]

theorem W_get_eq (gs : List Gate) (inp : List Bool) (k : ℕ) :
    (W gs inp (k + 1)).getD (inp.length + k) false =
      (gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false) := by
  show (W gs inp k ++ [_]).getD (inp.length + k) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_get_ge (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : inp.length + k ≤ w) :
    (W gs inp k).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hw)]
  rfl

def cb (gs : List Gate) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cb gs w k + ((gs.getD k dg).inputs).count w

theorem cb_mono (gs : List Gate) (w k : ℕ) : ∀ k', k ≤ k' → cb gs w k ≤ cb gs w k' := by
  intro k' h
  induction k' with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0
    exact le_rfl
  | succ m ih =>
    by_cases hk : k = m + 1
    · subst hk
      exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem cb_eq (gs : List Gate) (w : ℕ) : ∀ k, k ≤ gs.length →
    cb gs w k = ((gs.take k).flatMap fun g => g.inputs).count w
  | 0, _ => by simp [cb]
  | k + 1, hk => by
    rw [take_succ' gs k hk, List.flatMap_append, List.count_append,
      ← cb_eq gs w k (Nat.le_of_succ_le hk)]
    simp [cb]

abbrev cn (gs : List Gate) (o : ℕ) (w : ℕ) : ℕ := (gs.flatMap (fun g => g.inputs) ++ [o]).count w

theorem cn_eq (gs : List Gate) (o w : ℕ) :
    cn gs o w = cb gs w gs.length + (if o = w then 1 else 0) := by
  unfold cn
  rw [List.count_append, cb_eq gs w _ le_rfl, List.take_length]
  by_cases h : o = w
  · subst h
    simp
  · simp [h]

theorem cb_le_cn (gs : List Gate) (o w k : ℕ) (hk : k ≤ gs.length) : cb gs w k ≤ cn gs o w := by
  rw [cn_eq]
  exact (cb_mono gs w k _ hk).trans (Nat.le_add_right _ _)

theorem cn_out (gs : List Gate) (o k : ℕ) (hk : k ≤ gs.length) : cb gs o k + 1 ≤ cn gs o o := by
  rw [cn_eq, if_pos rfl]
  exact Nat.add_le_add_right (cb_mono gs o k _ hk) 1

theorem cb_step (gs : List Gate) (w k : ℕ) (hw : w ∈ (gs.getD k dg).inputs) :
    cb gs w k + 1 ≤ cb gs w (k + 1) := by
  show cb gs w k + 1 ≤ cb gs w k + _
  exact Nat.add_le_add_left (List.count_pos_iff.mpr hw) _

theorem two_of_consumed (gs : List Gate) (o w k : ℕ) (hk : k < gs.length) (h1 : 1 ≤ cb gs w k)
    (hw : w ∈ (gs.getD k dg).inputs) : 2 ≤ cn gs o w := by
  have h2 := cb_step gs w k hw
  have h3 := cb_le_cn gs o w (k + 1) hk
  omega

def top (N : ℕ) (gs : List Gate) (o : ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 =>
    if top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1 then N + k
    else top N gs o s k

theorem top_pos (N : ℕ) (gs : List Gate) (o s k : ℕ)
    (h : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1) :
    top N gs o s (k + 1) = N + k := by
  simp only [top]
  exact if_pos h

theorem top_neg (N : ℕ) (gs : List Gate) (o s k : ℕ)
    (h : ¬ (top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1)) :
    top N gs o s (k + 1) = top N gs o s k := by
  simp only [top]
  exact if_neg h

theorem top_lt (N : ℕ) (gs : List Gate) (o s : ℕ) (hs : s < N) : ∀ k, top N gs o s k < N + k
  | 0 => hs
  | k + 1 => by
    have ih := top_lt N gs o s hs k
    by_cases h : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1
    · rw [top_pos N gs o s k h]
      omega
    · rw [top_neg N gs o s k h]
      omega

theorem top_cases (N : ℕ) (gs : List Gate) (o s : ℕ) :
    ∀ k, top N gs o s k = s ∨ ∃ j, j < k ∧ top N gs o s k = N + j
  | 0 => Or.inl rfl
  | k + 1 => by
    by_cases h : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1
    · rw [top_pos N gs o s k h]
      exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
    · rw [top_neg N gs o s k h]
      rcases top_cases N gs o s k with h1 | ⟨j, hj, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h1⟩

theorem inv (N : ℕ) (gs : List Gate) (o : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (s : ℕ) (hs : ∀ w, w ≠ s → inp.getD w false = inp'.getD w false) :
    ∀ k, k ≤ gs.length → cn gs o (top N gs o s k) ≤ 1 →
      ∀ w, (W gs inp k).getD w false ≠ (W gs inp' k).getD w false →
        w = top N gs o s k ∨ (cn gs o w ≤ 1 ∧ 1 ≤ cb gs w k) := by
  intro k
  induction k with
  | zero =>
    intro _ _ w hw
    left
    by_contra hne
    exact hw (hs w hne)
  | succ k ih =>
    intro hk hc w hw
    have hk' : k ≤ gs.length := Nat.le_of_succ_le hk
    have hck : cn gs o (top N gs o s k) ≤ 1 := by
      by_cases hcond : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1
      · exact hcond.2
      · rw [top_neg N gs o s k hcond] at hc
        exact hc
    have ihk := ih hk' hck
    rcases Nat.lt_trichotomy w (N + k) with hlt | heq | hgt
    · rw [W_get_lt gs inp k w (by omega), W_get_lt gs inp' k w (by omega)] at hw
      rcases ihk w hw with h | ⟨h1, h2⟩
      · by_cases hcond : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1
        · right
          rw [h]
          exact ⟨hcond.2, le_trans (Nat.le_add_left 1 _) (cb_step gs _ k hcond.1)⟩
        · left
          rw [top_neg N gs o s k hcond]
          exact h
      · exact Or.inr ⟨h1, h2.trans (cb_mono gs w k _ (Nat.le_succ k))⟩
    · subst heq
      have e1 := W_get_eq gs inp k
      have e2 := W_get_eq gs inp' k
      rw [hl] at e1
      rw [hl'] at e2
      rw [e1, e2] at hw
      have hex : ∃ c ∈ (gs.getD k dg).inputs,
          (W gs inp k).getD c false ≠ (W gs inp' k).getD c false := by
        by_contra hno
        apply hw
        congr 1
        apply List.map_congr_left
        intro c hc'
        by_contra hd
        exact hno ⟨c, hc', hd⟩
      obtain ⟨c, hcin, hcd⟩ := hex
      rcases ihk c hcd with h | ⟨h1, h2⟩
      · left
        have hcond : top N gs o s k ∈ (gs.getD k dg).inputs ∧ cn gs o (top N gs o s k) ≤ 1 :=
          ⟨by rw [← h]; exact hcin, hck⟩
        exact (top_pos N gs o s k hcond).symm
      · exfalso
        have h3 := two_of_consumed gs o c k (by omega) h2 hcin
        omega
    · exfalso
      apply hw
      rw [W_get_ge gs inp (k + 1) w (by omega), W_get_ge gs inp' (k + 1) w (by omega)]

theorem clean (N : ℕ) (gs : List Gate) (o : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (k0 : ℕ)
    (h0 : ∀ w, (W gs inp k0).getD w false ≠ (W gs inp' k0).getD w false →
      cn gs o w ≤ 1 ∧ 1 ≤ cb gs w k0) :
    ∀ k, k0 ≤ k → k ≤ gs.length →
      ∀ w, (W gs inp k).getD w false ≠ (W gs inp' k).getD w false →
        cn gs o w ≤ 1 ∧ 1 ≤ cb gs w k0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact h0
  | succ k hk0 ih =>
    intro hk w hw
    have ihk := ih (Nat.le_of_succ_le hk)
    rcases Nat.lt_trichotomy w (N + k) with hlt | heq | hgt
    · rw [W_get_lt gs inp k w (by omega), W_get_lt gs inp' k w (by omega)] at hw
      exact ihk w hw
    · subst heq
      exfalso
      have e1 := W_get_eq gs inp k
      have e2 := W_get_eq gs inp' k
      rw [hl] at e1
      rw [hl'] at e2
      rw [e1, e2] at hw
      apply hw
      congr 1
      apply List.map_congr_left
      intro c hc
      by_contra hd
      obtain ⟨h1, h2⟩ := ihk c hd
      have h3 := two_of_consumed gs o c k (by omega) (h2.trans (cb_mono gs c k0 k hk0)) hc
      omega
    · exfalso
      apply hw
      rw [W_get_ge gs inp (k + 1) w (by omega), W_get_ge gs inp' (k + 1) w (by omega)]

theorem clean_out (C : Circuit) (N : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (k0 : ℕ) (hk0 : k0 ≤ C.gates.length)
    (h0 : ∀ w, (W C.gates inp k0).getD w false ≠ (W C.gates inp' k0).getD w false →
      cn C.gates C.output w ≤ 1 ∧ 1 ≤ cb C.gates w k0) :
    C.eval inp = C.eval inp' := by
  rw [eval_eq, eval_eq]
  by_contra hd
  obtain ⟨h1, h2⟩ := clean N C.gates C.output inp inp' hl hl' k0 h0 _ hk0 le_rfl _ hd
  have h3 := cn_out C.gates C.output k0 hk0
  omega

theorem bottle (C : Circuit) (N : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (s : ℕ) (hs : ∀ w, w ≠ s → inp.getD w false = inp'.getD w false)
    (k : ℕ) (hk : k < C.gates.length)
    (hin : top N C.gates C.output s k ∈ (C.gates.getD k dg).inputs)
    (hc : cn C.gates C.output (top N C.gates C.output s k) ≤ 1)
    (hg : (W C.gates inp (k + 1)).getD (N + k) false =
      (W C.gates inp' (k + 1)).getD (N + k) false) :
    C.eval inp = C.eval inp' := by
  apply clean_out C N inp inp' hl hl' (k + 1) hk
  intro w hw
  rcases Nat.lt_trichotomy w (N + k) with hlt | heq | hgt
  · rw [W_get_lt _ inp k w (by omega), W_get_lt _ inp' k w (by omega)] at hw
    rcases inv N C.gates C.output inp inp' hl hl' s hs k (Nat.le_of_lt hk) hc w hw with
      h | ⟨h1, h2⟩
    · rw [h]
      exact ⟨hc, le_trans (Nat.le_add_left 1 _) (cb_step _ _ k hin)⟩
    · exact ⟨h1, h2.trans (cb_mono _ w k _ (Nat.le_succ k))⟩
  · subst heq
    exact absurd hg hw
  · exfalso
    apply hw
    rw [W_get_ge _ inp (k + 1) w (by omega), W_get_ge _ inp' (k + 1) w (by omega)]

theorem dead (C : Circuit) (N : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (s : ℕ) (hs : ∀ w, w ≠ s → inp.getD w false = inp'.getD w false)
    (hc : cn C.gates C.output (top N C.gates C.output s C.gates.length) ≤ 1)
    (hne : top N C.gates C.output s C.gates.length ≠ C.output) :
    C.eval inp = C.eval inp' := by
  rw [eval_eq, eval_eq]
  by_contra hd
  rcases inv N C.gates C.output inp inp' hl hl' s hs _ le_rfl hc _ hd with h | ⟨h1, h2⟩
  · exact hne h.symm
  · have h3 := cn_out C.gates C.output _ (le_refl C.gates.length)
    omega

theorem indep (N : ℕ) (gs : List Gate) (o : ℕ) (inp inp' : List Bool) (hl : inp.length = N)
    (hl' : inp'.length = N) (s : ℕ) (hs : ∀ w, w ≠ s → inp.getD w false = inp'.getD w false)
    (k : ℕ) (hk : k < gs.length) (hc : cn gs o (top N gs o s k) ≤ 1) (w : ℕ)
    (hw : w ≠ top N gs o s k) (hin : w ∈ (gs.getD k dg).inputs) (hcw : cn gs o w ≤ 1) :
    (W gs inp k).getD w false = (W gs inp' k).getD w false := by
  by_contra hd
  rcases inv N gs o inp inp' hl hl' s hs k (Nat.le_of_lt hk) hc w hd with h | ⟨_, h2⟩
  · exact hw h
  · have h3 := two_of_consumed gs o w k hk h2 hin
    omega

theorem getD_mem (gs : List Gate) (k : ℕ) (hk : k < gs.length) : gs.getD k dg ∈ gs := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem W_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (inp inp' : List Bool) (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) :
    ∀ k, k ≤ gs.length →
      ∀ w, (W gs inp k).getD w false = true → (W gs inp' k).getD w false = true := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    exact hm w hw
  | succ k ih =>
    intro hk w hw
    have ihk := ih (Nat.le_of_succ_le hk)
    rcases Nat.lt_trichotomy w (inp.length + k) with hlt | heq | hgt
    · rw [W_get_lt gs inp k w hlt] at hw
      rw [W_get_lt gs inp' k w (by omega)]
      exact ihk w hw
    · subst heq
      rw [W_get_eq] at hw
      have e2 := W_get_eq gs inp' k
      rw [← hl] at e2
      rw [e2]
      rcases hAO _ (getD_mem gs k hk) with hop | hop
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at hw ⊢
        intro c hc
        exact ihk c (hw c hc)
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hw ⊢
        obtain ⟨c, hc, hv⟩ := hw
        exact ⟨c, hc, ihk c hv⟩
    · rw [W_get_ge gs inp (k + 1) w (by omega)] at hw
      exact absurd hw (by simp)

theorem ofFn_get_lt {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : w < n) :
    (List.ofFn a ++ Q).getD w false = a ⟨w, hw⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hw)]
  simp [hw]

theorem ofFn_get_ge {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : n ≤ w) :
    (List.ofFn a ++ Q).getD w false = Q.getD (w - n) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hw),
    List.getD_eq_getElem?_getD]
  simp

theorem inp_mono {n : ℕ} (a a' : Fin n → Bool) (Q : List Bool)
    (h : ∀ u, a u = true → a' u = true) :
    ∀ w, (List.ofFn a ++ Q).getD w false = true → (List.ofFn a' ++ Q).getD w false = true := by
  intro w hw
  by_cases hlt : w < n
  · rw [ofFn_get_lt a' Q w hlt]
    rw [ofFn_get_lt a Q w hlt] at hw
    exact h _ hw
  · rw [ofFn_get_ge a' Q w (by omega)]
    rw [ofFn_get_ge a Q w (by omega)] at hw
    exact hw

theorem inp_diff {n : ℕ} (a a' : Fin n → Bool) (Q : List Bool) (s : Fin n)
    (h : ∀ u, u ≠ s → a u = a' u) :
    ∀ w, w ≠ s.val → (List.ofFn a ++ Q).getD w false = (List.ofFn a' ++ Q).getD w false := by
  intro w hw
  by_cases hlt : w < n
  · rw [ofFn_get_lt a Q w hlt, ofFn_get_lt a' Q w hlt]
    exact h ⟨w, hlt⟩ (fun he => hw (congrArg Fin.val he))
  · rw [ofFn_get_ge a Q w (by omega), ofFn_get_ge a' Q w (by omega)]

def Mono {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  ∀ a a' : Fin n → Bool, (∀ u, a u = true → a' u = true) → ∀ i, f a i = true → f a' i = true

theorem mono_pow {n : ℕ} (e : Equiv.Perm (Fin n → Bool)) (he : Mono e) :
    ∀ m : ℕ, Mono (e ^ m : Equiv.Perm (Fin n → Bool))
  | 0 => by
    intro a a' h i hi
    rw [pow_zero, Equiv.Perm.one_apply] at hi ⊢
    exact h i hi
  | m + 1 => by
    intro a a' h i hi
    rw [pow_succ, Equiv.Perm.mul_apply] at hi ⊢
    exact mono_pow e he m _ _ (fun u hu => he a a' h u hu) i hi

theorem perm_of_mono {n : ℕ} (e : Equiv.Perm (Fin n → Bool)) (hinv : Mono (e⁻¹ : Equiv.Perm _)) :
    Mono e := by
  have hk : (e⁻¹) ^ (orderOf (e⁻¹)) = 1 := pow_orderOf_eq_one _
  have hpos : 0 < orderOf (e⁻¹) := orderOf_pos _
  obtain ⟨m, hm⟩ : ∃ m, orderOf (e⁻¹) = m + 1 := ⟨orderOf (e⁻¹) - 1, by omega⟩
  rw [hm, pow_succ] at hk
  have he : (e⁻¹) ^ m = e := by
    have h1 := eq_inv_of_mul_eq_one_left hk
    rw [inv_inv] at h1
    exact h1
  have h2 := mono_pow (e⁻¹) hinv m
  rw [he] at h2
  exact h2

theorem coord_of_mono {n : ℕ} (e : Equiv.Perm (Fin n → Bool)) (he : Mono e) (i : Fin n) :
    ∃ u : Fin n, ∀ x, e x u = x i := by
  classical
  have htop : e (fun _ => true) = fun _ => true := by
    funext u
    obtain ⟨y, hy⟩ := e.surjective (fun _ => true)
    exact he y (fun _ => true) (fun _ _ => rfl) u (by rw [hy])
  obtain ⟨u, hu⟩ : ∃ u, e (fun v => decide (v ≠ i)) u = false := by
    by_contra hno
    have hall : e (fun v => decide (v ≠ i)) = fun _ => true := by
      funext u
      by_contra hu
      exact hno ⟨u, by simpa using hu⟩
    have h1 := e.injective (hall.trans htop.symm)
    have h2 := congrFun h1 i
    simp at h2
  refine ⟨u, ?_⟩
  have hzero : ∀ x : Fin n → Bool, x i = false → e x u = false := by
    intro x hx
    by_contra hne
    have h1 : e x u = true := by simpa using hne
    have h2 := he x (fun v => decide (v ≠ i)) (fun v hv => by
      simp only [decide_eq_true_eq]
      intro hvi
      rw [hvi, hx] at hv
      exact absurd hv (by simp)) u h1
    rw [hu] at h2
    exact absurd h2 (by simp)
  have hsub : (Finset.univ.filter fun x : Fin n → Bool => x i = false) ⊆
      Finset.univ.filter fun x : Fin n → Bool => e x u = false := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero x (Finset.mem_filter.mp hx).2⟩
  have hcard : (Finset.univ.filter fun x : Fin n → Bool => e x u = false).card ≤
      (Finset.univ.filter fun x : Fin n → Bool => x i = false).card := by
    apply Finset.card_le_card_of_injOn (fun x => (e x) ∘ (Equiv.swap i u))
    · intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      show (e x) (Equiv.swap i u i) = false
      rw [Equiv.swap_apply_left]
      exact hx'
    · intro x _ y _ hxy
      apply e.injective
      funext v
      have h3 := congrFun hxy (Equiv.swap i u v)
      simpa using h3
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x
  cases hxu : e x u
  · cases hxi : x i
    · rfl
    · exfalso
      have hmem : x ∈ Finset.univ.filter fun x : Fin n → Bool => x i = false := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
      have h4 := (Finset.mem_filter.mp hmem).2
      rw [hxi] at h4
      exact absurd h4 (by simp)
  · cases hxi : x i
    · have h5 := hzero x hxi
      rw [hxu] at h5
      exact absurd h5 (by simp)
    · rfl

theorem sigma_exists (n h : ℕ) (E : Fin n → Fin n → Bool) (hirr : ∀ i, E i i = false)
    (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool) (C : Circuit)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hev : ∀ x : Fin n → Bool, ∀ i j : Fin n,
      C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
        (if E i j then (x i && x j) else (x i || x j))) :
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ ∀ i x, A (σ i) x = x i := by
  classical
  have hG : ∀ (x : Fin n → Bool) (i : Fin n),
      C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i i)) = x i := by
    intro x i
    have h1 := hev x i i
    rw [hirr i] at h1
    rw [h1]
    simp
  have hinj : Function.Injective (fun (x : Fin n → Bool) (u : Fin n) => A u x) := by
    intro x y hxy
    funext i
    have hxy' : (fun u => A u x) = (fun u => A u y) := hxy
    rw [← hG x i, ← hG y i, hxy']
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin n → Bool), ∀ x u, e x u = A u x :=
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun _ _ => rfl⟩
  have hsymm : ∀ (a : Fin n → Bool) (i : Fin n),
      (e⁻¹ : Equiv.Perm _) a i = C.eval (List.ofFn a ++ List.ofFn (fun v => B v i i)) := by
    intro a i
    obtain ⟨x, rfl⟩ := e.surjective a
    have h0 : (e⁻¹ : Equiv.Perm _) (e x) = x := e.symm_apply_apply x
    rw [h0]
    have h2 : (e x) = fun u => A u x := funext (he x)
    rw [h2]
    exact (hG x i).symm
  have hmono_inv : Mono (e⁻¹ : Equiv.Perm _) := by
    intro a a' haa i hi
    rw [hsymm] at hi ⊢
    rw [eval_eq] at hi ⊢
    exact W_mono C.gates hAO _ _ (by simp) (inp_mono a a' _ haa) _ le_rfl _ hi
  have hmono : Mono e := perm_of_mono e hmono_inv
  have hex : ∀ i, ∃ u, ∀ x, A u x = x i := by
    intro i
    obtain ⟨u, hu⟩ := coord_of_mono e hmono i
    exact ⟨u, fun x => (he x u).symm.trans (hu x)⟩
  choose σ hσ using hex
  have hσinj : Function.Injective σ := by
    intro i j hij
    have h1 := hσ i (fun v => decide (v = i))
    have h2 := hσ j (fun v => decide (v = i))
    rw [hij] at h1
    have h3 : decide (j = i) = decide (i = i) := h2.symm.trans h1
    have h4 : j = i := by simpa using h3
    exact h4.symm
  exact ⟨σ, Finite.injective_iff_bijective.mp hσinj, hσ⟩

def inpL {n h : ℕ} (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool)
    (x : Fin n → Bool) (i j : Fin n) : List Bool :=
  List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)

theorem inpL_len {n h : ℕ} (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool)
    (x : Fin n → Bool) (i j : Fin n) : (inpL A B x i j).length = n + h := by
  simp [inpL]

theorem flip_diff (n h : ℕ) (A : Fin n → (Fin n → Bool) → Bool)
    (B : Fin h → Fin n → Fin n → Bool) (σ : Fin n → Fin n) (hσb : Function.Bijective σ)
    (hσ : ∀ i x, A (σ i) x = x i) (x x' : Fin n → Bool) (z i j : Fin n)
    (hx : ∀ v, v ≠ z → x v = x' v) :
    ∀ w, w ≠ (σ z).val → (inpL A B x i j).getD w false = (inpL A B x' i j).getD w false := by
  apply inp_diff _ _ _ (σ z)
  intro u hu
  obtain ⟨v, rfl⟩ := hσb.2 u
  show A (σ v) x = A (σ v) x'
  rw [hσ, hσ]
  exact hx v (fun hv => hu (by rw [hv]))

theorem flip_mono (n h : ℕ) (A : Fin n → (Fin n → Bool) → Bool)
    (B : Fin h → Fin n → Fin n → Bool) (σ : Fin n → Fin n) (hσb : Function.Bijective σ)
    (hσ : ∀ i x, A (σ i) x = x i) (x x' : Fin n → Bool) (i j : Fin n)
    (hx : ∀ v, x v = true → x' v = true) :
    ∀ w, (inpL A B x i j).getD w false = true → (inpL A B x' i j).getD w false = true := by
  apply inp_mono
  intro u hu
  obtain ⟨v, rfl⟩ := hσb.2 u
  have hu' : A (σ v) x = true := hu
  show A (σ v) x' = true
  rw [hσ] at hu' ⊢
  exact hx v hu'

theorem bool_or_case (L0 L1 R0 R1 : Bool) (hm : R0 = true → R1 = true)
    (h1 : (L1 || R0) ≠ (L1 || R1)) (h2 : (L0 || R1) ≠ (L1 || R1)) : False := by
  revert L0 L1 R0 R1
  decide

theorem bool_and_case (L0 L1 R0 R1 : Bool) (hm : L0 = true → L1 = true)
    (h1 : (L0 && R0) ≠ (L0 && R1)) (h2 : (L0 && R0) ≠ (L1 && R0)) : False := by
  revert L0 L1 R0 R1
  decide

def X3 {n : ℕ} (i j : Fin n) (a b : Bool) : Fin n → Bool :=
  fun v => if v = i then a else if v = j then b else false

def wv {n h : ℕ} (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool)
    (C : Circuit) (i j : Fin n) (k w : ℕ) (a b : Bool) : Bool :=
  (W C.gates (inpL A B (X3 i j a b) i j) k).getD w false

theorem key (n h : ℕ) (E : Fin n → Fin n → Bool)
    (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool) (C : Circuit)
    (σ : Fin n → Fin n) (hσb : Function.Bijective σ) (hσ : ∀ i x, A (σ i) x = x i)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hev : ∀ x : Fin n → Bool, ∀ i j : Fin n,
      C.eval (inpL A B x i j) = (if E i j then (x i && x j) else (x i || x j)))
    (k : ℕ) (hk : k < C.gates.length) (i j : Fin n) (ti tj : ℕ)
    (hti : top (n + h) C.gates C.output (σ i).val k = ti)
    (htj : top (n + h) C.gates C.output (σ j).val k = tj)
    (hne : ti ≠ tj) (hci : cn C.gates C.output ti ≤ 1) (hcj : cn C.gates C.output tj ≤ 1)
    (hin : (C.gates.getD k dg).inputs = [ti, tj]) :
    (E i j = true ↔ (C.gates.getD k dg).op = GateOp.and) := by
  have hij : i ≠ j := by
    intro hh
    apply hne
    rw [← hti, ← htj, hh]
  have hout : ∀ a b, C.eval (inpL A B (X3 i j a b) i j) =
      if E i j then (a && b) else (a || b) := by
    intro a b
    have h1 := hev (X3 i j a b) i j
    have e1 : X3 i j a b i = a := by simp [X3]
    have e2 : X3 i j a b j = b := by simp [X3, hij.symm]
    rw [e1, e2] at h1
    exact h1
  have hlen : ∀ a b, (inpL A B (X3 i j a b) i j).length = n + h :=
    fun a b => inpL_len A B _ i j
  have hdj : ∀ a, ∀ v, v ≠ j → X3 i j a false v = X3 i j a true v := by
    intro a v hv
    simp [X3, hv]
  have hdi : ∀ b, ∀ v, v ≠ i → X3 i j false b v = X3 i j true b v := by
    intro b v hv
    simp [X3, hv]
  have hmi : ∀ b, ∀ v, X3 i j false b v = true → X3 i j true b v = true := by
    intro b v hvt
    by_cases hv : v = i
    · simp [X3, hv]
    · have e : X3 i j true b v = X3 i j false b v := by simp [X3, hv]
      rw [e]
      exact hvt
  have hmj : ∀ a, ∀ v, X3 i j a false v = true → X3 i j a true v = true := by
    intro a v hvt
    by_cases hvi : v = i
    · have e : X3 i j a true v = X3 i j a false v := by simp [X3, hvi]
      rw [e]
      exact hvt
    · by_cases hvj : v = j
      · simp [X3, hvj, hij.symm]
      · have e : X3 i j a true v = X3 i j a false v := by simp [X3, hvi, hvj]
        rw [e]
        exact hvt
  have hmonoj : ∀ a, wv A B C i j k tj a false = true → wv A B C i j k tj a true = true := by
    intro a hv
    exact W_mono C.gates hAO _ _ (by rw [hlen, hlen])
      (flip_mono n h A B σ hσb hσ _ _ i j (hmj a)) k (Nat.le_of_lt hk) tj hv
  have hvi : ∀ a, wv A B C i j k ti a false = wv A B C i j k ti a true := by
    intro a
    exact indep (n + h) C.gates C.output _ _ (hlen a false) (hlen a true) (σ j).val
      (flip_diff n h A B σ hσb hσ _ _ j i j (hdj a)) k hk (by rw [htj]; exact hcj) ti
      (by rw [htj]; exact hne) (by rw [hin]; simp) hci
  have hvj : ∀ b, wv A B C i j k tj false b = wv A B C i j k tj true b := by
    intro b
    exact indep (n + h) C.gates C.output _ _ (hlen false b) (hlen true b) (σ i).val
      (flip_diff n h A B σ hσb hσ _ _ i i j (hdi b)) k hk (by rw [hti]; exact hci) tj
      (by rw [hti]; exact hne.symm) (by rw [hin]; simp) hcj
  have hbi : ∀ b, wv A B C i j (k + 1) (n + h + k) false b =
      wv A B C i j (k + 1) (n + h + k) true b →
      C.eval (inpL A B (X3 i j false b) i j) = C.eval (inpL A B (X3 i j true b) i j) := by
    intro b hg
    exact bottle C (n + h) _ _ (hlen false b) (hlen true b) (σ i).val
      (flip_diff n h A B σ hσb hσ _ _ i i j (hdi b)) k hk (by rw [hti, hin]; simp)
      (by rw [hti]; exact hci) hg
  have hbj : ∀ a, wv A B C i j (k + 1) (n + h + k) a false =
      wv A B C i j (k + 1) (n + h + k) a true →
      C.eval (inpL A B (X3 i j a false) i j) = C.eval (inpL A B (X3 i j a true) i j) := by
    intro a hg
    exact bottle C (n + h) _ _ (hlen a false) (hlen a true) (σ j).val
      (flip_diff n h A B σ hσb hσ _ _ j i j (hdj a)) k hk (by rw [htj, hin]; simp)
      (by rw [htj]; exact hcj) hg
  have hmono : ∀ b, wv A B C i j k ti false b = true → wv A B C i j k ti true b = true := by
    intro b hv
    exact W_mono C.gates hAO _ _ (by rw [hlen, hlen])
      (flip_mono n h A B σ hσb hσ _ _ i j (hmi b)) k (Nat.le_of_lt hk) ti hv
  have hgate : ∀ a b, wv A B C i j (k + 1) (n + h + k) a b =
      (C.gates.getD k dg).op.eval [wv A B C i j k ti a b, wv A B C i j k tj a b] := by
    intro a b
    have e := W_get_eq C.gates (inpL A B (X3 i j a b) i j) k
    rw [hlen a b, hin] at e
    exact e
  constructor
  · intro hE
    rcases hAO _ (getD_mem C.gates k hk) with hop | hop
    · exact hop
    · exfalso
      have h1 : wv A B C i j (k + 1) (n + h + k) true false ≠
          wv A B C i j (k + 1) (n + h + k) true true := by
        intro hh
        have h3 := hbj true hh
        rw [hout, hout, if_pos hE, if_pos hE] at h3
        exact absurd h3 (by decide)
      have h2 : wv A B C i j (k + 1) (n + h + k) false true ≠
          wv A B C i j (k + 1) (n + h + k) true true := by
        intro hh
        have h3 := hbi true hh
        rw [hout, hout, if_pos hE, if_pos hE] at h3
        exact absurd h3 (by decide)
      rw [hgate, hgate, hop] at h1 h2
      simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false] at h1 h2
      rw [hvi true] at h1
      rw [hvj true] at h2
      exact bool_or_case _ _ _ _ (hmonoj true) h1 h2
  · intro hop
    by_contra hE
    have h1 : wv A B C i j (k + 1) (n + h + k) false false ≠
        wv A B C i j (k + 1) (n + h + k) false true := by
      intro hh
      have h3 := hbj false hh
      rw [hout, hout, if_neg hE, if_neg hE] at h3
      exact absurd h3 (by decide)
    have h2 : wv A B C i j (k + 1) (n + h + k) false false ≠
        wv A B C i j (k + 1) (n + h + k) true false := by
      intro hh
      have h3 := hbi false hh
      rw [hout, hout, if_neg hE, if_neg hE] at h3
      exact absurd h3 (by decide)
    rw [hgate, hgate, hop] at h1 h2
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h1 h2
    rw [← hvi false] at h1
    rw [← hvj false] at h2
    exact bool_and_case _ _ _ _ (hmono false) h1 h2

theorem p4free (n h : ℕ) (E : Fin n → Fin n → Bool) (hsym : ∀ i j, E i j = E j i)
    (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool) (C : Circuit)
    (σ : Fin n → Fin n) (hσb : Function.Bijective σ) (hσ : ∀ i x, A (σ i) x = x i)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (h2 : ∀ g ∈ C.gates, g.inputs.length = 2)
    (hev : ∀ x : Fin n → Bool, ∀ i j : Fin n,
      C.eval (inpL A B x i j) = (if E i j then (x i && x j) else (x i || x j))) :
    ∀ k, k ≤ C.gates.length → ∀ t : ℕ, ¬ ∃ i j u v : Fin n,
      top (n + h) C.gates C.output (σ i).val k = t ∧
      top (n + h) C.gates C.output (σ j).val k = t ∧
      top (n + h) C.gates C.output (σ u).val k = t ∧
      top (n + h) C.gates C.output (σ v).val k = t ∧
      [i, j, u, v].Nodup ∧ E i j = true ∧ E j u = true ∧ E u v = true ∧
      E i u = false ∧ E i v = false ∧ E j v = false := by
  intro k
  induction k with
  | zero =>
    rintro _ t ⟨i, j, u, v, hi, hj, _, _, hnd, _⟩
    have hij : σ i = σ j := Fin.ext (hi.trans hj.symm)
    have h3 := hσb.1 hij
    subst h3
    simp at hnd
  | succ k ih =>
    rintro hk t ⟨i, j, u, v, hi, hj, hu, hv, hnd, eij, eju, euv, eiu, eiv, ejv⟩
    have ihk := ih (Nat.le_of_succ_le hk)
    have hklt : k < C.gates.length := hk
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h2 _ (getD_mem C.gates k hklt))
    by_cases htk : t = n + h + k
    · subst htk
      have hcond : ∀ z : Fin n, top (n + h) C.gates C.output (σ z).val (k + 1) = n + h + k →
          top (n + h) C.gates C.output (σ z).val k ∈ (C.gates.getD k dg).inputs ∧
            cn C.gates C.output (top (n + h) C.gates C.output (σ z).val k) ≤ 1 := by
        intro z hz
        by_contra hc
        rw [top_neg _ _ _ _ _ hc] at hz
        have h4 := top_lt (n + h) C.gates C.output (σ z).val
          (by have h5 := (σ z).isLt; omega) k
        omega
      have hcross : ∀ z1 z2 : Fin n,
          top (n + h) C.gates C.output (σ z1).val (k + 1) = n + h + k →
          top (n + h) C.gates C.output (σ z2).val (k + 1) = n + h + k →
          top (n + h) C.gates C.output (σ z1).val k ≠
            top (n + h) C.gates C.output (σ z2).val k →
          (E z1 z2 = true ↔ (C.gates.getD k dg).op = GateOp.and) := by
        intro z1 z2 hz1 hz2 hne
        obtain ⟨m1, c1⟩ := hcond z1 hz1
        obtain ⟨m2, c2⟩ := hcond z2 hz2
        rw [hab] at m1 m2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
        · exact absurd (m1.trans m2.symm) hne
        · exact key n h E A B C σ hσb hσ hAO hev k hklt z1 z2 a b m1 m2
            (by rw [← m1, ← m2]; exact hne) (by rw [← m1]; exact c1) (by rw [← m2]; exact c2) hab
        · rw [hsym z1 z2]
          exact key n h E A B C σ hσb hσ hAO hev k hklt z2 z1 a b m2 m1
            (by rw [← m1, ← m2]; exact hne.symm) (by rw [← m2]; exact c2)
            (by rw [← m1]; exact c1) hab
        · exact absurd (m1.trans m2.symm) hne
      by_cases hop : (C.gates.getD k dg).op = GateOp.and
      · have s1 : top (n + h) C.gates C.output (σ i).val k =
            top (n + h) C.gates C.output (σ u).val k := by
          by_contra hh
          have h6 := (hcross i u hi hu hh).mpr hop
          rw [eiu] at h6
          exact absurd h6 (by simp)
        have s2 : top (n + h) C.gates C.output (σ i).val k =
            top (n + h) C.gates C.output (σ v).val k := by
          by_contra hh
          have h6 := (hcross i v hi hv hh).mpr hop
          rw [eiv] at h6
          exact absurd h6 (by simp)
        have s3 : top (n + h) C.gates C.output (σ j).val k =
            top (n + h) C.gates C.output (σ v).val k := by
          by_contra hh
          have h6 := (hcross j v hj hv hh).mpr hop
          rw [ejv] at h6
          exact absurd h6 (by simp)
        exact ihk _ ⟨i, j, u, v, rfl, s3.trans s2.symm, s1.symm, s2.symm, hnd, eij, eju, euv,
          eiu, eiv, ejv⟩
      · have s1 : top (n + h) C.gates C.output (σ i).val k =
            top (n + h) C.gates C.output (σ j).val k := by
          by_contra hh
          exact hop ((hcross i j hi hj hh).mp eij)
        have s2 : top (n + h) C.gates C.output (σ j).val k =
            top (n + h) C.gates C.output (σ u).val k := by
          by_contra hh
          exact hop ((hcross j u hj hu hh).mp eju)
        have s3 : top (n + h) C.gates C.output (σ u).val k =
            top (n + h) C.gates C.output (σ v).val k := by
          by_contra hh
          exact hop ((hcross u v hu hv hh).mp euv)
        exact ihk _ ⟨i, j, u, v, rfl, s1.symm, (s1.trans s2).symm,
          (s1.trans (s2.trans s3)).symm, hnd, eij, eju, euv, eiu, eiv, ejv⟩
    · have hold : ∀ z : Fin n, top (n + h) C.gates C.output (σ z).val (k + 1) = t →
          top (n + h) C.gates C.output (σ z).val k = t := by
        intro z hz
        by_cases hc : top (n + h) C.gates C.output (σ z).val k ∈ (C.gates.getD k dg).inputs ∧
            cn C.gates C.output (top (n + h) C.gates C.output (σ z).val k) ≤ 1
        · rw [top_pos _ _ _ _ _ hc] at hz
          exact absurd hz.symm htk
        · rw [top_neg _ _ _ _ _ hc] at hz
          exact hz
      exact ihk t ⟨i, j, u, v, hold i hi, hold j hj, hold u hu, hold v hv, hnd, eij, eju, euv,
        eiu, eiv, ejv⟩

theorem inj_fin (s : Finset ℕ) (m : ℕ) (hs : s.card ≤ m + 1) :
    ∃ g : ℕ → Fin (m + 1), ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b := by
  classical
  refine ⟨fun a => if ha : a ∈ s then Fin.castLE hs (s.equivFin ⟨a, ha⟩) else 0, ?_⟩
  intro a ha b hb hab
  simp only [dif_pos ha, dif_pos hb] at hab
  have h1 := s.equivFin.injective (Fin.castLE_injective hs hab)
  exact congrArg Subtype.val h1

theorem fwd (n : ℕ) (E : Fin n → Fin n → Bool) (hirr : ∀ i, E i i = false)
    (hsym : ∀ i j, E i j = E j i) (f h : ℕ)
    (A : Fin n → (Fin n → Bool) → Bool) (B : Fin h → Fin n → Fin n → Bool) (C : Circuit)
    (hAO2 : PEqualNP.TopForm.IsAO2 (n + h) C)
    (hpin : ∀ i : Fin n, (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count i.val ≤ 1)
    (hsh : ((Finset.range C.size).filter (fun j =>
      2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + h + j))).card ≤ f)
    (hev : ∀ x : Fin n → Bool, ∀ i j : Fin n,
      C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
        (if E i j then (x i && x j) else (x i || x j))) :
    ∃ c : Fin n → Fin (f + 1), ¬ ∃ i j u v : Fin n, [i, j, u, v].Nodup ∧
      c i = c j ∧ c j = c u ∧ c u = c v ∧
      E i j = true ∧ E j u = true ∧ E u v = true ∧
      E i u = false ∧ E i v = false ∧ E j v = false := by
  classical
  obtain ⟨hAO, -, h2⟩ := hAO2
  obtain ⟨σ, hσb, hσ⟩ := sigma_exists n h E hirr A B C hAO hev
  obtain ⟨T, hT⟩ : ∃ T : Fin n → ℕ,
      ∀ z, T z = top (n + h) C.gates C.output (σ z).val C.gates.length := ⟨_, fun _ => rfl⟩
  have halive : ∀ z, cn C.gates C.output (T z) ≤ 1 → T z = C.output := by
    intro z hc
    by_contra hne
    have hd := dead C (n + h) (inpL A B (fun _ => false) z z)
      (inpL A B (fun v => decide (v = z)) z z) (inpL_len A B _ z z) (inpL_len A B _ z z)
      (σ z).val
      (flip_diff n h A B σ hσb hσ _ _ z z z (by intro v hv; simp [hv]))
      (by rw [← hT]; exact hc) (by rw [← hT]; exact hne)
    have e1 : C.eval (inpL A B (fun _ => false) z z) = false :=
      (hev (fun _ => false) z z).trans (by rw [hirr z]; simp)
    have e2 : C.eval (inpL A B (fun v => decide (v = z)) z z) = true :=
      (hev (fun v => decide (v = z)) z z).trans (by rw [hirr z]; simp)
    rw [e1, e2] at hd
    exact absurd hd (by simp)
  have hgate : ∀ z, 2 ≤ cn C.gates C.output (T z) →
      ∃ j, j < C.gates.length ∧ T z = n + h + j := by
    intro z hc
    rcases top_cases (n + h) C.gates C.output (σ z).val C.gates.length with h1 | ⟨j, hj, h1⟩
    · exfalso
      rw [hT, h1] at hc
      have h3 : cn C.gates C.output (σ z).val ≤ 1 := hpin (σ z)
      omega
    · exact ⟨j, hj, by rw [hT, h1]⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → ℕ, ∀ z, κ z =
      if 2 ≤ cn C.gates C.output (T z) then T z - (n + h) + 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset ℕ, Fs = (Finset.range C.size).filter (fun j =>
      2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + h + j)) := ⟨_, rfl⟩
  rw [← hFs] at hsh
  have hsub : Finset.univ.image κ ⊆ insert 0 (Fs.image (fun j => j + 1)) := by
    intro a ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    rw [hκ]
    by_cases c : 2 ≤ cn C.gates C.output (T z)
    · rw [if_pos c]
      obtain ⟨j, hj, e⟩ := hgate z c
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, ?_⟩)
      · rw [hFs]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩
        rw [e] at c
        exact c
      · show j + 1 = T z - (n + h) + 1
        rw [e]
        omega
    · rw [if_neg c]
      exact Finset.mem_insert_self _ _
  have hcard : (Finset.univ.image κ).card ≤ f + 1 := by
    have h7 := Finset.card_le_card hsub
    have h8 := Finset.card_insert_le 0 (Fs.image (fun j => j + 1))
    have h9 := Finset.card_image_le (s := Fs) (f := fun j => j + 1)
    omega
  obtain ⟨g, hg⟩ := inj_fin (Finset.univ.image κ) f hcard
  have hκT : ∀ z1 z2, g (κ z1) = g (κ z2) → T z1 = T z2 := by
    intro z1 z2 hh
    have hkk := hg _ (Finset.mem_image_of_mem κ (Finset.mem_univ z1)) _
      (Finset.mem_image_of_mem κ (Finset.mem_univ z2)) hh
    rw [hκ, hκ] at hkk
    by_cases c1 : 2 ≤ cn C.gates C.output (T z1) <;>
      by_cases c2 : 2 ≤ cn C.gates C.output (T z2)
    · obtain ⟨j1, _, e1⟩ := hgate z1 c1
      obtain ⟨j2, _, e2⟩ := hgate z2 c2
      rw [if_pos c1, if_pos c2] at hkk
      omega
    · rw [if_pos c1, if_neg c2] at hkk
      omega
    · rw [if_neg c1, if_pos c2] at hkk
      omega
    · rw [halive z1 (by omega), halive z2 (by omega)]
  refine ⟨fun z => g (κ z), ?_⟩
  rintro ⟨i, j, u, v, hnd, cij, cju, cuv, eij, eju, euv, eiu, eiv, ejv⟩
  have t1 := hκT i j cij
  have t2 := hκT j u cju
  have t3 := hκT u v cuv
  exact p4free n h E hsym A B C σ hσb hσ hAO h2 hev C.gates.length le_rfl (T i)
    ⟨i, j, u, v, (hT i).symm, (hT j).symm.trans t1.symm, (hT u).symm.trans (t1.trans t2).symm,
      (hT v).symm.trans ((t1.trans t2).trans t3).symm, hnd, eij, eju, euv, eiu, eiv, ejv⟩

abbrev b_h (n : ℕ) : ℕ := Fintype.card (Fin n → Fin n → Bool)

def b_g (op : GateOp) (a b : ℕ) : Gate := ⟨op, [a, b]⟩

def b_d (a w : ℕ) : ℕ := if a = w then 1 else 0

theorem b_d_spec (a w : ℕ) : (a = w → b_d a w = 1) ∧ (a ≠ w → b_d a w = 0) := by
  unfold b_d
  constructor
  · intro h
    rw [if_pos h]
  · intro h
    rw [if_neg h]

def b_pc (L : List Gate) (w : ℕ) : ℕ := (L.flatMap (fun g => g.inputs)).count w

theorem b_pc_append (X Y : List Gate) (w : ℕ) : b_pc (X ++ Y) w = b_pc X w + b_pc Y w := by
  unfold b_pc
  rw [List.flatMap_append, List.count_append]

theorem b_pc_one (op : GateOp) (a b w : ℕ) : b_pc [b_g op a b] w = b_d a w + b_d b w := by
  unfold b_pc b_g b_d
  by_cases ha : a = w <;> by_cases hb : b = w <;> simp [ha, hb]

def b_wf (N : ℕ) (L : List Gate) : Prop :=
  ∀ j (hj : j < L.length), (L[j].op = GateOp.and ∨ L[j].op = GateOp.or) ∧
    ∃ a b, L[j].inputs = [a, b] ∧ a < N + j ∧ b < N + j

theorem b_wf_nil (N : ℕ) : b_wf N [] := by
  intro j hj
  exact absurd hj (by simp)

theorem b_wf_snoc (N : ℕ) (L : List Gate) (op : GateOp) (a b : ℕ) (hL : b_wf N L)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ha : a < N + L.length) (hb : b < N + L.length) :
    b_wf N (L ++ [b_g op a b]) := by
  intro j hj
  by_cases h : j < L.length
  · have e : (L ++ [b_g op a b])[j] = L[j] := List.getElem_append_left h
    rw [e]
    exact hL j h
  · have hj' : j = L.length := by
      rw [List.length_append, List.length_singleton] at hj
      omega
    subst hj'
    have e : (L ++ [b_g op a b])[L.length] = b_g op a b := by simp
    rw [e]
    exact ⟨hop, a, b, rfl, ha, hb⟩

theorem b_pc_big (N : ℕ) (L : List Gate) (hL : b_wf N L) (w : ℕ) (hw : N + L.length ≤ w) :
    b_pc L w = 0 := by
  unfold b_pc
  rw [List.count_eq_zero]
  intro hmem
  obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  obtain ⟨-, a, b, hin, ha, hb⟩ := hL j hj
  rw [hin] at hwg
  simp at hwg
  omega

def b_w (L : List Gate) (y : List Bool) : List Bool :=
  L.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) y

def b_v (L : List Gate) (y : List Bool) (w : ℕ) : Bool := (b_w L y).getD w false

theorem b_w_cons (g : Gate) (L : List Gate) (y : List Bool) :
    b_w (g :: L) y = b_w L (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) := rfl

theorem b_w_length (L : List Gate) : ∀ y : List Bool, (b_w L y).length = y.length + L.length := by
  induction L with
  | nil =>
    intro y
    rfl
  | cons g L ih =>
    intro y
    rw [b_w_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem b_w_pre (L : List Gate) : ∀ (y : List Bool) (w : ℕ), w < y.length →
    (b_w L y).getD w false = y.getD w false := by
  induction L with
  | nil =>
    intro y w _
    rfl
  | cons g L ih =>
    intro y w hw
    rw [b_w_cons, ih _ w (by rw [List.length_append]; omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

theorem b_w_append (X Y : List Gate) (y : List Bool) : b_w (X ++ Y) y = b_w Y (b_w X y) := by
  unfold b_w
  rw [List.foldl_append]

theorem b_v_old (X Y : List Gate) (y : List Bool) (w : ℕ) (hw : w < y.length + X.length) :
    b_v (X ++ Y) y w = b_v X y w := by
  unfold b_v
  rw [b_w_append]
  exact b_w_pre Y _ w (by rw [b_w_length]; exact hw)

theorem b_v_new (L : List Gate) (op : GateOp) (a b : ℕ) (y : List Bool) :
    b_v (L ++ [b_g op a b]) y (y.length + L.length) =
      op.eval [b_v L y a, b_v L y b] := by
  unfold b_v
  rw [b_w_append, ← b_w_length L y]
  show ((b_w L y) ++ [op.eval [(b_w L y).getD a false, (b_w L y).getD b false]]).getD
    (b_w L y).length false = _
  rw [List.getD_eq_getElem?_getD]
  simp

noncomputable def b_inp (n : ℕ) (x : Fin n → Bool) (i j : Fin n) : List Bool :=
  List.ofFn (fun u : Fin n => x u) ++
    List.ofFn (fun v : Fin (b_h n) => (Fintype.equivFin (Fin n → Fin n → Bool)).symm v i j)

theorem b_inp_length (n : ℕ) (x : Fin n → Bool) (i j : Fin n) :
    (b_inp n x i j).length = n + b_h n := by
  unfold b_inp
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

noncomputable def b_q (n : ℕ) (ψ : Fin n → Fin n → Bool) : ℕ :=
  n + ((Fintype.equivFin (Fin n → Fin n → Bool)) ψ).val

theorem b_q_lt (n : ℕ) (ψ : Fin n → Fin n → Bool) : b_q n ψ < n + b_h n := by
  unfold b_q
  have h := ((Fintype.equivFin (Fin n → Fin n → Bool)) ψ).isLt
  show n + _ < n + Fintype.card (Fin n → Fin n → Bool)
  omega

theorem b_q_ge (n : ℕ) (ψ : Fin n → Fin n → Bool) : n ≤ b_q n ψ := by
  unfold b_q
  omega

theorem b_inp_data (n : ℕ) (x : Fin n → Bool) (i j : Fin n) (u : Fin n) :
    (b_inp n x i j).getD u.val false = x u := by
  unfold b_inp
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact u.isLt)]
  simp

theorem b_inp_query (n : ℕ) (x : Fin n → Bool) (i j : Fin n) (ψ : Fin n → Fin n → Bool) :
    (b_inp n x i j).getD (b_q n ψ) false = ψ i j := by
  unfold b_inp b_q
  have hk := ((Fintype.equivFin (Fin n → Fin n → Bool)) ψ).isLt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_ofFn]; omega)]
  rw [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos hk]
  simp

theorem b_new (n : ℕ) (L : List Gate) (op : GateOp) (a b : ℕ) (x : Fin n → Bool) (i j : Fin n)
    (w : ℕ) (hw : w = n + b_h n + L.length) :
    b_v (L ++ [b_g op a b]) (b_inp n x i j) w =
      op.eval [b_v L (b_inp n x i j) a, b_v L (b_inp n x i j) b] := by
  subst hw
  have h := b_v_new L op a b (b_inp n x i j)
  rw [b_inp_length] at h
  exact h

theorem b_old (n : ℕ) (X Y : List Gate) (x : Fin n → Bool) (i j : Fin n) (w : ℕ)
    (hw : w < n + b_h n + X.length) :
    b_v (X ++ Y) (b_inp n x i j) w = b_v X (b_inp n x i j) w :=
  b_v_old X Y _ w (by rw [b_inp_length]; exact hw)

theorem b_vdata (n : ℕ) (L : List Gate) (x : Fin n → Bool) (i j : Fin n) (u : Fin n) :
    b_v L (b_inp n x i j) u.val = x u := by
  unfold b_v
  rw [b_w_pre L _ _ (by rw [b_inp_length]; have := u.isLt; omega)]
  exact b_inp_data n x i j u

theorem b_vquery (n : ℕ) (L : List Gate) (x : Fin n → Bool) (i j : Fin n)
    (ψ : Fin n → Fin n → Bool) : b_v L (b_inp n x i j) (b_q n ψ) = ψ i j := by
  unfold b_v
  rw [b_w_pre L _ _ (by rw [b_inp_length]; exact b_q_lt n ψ)]
  exact b_inp_query n x i j ψ

def b_val (iS jS xi xj e : Bool) : Bool :=
  if iS then (if jS then (if e then xi && xj else xi || xj) else xi) else xj

def b_opB (pol : Bool) : GateOp := if pol then GateOp.or else GateOp.and

def b_opA (pol : Bool) : GateOp := if pol then GateOp.and else GateOp.or

theorem b_mv : ∀ (pol iT jT iU jU vT vU xi xj e : Bool),
    ((iT || jT) = true → vT = b_val iT jT xi xj e) →
    ((iU || jU) = true → vU = b_val iU jU xi xj e) →
    (iT && iU) = false → (jT && jU) = false →
    ((iT && jU) = true → e = pol) → ((iU && jT) = true → e = pol) →
    ((iT || iU) || (jT || jU)) = true →
    (b_opA pol).eval [(b_opB pol).eval [vT, (pol != (iT || jT))],
      (b_opB pol).eval [vU, (pol != (iU || jU))]] = b_val (iT || iU) (jT || jU) xi xj e := by
  decide

theorem b_cv : ∀ (iW jW iS jS a b xi xj e : Bool),
    ((iW || jW) = true → a = b_val iW jW xi xj e) →
    ((iS || jS) = true → b = b_val iS jS xi xj e) →
    (iW && iS) = false → (jW && jS) = false →
    ((iW || iS) || (jW || jS)) = true →
    GateOp.or.eval [GateOp.and.eval [a, GateOp.or.eval [GateOp.and.eval [b, (iS || jS)],
        (if (iS || jS) then (if (iW || jW) then !e else false) else true)]],
      GateOp.and.eval [GateOp.and.eval [b, (iS || jS)],
        (if (iS || jS) then (if (iW || jW) then !e else true) else false)]] =
      b_val (iW || iS) (jW || jS) xi xj e := by
  decide

def b_free {n : ℕ} (E : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ i j u v, i ∈ S → j ∈ S → u ∈ S → v ∈ S → E i j = true → E j u = true → E u v = true →
    E i u = false → E i v = false → E j v = false → False

theorem b_free_mono {n : ℕ} {E : Fin n → Fin n → Bool} {S T : Finset (Fin n)}
    (h : b_free E S) (hTS : T ⊆ S) : b_free E T :=
  fun i j u v hi hj hu hv => h i j u v (hTS hi) (hTS hj) (hTS hu) (hTS hv)

theorem b_free_pol {n : ℕ} {E : Fin n → Fin n → Bool} (hsym : ∀ i j, E i j = E j i)
    {S : Finset (Fin n)} (h : b_free E S) (pol : Bool) (w a v c : Fin n)
    (hw : w ∈ S) (ha : a ∈ S) (hv : v ∈ S) (hc : c ∈ S)
    (h1 : E w a = !pol) (h2 : E a v = !pol) (h3 : E v c = !pol)
    (h4 : E w v = pol) (h5 : E w c = pol) (h6 : E a c = pol) : False := by
  cases pol
  · exact h w a v c hw ha hv hc (by simpa using h1) (by simpa using h2) (by simpa using h3)
      h4 h5 h6
  · refine h a c w v ha hc hw hv h6 ?_ h4 ?_ ?_ ?_
    · rw [hsym]
      exact h5
    · rw [hsym]
      simpa using h1
    · simpa using h2
    · rw [hsym]
      simpa using h3

theorem b_bne (x p : Bool) (h : x ≠ p) : x = !p := by
  cases x <;> cases p <;> simp_all

theorem b_bne' (x p : Bool) (h : x ≠ !p) : x = p := by
  cases x <;> cases p <;> simp_all

theorem b_split {n : ℕ} (E : Fin n → Fin n → Bool) (hsym : ∀ i j, E i j = E j i) :
    ∀ S : Finset (Fin n), 2 ≤ S.card → b_free E S →
      ∃ (pol : Bool) (T : Finset (Fin n)), T.Nonempty ∧ T ⊆ S ∧ (S \ T).Nonempty ∧
        ∀ a ∈ T, ∀ b ∈ S \ T, E a b = pol := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro h
    simp at h
  · intro v S' hv ih hcard hfree
    rw [Finset.card_insert_of_notMem hv] at hcard
    have hfree' : b_free E S' := b_free_mono hfree (Finset.subset_insert v S')
    have hvI : v ∈ insert v S' := Finset.mem_insert_self v S'
    have hsd : ∀ b, b ∈ insert v S' \ {v} → b ∈ S' := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb.1 with h | h
      · exact absurd h hb.2
      · exact h
    have hsing : ({v} : Finset (Fin n)) ⊆ insert v S' := by
      intro b hb
      rw [Finset.mem_singleton] at hb
      rw [hb]
      exact hvI
    by_cases hc1 : S'.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have haS : a ∈ S' := by
        rw [ha]
        exact Finset.mem_singleton_self a
      refine ⟨E v a, {v}, Finset.singleton_nonempty v, hsing, ⟨a, ?_⟩, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨Finset.mem_insert_of_mem haS, fun h => hv (h ▸ haS)⟩
      · intro x hx y hy
        rw [Finset.mem_singleton] at hx
        have hy' := hsd y hy
        rw [ha, Finset.mem_singleton] at hy'
        rw [hx, hy']
    · obtain ⟨pol, T', hT'ne, hT'S, hU'ne, hcross⟩ := ih (by omega) hfree'
      have hvT : v ∉ T' := fun h => hv (hT'S h)
      have hsne : (insert v S' \ {v}).Nonempty := by
        obtain ⟨b, hb⟩ := hT'ne
        refine ⟨b, ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨Finset.mem_insert_of_mem (hT'S hb), fun h => hvT (h ▸ hb)⟩
      by_cases hA : ∀ a ∈ S', E v a = pol
      · refine ⟨pol, {v}, Finset.singleton_nonempty v, hsing, hsne, ?_⟩
        intro x hx y hy
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hA y (hsd y hy)
      by_cases hB : ∀ a ∈ S', E v a = !pol
      · refine ⟨!pol, {v}, Finset.singleton_nonempty v, hsing, hsne, ?_⟩
        intro x hx y hy
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hB y (hsd y hy)
      by_cases hC : ∀ a ∈ T', E v a = pol
      · refine ⟨pol, T', hT'ne, fun a ha => Finset.mem_insert_of_mem (hT'S ha), ⟨v, ?_⟩, ?_⟩
        · rw [Finset.mem_sdiff]
          exact ⟨hvI, hvT⟩
        · intro a ha b hb
          rw [Finset.mem_sdiff, Finset.mem_insert] at hb
          rcases hb.1 with h | h
          · rw [h, hsym]
            exact hC a ha
          · exact hcross a ha b (Finset.mem_sdiff.mpr ⟨h, hb.2⟩)
      by_cases hD : ∀ a ∈ S' \ T', E v a = pol
      · refine ⟨pol, S' \ T', hU'ne,
          fun a ha => Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ha).1, ⟨v, ?_⟩, ?_⟩
        · rw [Finset.mem_sdiff]
          exact ⟨hvI, fun h => hv (Finset.mem_sdiff.mp h).1⟩
        · intro a ha b hb
          rw [Finset.mem_sdiff, Finset.mem_insert] at hb
          rcases hb.1 with h | h
          · rw [h, hsym]
            exact hD a ha
          · have hbT : b ∈ T' := by
              by_contra hbT
              exact hb.2 (Finset.mem_sdiff.mpr ⟨h, hbT⟩)
            rw [hsym]
            exact hcross b hbT a ha
      obtain ⟨w, hw0⟩ := not_forall.mp hB
      obtain ⟨hwS, hw⟩ := not_imp.mp hw0
      obtain ⟨a1, ha10⟩ := not_forall.mp hC
      obtain ⟨ha1T, ha1⟩ := not_imp.mp ha10
      obtain ⟨c1, hc10⟩ := not_forall.mp hD
      obtain ⟨hc1U, hc1⟩ := not_imp.mp hc10
      have hw' : E v w = pol := b_bne' _ _ hw
      have ha1' : E v a1 = !pol := b_bne _ _ ha1
      have hc1' : E v c1 = !pol := b_bne _ _ hc1
      by_cases hwT : w ∈ T'
      · refine ⟨pol, T'.filter (fun b => E v b = pol),
          ⟨w, Finset.mem_filter.mpr ⟨hwT, hw'⟩⟩, ?_, ⟨v, ?_⟩, ?_⟩
        · intro a ha
          exact Finset.mem_insert_of_mem (hT'S (Finset.mem_filter.mp ha).1)
        · rw [Finset.mem_sdiff]
          exact ⟨hvI, fun h => hvT (Finset.mem_filter.mp h).1⟩
        · intro a ha b hb
          obtain ⟨haT, hav⟩ := Finset.mem_filter.mp ha
          rw [Finset.mem_sdiff, Finset.mem_insert] at hb
          rcases hb.1 with h | h
          · rw [h, hsym]
            exact hav
          · by_cases hbT : b ∈ T'
            · have hbv : E v b = !pol :=
                b_bne _ _ (fun hh => hb.2 (Finset.mem_filter.mpr ⟨hbT, hh⟩))
              by_contra hab
              have hab' : E a b = !pol := b_bne _ _ hab
              exact b_free_pol hsym hfree pol a b v c1
                (Finset.mem_insert_of_mem (hT'S haT)) (Finset.mem_insert_of_mem h) hvI
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hc1U).1)
                hab' (by rw [hsym]; exact hbv) hc1' (by rw [hsym]; exact hav)
                (hcross a haT c1 hc1U) (hcross b hbT c1 hc1U)
            · exact hcross a haT b (Finset.mem_sdiff.mpr ⟨h, hbT⟩)
      · have hwU : w ∈ S' \ T' := Finset.mem_sdiff.mpr ⟨hwS, hwT⟩
        refine ⟨pol, (S' \ T').filter (fun b => E v b = pol),
          ⟨w, Finset.mem_filter.mpr ⟨hwU, hw'⟩⟩, ?_, ⟨v, ?_⟩, ?_⟩
        · intro a ha
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
        · rw [Finset.mem_sdiff]
          exact ⟨hvI, fun h => hv (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1⟩
        · intro a ha b hb
          obtain ⟨haU, hav⟩ := Finset.mem_filter.mp ha
          rw [Finset.mem_sdiff, Finset.mem_insert] at hb
          rcases hb.1 with h | h
          · rw [h, hsym]
            exact hav
          · by_cases hbT : b ∈ T'
            · rw [hsym]
              exact hcross b hbT a haU
            · have hbU : b ∈ S' \ T' := Finset.mem_sdiff.mpr ⟨h, hbT⟩
              have hbv : E v b = !pol :=
                b_bne _ _ (fun hh => hb.2 (Finset.mem_filter.mpr ⟨hbU, hh⟩))
              by_contra hab
              have hab' : E a b = !pol := b_bne _ _ hab
              exact b_free_pol hsym hfree pol a b v a1
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp haU).1)
                (Finset.mem_insert_of_mem h) hvI
                (Finset.mem_insert_of_mem (hT'S ha1T))
                hab' (by rw [hsym]; exact hbv) ha1' (by rw [hsym]; exact hav)
                (by rw [hsym]; exact hcross a1 ha1T a haU)
                (by rw [hsym]; exact hcross a1 ha1T b hbU)

theorem b_val3 (n : ℕ) (G2 : List Gate) (opB opA : GateOp) (rT rU : ℕ)
    (ψT ψU : Fin n → Fin n → Bool) (hrT : rT < n + b_h n + G2.length)
    (hrU : rU < n + b_h n + G2.length) (x : Fin n → Bool) (i j : Fin n) :
    b_v (G2 ++ [b_g opB rT (b_q n ψT)] ++ [b_g opB rU (b_q n ψU)] ++
        [b_g opA (n + b_h n + G2.length) (n + b_h n + G2.length + 1)]) (b_inp n x i j)
      (n + b_h n + G2.length + 2) =
    opA.eval [opB.eval [b_v G2 (b_inp n x i j) rT, ψT i j],
      opB.eval [b_v G2 (b_inp n x i j) rU, ψU i j]] := by
  simp (disch := first
    | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    | omega) only [b_new, b_old, b_vquery]

theorem b_val5 (n : ℕ) (G2 : List Gate) (rS a : ℕ)
    (ψs ψu ψv : Fin n → Fin n → Bool) (hrS : rS < n + b_h n + G2.length)
    (ha : a < n + b_h n + G2.length) (x : Fin n → Bool) (i j : Fin n) :
    b_v (G2 ++ [b_g GateOp.and rS (b_q n ψs)] ++
        [b_g GateOp.or (n + b_h n + G2.length) (b_q n ψu)] ++
        [b_g GateOp.and a (n + b_h n + G2.length + 1)] ++
        [b_g GateOp.and (n + b_h n + G2.length) (b_q n ψv)] ++
        [b_g GateOp.or (n + b_h n + G2.length + 2) (n + b_h n + G2.length + 3)])
      (b_inp n x i j) (n + b_h n + G2.length + 4) =
    GateOp.or.eval [GateOp.and.eval [b_v G2 (b_inp n x i j) a,
        GateOp.or.eval [GateOp.and.eval [b_v G2 (b_inp n x i j) rS, ψs i j], ψu i j]],
      GateOp.and.eval [GateOp.and.eval [b_v G2 (b_inp n x i j) rS, ψs i j], ψv i j]] := by
  simp (disch := first
    | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    | omega) only [b_new, b_old, b_vquery]

def b_sel {n : ℕ} (S : Finset (Fin n)) (pol : Bool) : Fin n → Fin n → Bool :=
  fun i j => (pol != (decide (i ∈ S) || decide (j ∈ S)))

def b_spec (n : ℕ) (E : Fin n → Fin n → Bool) (L : List Gate) (r : ℕ)
    (S : Finset (Fin n)) : Prop :=
  ∀ (x : Fin n → Bool) (i j : Fin n), (decide (i ∈ S) || decide (j ∈ S)) = true →
    b_v L (b_inp n x i j) r = b_val (decide (i ∈ S)) (decide (j ∈ S)) (x i) (x j) (E i j)

theorem b_build (n : ℕ) (E : Fin n → Fin n → Bool) (hirr : ∀ i, E i i = false)
    (hsym : ∀ i j, E i j = E j i) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → S.Nonempty → b_free E S →
    ∀ G : List Gate, b_wf (n + b_h n) G →
    ∃ (L' : List Gate) (r : ℕ), b_wf (n + b_h n) (G ++ L') ∧
      n + b_h n + G.length ≤ r ∧ r < n + b_h n + (G ++ L').length ∧
      b_pc L' r = 0 ∧
      (∀ u : Fin n, b_pc L' u.val ≤ if u ∈ S then 1 else 0) ∧
      (∀ w, n + b_h n ≤ w → w < n + b_h n + G.length → b_pc L' w = 0) ∧
      (∀ w, n + b_h n ≤ w → b_pc L' w ≤ 1) ∧
      b_spec n E (G ++ L') r S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hne hfree G hG
    by_cases h1 : S.card = 1
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have hu := u.isLt
      have hq1 := b_q_lt n (b_sel ({u} : Finset (Fin n)) false)
      have hq2 := b_q_ge n (b_sel ({u} : Finset (Fin n)) false)
      refine ⟨[b_g GateOp.and u.val (b_q n (b_sel {u} false))], n + b_h n + G.length,
        b_wf_snoc _ G _ _ _ hG (Or.inl rfl) (by omega) (by omega), le_refl _,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]
        omega
      · rw [b_pc_one]
        have d1 := b_d_spec u.val (n + b_h n + G.length)
        have d2 := b_d_spec (b_q n (b_sel ({u} : Finset (Fin n)) false)) (n + b_h n + G.length)
        omega
      · intro u'
        rw [b_pc_one]
        have d1 := b_d_spec u.val u'.val
        have d2 := b_d_spec (b_q n (b_sel ({u} : Finset (Fin n)) false)) u'.val
        have hu' := u'.isLt
        by_cases huu : u' = u
        · rw [if_pos (Finset.mem_singleton.mpr huu)]
          omega
        · rw [if_neg (fun h => huu (Finset.mem_singleton.mp h))]
          have hne' : u.val ≠ u'.val := fun h => huu (Fin.ext h.symm)
          omega
      · intro w hw1 hw2
        rw [b_pc_one]
        have d1 := b_d_spec u.val w
        have d2 := b_d_spec (b_q n (b_sel ({u} : Finset (Fin n)) false)) w
        omega
      · intro w hw1
        rw [b_pc_one]
        have d1 := b_d_spec u.val w
        have d2 := b_d_spec (b_q n (b_sel ({u} : Finset (Fin n)) false)) w
        omega
      · intro x i j hit
        rw [b_new n G _ _ _ x i j _ rfl, b_vdata, b_vquery]
        simp only [b_sel, Finset.mem_singleton] at hit ⊢
        by_cases hi : i = u
        · by_cases hj : j = u
          · subst hi
            subst hj
            simp [b_val, GateOp.eval, hirr]
          · subst hi
            simp [b_val, GateOp.eval, hj]
        · have hj : j = u := by simpa [hi] using hit
          subst hj
          simp [b_val, GateOp.eval, hi]
    · have h2 : 2 ≤ S.card := by
        have hpos := Finset.card_pos.mpr hne
        omega
      obtain ⟨pol, T, hTne, hTS, hUne, hcross⟩ := b_split E hsym S h2 hfree
      have hcards := Finset.card_sdiff_add_card_eq_card hTS
      have hTpos := Finset.card_pos.mpr hTne
      have hUpos := Finset.card_pos.mpr hUne
      obtain ⟨L1, rT, hwf1, hrT1, hrT2, hrT0, hdT, hoT, hgT, hspT⟩ :=
        ih T.card (by omega) T rfl hTne (b_free_mono hfree hTS) G hG
      obtain ⟨L2, rU, hwf2, hrU1, hrU2, hrU0, hdU, hoU, hgU, hspU⟩ :=
        ih (S \ T).card (by omega) (S \ T) rfl hUne (b_free_mono hfree Finset.sdiff_subset)
          (G ++ L1) hwf1
      have hqT1 := b_q_lt n (b_sel T pol)
      have hqT2 := b_q_ge n (b_sel T pol)
      have hqU1 := b_q_lt n (b_sel (S \ T) pol)
      have hqU2 := b_q_ge n (b_sel (S \ T) pol)
      have hopB : b_opB pol = GateOp.and ∨ b_opB pol = GateOp.or := by
        cases pol <;> simp [b_opB]
      have hopA : b_opA pol = GateOp.and ∨ b_opA pol = GateOp.or := by
        cases pol <;> simp [b_opA]
      have hlen1 : (G ++ L1).length = G.length + L1.length := List.length_append
      have hlen2 : (G ++ L1 ++ L2).length = G.length + L1.length + L2.length := by
        rw [List.length_append, List.length_append]
      have hl3 : ∀ g : Gate, (G ++ L1 ++ L2 ++ [g]).length =
          G.length + L1.length + L2.length + 1 := by
        intro g
        rw [List.length_append, hlen2, List.length_singleton]
      have hl4 : ∀ g g' : Gate, (G ++ L1 ++ L2 ++ [g] ++ [g']).length =
          G.length + L1.length + L2.length + 2 := by
        intro g g'
        rw [List.length_append, hl3, List.length_singleton]
      have hl5 : ∀ g g' g'' : Gate, (G ++ L1 ++ L2 ++ [g] ++ [g'] ++ [g'']).length =
          G.length + L1.length + L2.length + 3 := by
        intro g g' g''
        rw [List.length_append, hl4, List.length_singleton]
      have hbig1 := b_pc_big _ _ hwf1
      have hbig2 := b_pc_big _ _ hwf2
      have hz1 : ∀ w, n + b_h n + (G.length + L1.length) ≤ w → b_pc L1 w = 0 := by
        intro w hw
        have h := hbig1 w (by rw [hlen1]; omega)
        rw [b_pc_append] at h
        omega
      have hz2 : ∀ w, n + b_h n + (G.length + L1.length + L2.length) ≤ w →
          b_pc L1 w = 0 ∧ b_pc L2 w = 0 := by
        intro w hw
        have h := hbig2 w (by rw [hlen2]; omega)
        rw [b_pc_append, b_pc_append] at h
        omega
      rw [hlen1] at hrT2 hrU1
      rw [hlen2] at hrU2
      have hoU' : ∀ w, n + b_h n ≤ w → w < n + b_h n + (G.length + L1.length) →
          b_pc L2 w = 0 := by
        intro w hw1 hw2
        exact hoU w hw1 (by rw [hlen1]; omega)
      have hassoc : ∀ g g' g'' : Gate, G ++ (L1 ++ L2 ++ [g] ++ [g'] ++ [g'']) =
          G ++ L1 ++ L2 ++ [g] ++ [g'] ++ [g''] := by
        intro g g' g''
        simp only [List.append_assoc]
      have hpc : ∀ w, b_pc (L1 ++ L2 ++ [b_g (b_opB pol) rT (b_q n (b_sel T pol))] ++
            [b_g (b_opB pol) rU (b_q n (b_sel (S \ T) pol))] ++
            [b_g (b_opA pol) (n + b_h n + (G ++ L1 ++ L2).length)
              (n + b_h n + (G ++ L1 ++ L2).length + 1)]) w =
          b_pc L1 w + b_pc L2 w + (b_d rT w + b_d (b_q n (b_sel T pol)) w) +
            (b_d rU w + b_d (b_q n (b_sel (S \ T) pol)) w) +
            (b_d (n + b_h n + (G ++ L1 ++ L2).length) w +
              b_d (n + b_h n + (G ++ L1 ++ L2).length + 1) w) := by
        intro w
        simp only [b_pc_append, b_pc_one]
      refine ⟨L1 ++ L2 ++ [b_g (b_opB pol) rT (b_q n (b_sel T pol))] ++
          [b_g (b_opB pol) rU (b_q n (b_sel (S \ T) pol))] ++
          [b_g (b_opA pol) (n + b_h n + (G ++ L1 ++ L2).length)
            (n + b_h n + (G ++ L1 ++ L2).length + 1)],
        n + b_h n + (G ++ L1 ++ L2).length + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hassoc]
        refine b_wf_snoc _ _ _ _ _ (b_wf_snoc _ _ _ _ _ (b_wf_snoc _ _ _ _ _ hwf2 hopB
          (by omega) (by omega)) hopB (by rw [hl3]; omega) (by rw [hl3]; omega)) hopA
          (by rw [hl4]; omega) (by rw [hl4]; omega)
      · omega
      · rw [hassoc, hl5]
        omega
      · rw [hpc]
        have z1 := hz2 (n + b_h n + (G ++ L1 ++ L2).length + 2) (by omega)
        have d1 := b_d_spec rT (n + b_h n + (G ++ L1 ++ L2).length + 2)
        have d2 := b_d_spec (b_q n (b_sel T pol)) (n + b_h n + (G ++ L1 ++ L2).length + 2)
        have d3 := b_d_spec rU (n + b_h n + (G ++ L1 ++ L2).length + 2)
        have d4 := b_d_spec (b_q n (b_sel (S \ T) pol))
          (n + b_h n + (G ++ L1 ++ L2).length + 2)
        have d5 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length)
          (n + b_h n + (G ++ L1 ++ L2).length + 2)
        have d6 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length + 1)
          (n + b_h n + (G ++ L1 ++ L2).length + 2)
        omega
      · intro u
        rw [hpc]
        have a1 := hdT u
        have a2 := hdU u
        have hu := u.isLt
        have d1 := b_d_spec rT u.val
        have d2 := b_d_spec (b_q n (b_sel T pol)) u.val
        have d3 := b_d_spec rU u.val
        have d4 := b_d_spec (b_q n (b_sel (S \ T) pol)) u.val
        have d5 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length) u.val
        have d6 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length + 1) u.val
        by_cases huT : u ∈ T
        · have huS : u ∈ S := hTS huT
          have huU : u ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 huT
          rw [if_pos huT] at a1
          rw [if_neg huU] at a2
          rw [if_pos huS]
          omega
        · by_cases huS : u ∈ S
          · have huU : u ∈ S \ T := Finset.mem_sdiff.mpr ⟨huS, huT⟩
            rw [if_neg huT] at a1
            rw [if_pos huU] at a2
            rw [if_pos huS]
            omega
          · have huU : u ∉ S \ T := fun h => huS (Finset.mem_sdiff.mp h).1
            rw [if_neg huT] at a1
            rw [if_neg huU] at a2
            rw [if_neg huS]
            omega
      · intro w hw1 hw2
        rw [hpc]
        have a1 := hoT w hw1 hw2
        have a2 := hoU' w hw1 (by omega)
        have d1 := b_d_spec rT w
        have d2 := b_d_spec (b_q n (b_sel T pol)) w
        have d3 := b_d_spec rU w
        have d4 := b_d_spec (b_q n (b_sel (S \ T) pol)) w
        have d5 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length) w
        have d6 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length + 1) w
        omega
      · intro w hw
        rw [hpc]
        have a1 := hoT w hw
        have a2 := hoU' w hw
        have a3 := hgT w hw
        have a4 := hgU w hw
        have a5 := hz1 w
        have a6 := hz2 w
        have a7 : w = rT → b_pc L1 w = 0 := by
          intro h
          rw [h]
          exact hrT0
        have a8 : w = rU → b_pc L2 w = 0 := by
          intro h
          rw [h]
          exact hrU0
        have d1 := b_d_spec rT w
        have d2 := b_d_spec (b_q n (b_sel T pol)) w
        have d3 := b_d_spec rU w
        have d4 := b_d_spec (b_q n (b_sel (S \ T) pol)) w
        have d5 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length) w
        have d6 := b_d_spec (n + b_h n + (G ++ L1 ++ L2).length + 1) w
        omega
      · intro x i j hit
        rw [hassoc, b_val3 n (G ++ L1 ++ L2) (b_opB pol) (b_opA pol) rT rU (b_sel T pol)
          (b_sel (S \ T) pol) (by omega) (by omega) x i j]
        rw [b_old n (G ++ L1) L2 x i j rT (by rw [hlen1]; omega)]
        have eS : ∀ a : Fin n, decide (a ∈ S) = (decide (a ∈ T) || decide (a ∈ S \ T)) := by
          intro a
          by_cases haT : a ∈ T
          · simp [haT, hTS haT]
          · by_cases haS : a ∈ S <;> simp [haT, haS, Finset.mem_sdiff]
        rw [eS i, eS j] at hit ⊢
        simp only [b_sel]
        refine b_mv pol _ _ _ _ _ _ _ _ _ (hspT x i j) (hspU x i j) ?_ ?_ ?_ ?_ hit
        · by_cases haT : i ∈ T <;> simp [haT, Finset.mem_sdiff]
        · by_cases haT : j ∈ T <;> simp [haT, Finset.mem_sdiff]
        · intro hh
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
          exact hcross i hh.1 j hh.2
        · intro hh
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
          rw [hsym]
          exact hcross j hh.2 i hh.1

def b_hit {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin n → Bool :=
  fun i j => (decide (i ∈ S) || decide (j ∈ S))

def b_qu {n : ℕ} (E : Fin n → Fin n → Bool) (W S : Finset (Fin n)) : Fin n → Fin n → Bool :=
  fun i j => if (decide (i ∈ S) || decide (j ∈ S)) then
    (if (decide (i ∈ W) || decide (j ∈ W)) then !E i j else false) else true

def b_qv {n : ℕ} (E : Fin n → Fin n → Bool) (W S : Finset (Fin n)) : Fin n → Fin n → Bool :=
  fun i j => if (decide (i ∈ S) || decide (j ∈ S)) then
    (if (decide (i ∈ W) || decide (j ∈ W)) then !E i j else true) else false

theorem b_chain (n : ℕ) (E : Fin n → Fin n → Bool) (hirr : ∀ i, E i i = false)
    (hsym : ∀ i j, E i j = E j i) (f : ℕ) (c : Fin n → Fin (f+1))
    (hfree : ∀ t, b_free E (Finset.univ.filter (fun v => c v = t))) :
    ∀ K : Finset (Fin (f+1)), (Finset.univ.filter (fun v => c v ∈ K)).Nonempty →
    ∃ (L : List Gate) (r : ℕ), b_wf (n + b_h n) L ∧ n + b_h n ≤ r ∧
      r < n + b_h n + L.length ∧ b_pc L r = 0 ∧
      (∀ u : Fin n, b_pc L u.val ≤ if c u ∈ K then 1 else 0) ∧
      ((Finset.range L.length).filter (fun j => 2 ≤ b_pc L (n + b_h n + j))).card + 1 ≤ K.card ∧
      b_spec n E L r (Finset.univ.filter (fun v => c v ∈ K)) := by
  intro K
  refine Finset.induction_on K ?_ ?_
  · intro hne
    obtain ⟨a, ha⟩ := hne
    simp at ha
  · intro t K' ht ih hne
    obtain ⟨W', hW'⟩ : ∃ W' : Finset (Fin n), W' = Finset.univ.filter (fun v => c v ∈ K') :=
      ⟨_, rfl⟩
    obtain ⟨St, hSt⟩ : ∃ St : Finset (Fin n), St = Finset.univ.filter (fun v => c v = t) :=
      ⟨_, rfl⟩
    obtain ⟨W, hWd⟩ : ∃ W : Finset (Fin n),
        W = Finset.univ.filter (fun v => c v ∈ insert t K') := ⟨_, rfl⟩
    rw [← hW'] at ih
    rw [← hWd] at hne ⊢
    have hmW' : ∀ v, v ∈ W' ↔ c v ∈ K' := by
      intro v
      rw [hW', Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ v, h⟩⟩
    have hmS : ∀ v, v ∈ St ↔ c v = t := by
      intro v
      rw [hSt, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ v, h⟩⟩
    have hmW : ∀ v, v ∈ W ↔ (v ∈ W' ∨ v ∈ St) := by
      intro v
      rw [hWd, hmW', hmS, Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro h
        exact h.2.symm
      · intro h
        exact ⟨Finset.mem_univ v, h.symm⟩
    have hdisj : ∀ v, v ∈ W' → v ∈ St → False := by
      intro v h1 h2
      rw [hmW'] at h1
      rw [hmS] at h2
      exact ht (h2 ▸ h1)
    have hfS : b_free E St := by
      rw [hSt]
      exact hfree t
    have hcardK : (insert t K').card = K'.card + 1 := Finset.card_insert_of_notMem ht
    by_cases hWne : W'.Nonempty
    · obtain ⟨L1, a, hwf1, ha1, ha2, ha0, hd1, hsh1, hsp1⟩ := ih hWne
      by_cases hSne : St.Nonempty
      · obtain ⟨L2, rS, hwf2, hrS1, hrS2, hrS0, hd2, ho2, hg2, hsp2⟩ :=
          b_build n E hirr hsym _ St rfl hSne hfS L1 hwf1
        have hlen2 : (L1 ++ L2).length = L1.length + L2.length := List.length_append
        have hl3 : ∀ g : Gate, (L1 ++ L2 ++ [g]).length = L1.length + L2.length + 1 := by
          intro g
          rw [List.length_append, hlen2, List.length_singleton]
        have hl4 : ∀ g g' : Gate, (L1 ++ L2 ++ [g] ++ [g']).length =
            L1.length + L2.length + 2 := by
          intro g g'
          rw [List.length_append, hl3, List.length_singleton]
        have hl5 : ∀ g g' g'' : Gate, (L1 ++ L2 ++ [g] ++ [g'] ++ [g'']).length =
            L1.length + L2.length + 3 := by
          intro g g' g''
          rw [List.length_append, hl4, List.length_singleton]
        have hl6 : ∀ g g' g'' g3 : Gate, (L1 ++ L2 ++ [g] ++ [g'] ++ [g''] ++ [g3]).length =
            L1.length + L2.length + 4 := by
          intro g g' g'' g3
          rw [List.length_append, hl5, List.length_singleton]
        have hl7 : ∀ g g' g'' g3 g4 : Gate,
            (L1 ++ L2 ++ [g] ++ [g'] ++ [g''] ++ [g3] ++ [g4]).length =
            L1.length + L2.length + 5 := by
          intro g g' g'' g3 g4
          rw [List.length_append, hl6, List.length_singleton]
        have hbig1 := b_pc_big _ _ hwf1
        have hbig2 := b_pc_big _ _ hwf2
        have hz2 : ∀ w, n + b_h n + (L1.length + L2.length) ≤ w →
            b_pc L1 w = 0 ∧ b_pc L2 w = 0 := by
          intro w hw
          have h := hbig2 w (by rw [hlen2]; omega)
          rw [b_pc_append] at h
          omega
        rw [hlen2] at hrS2
        have hqs1 := b_q_lt n (b_hit St)
        have hqs2 := b_q_ge n (b_hit St)
        have hqu1 := b_q_lt n (b_qu E W' St)
        have hqu2 := b_q_ge n (b_qu E W' St)
        have hqv1 := b_q_lt n (b_qv E W' St)
        have hqv2 := b_q_ge n (b_qv E W' St)
        have hpc : ∀ w, b_pc (L1 ++ L2 ++ [b_g GateOp.and rS (b_q n (b_hit St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length) (b_q n (b_qu E W' St))] ++
              [b_g GateOp.and a (n + b_h n + (L1 ++ L2).length + 1)] ++
              [b_g GateOp.and (n + b_h n + (L1 ++ L2).length) (b_q n (b_qv E W' St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length + 2)
                (n + b_h n + (L1 ++ L2).length + 3)]) w =
            b_pc L1 w + b_pc L2 w + (b_d rS w + b_d (b_q n (b_hit St)) w) +
              (b_d (n + b_h n + (L1 ++ L2).length) w + b_d (b_q n (b_qu E W' St)) w) +
              (b_d a w + b_d (n + b_h n + (L1 ++ L2).length + 1) w) +
              (b_d (n + b_h n + (L1 ++ L2).length) w + b_d (b_q n (b_qv E W' St)) w) +
              (b_d (n + b_h n + (L1 ++ L2).length + 2) w +
                b_d (n + b_h n + (L1 ++ L2).length + 3) w) := by
          intro w
          simp only [b_pc_append, b_pc_one]
        refine ⟨L1 ++ L2 ++ [b_g GateOp.and rS (b_q n (b_hit St))] ++
            [b_g GateOp.or (n + b_h n + (L1 ++ L2).length) (b_q n (b_qu E W' St))] ++
            [b_g GateOp.and a (n + b_h n + (L1 ++ L2).length + 1)] ++
            [b_g GateOp.and (n + b_h n + (L1 ++ L2).length) (b_q n (b_qv E W' St))] ++
            [b_g GateOp.or (n + b_h n + (L1 ++ L2).length + 2)
              (n + b_h n + (L1 ++ L2).length + 3)],
          n + b_h n + (L1 ++ L2).length + 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine b_wf_snoc _ _ _ _ _ (b_wf_snoc _ _ _ _ _ (b_wf_snoc _ _ _ _ _
            (b_wf_snoc _ _ _ _ _ (b_wf_snoc _ _ _ _ _ hwf2 (Or.inl rfl) (by omega) (by omega))
              (Or.inr rfl) (by rw [hl3]; omega) (by rw [hl3]; omega))
            (Or.inl rfl) (by rw [hl4]; omega) (by rw [hl4]; omega))
            (Or.inl rfl) (by rw [hl5]; omega) (by rw [hl5]; omega))
            (Or.inr rfl) (by rw [hl6]; omega) (by rw [hl6]; omega)
        · omega
        · rw [hl7]
          omega
        · rw [hpc]
          have z1 := hz2 (n + b_h n + (L1 ++ L2).length + 4) (by omega)
          have d1 := b_d_spec rS (n + b_h n + (L1 ++ L2).length + 4)
          have d2 := b_d_spec (b_q n (b_hit St)) (n + b_h n + (L1 ++ L2).length + 4)
          have d3 := b_d_spec (n + b_h n + (L1 ++ L2).length)
            (n + b_h n + (L1 ++ L2).length + 4)
          have d4 := b_d_spec (b_q n (b_qu E W' St)) (n + b_h n + (L1 ++ L2).length + 4)
          have d5 := b_d_spec a (n + b_h n + (L1 ++ L2).length + 4)
          have d6 := b_d_spec (n + b_h n + (L1 ++ L2).length + 1)
            (n + b_h n + (L1 ++ L2).length + 4)
          have d7 := b_d_spec (b_q n (b_qv E W' St)) (n + b_h n + (L1 ++ L2).length + 4)
          have d8 := b_d_spec (n + b_h n + (L1 ++ L2).length + 2)
            (n + b_h n + (L1 ++ L2).length + 4)
          have d9 := b_d_spec (n + b_h n + (L1 ++ L2).length + 3)
            (n + b_h n + (L1 ++ L2).length + 4)
          omega
        · intro u
          rw [hpc]
          have a1 := hd1 u
          have a2 := hd2 u
          have hu := u.isLt
          have d1 := b_d_spec rS u.val
          have d2 := b_d_spec (b_q n (b_hit St)) u.val
          have d3 := b_d_spec (n + b_h n + (L1 ++ L2).length) u.val
          have d4 := b_d_spec (b_q n (b_qu E W' St)) u.val
          have d5 := b_d_spec a u.val
          have d6 := b_d_spec (n + b_h n + (L1 ++ L2).length + 1) u.val
          have d7 := b_d_spec (b_q n (b_qv E W' St)) u.val
          have d8 := b_d_spec (n + b_h n + (L1 ++ L2).length + 2) u.val
          have d9 := b_d_spec (n + b_h n + (L1 ++ L2).length + 3) u.val
          by_cases hut : c u = t
          · have h1 : c u ∉ K' := fun h => ht (hut ▸ h)
            rw [if_neg h1] at a1
            rw [if_pos ((hmS u).mpr hut)] at a2
            rw [if_pos (by rw [hut]; exact Finset.mem_insert_self t K')]
            omega
          · rw [if_neg (fun h => hut ((hmS u).mp h))] at a2
            by_cases huK : c u ∈ K'
            · rw [if_pos huK] at a1
              rw [if_pos (Finset.mem_insert_of_mem huK)]
              omega
            · rw [if_neg huK] at a1
              omega
        · have hsub : (Finset.range (L1 ++ L2 ++ [b_g GateOp.and rS (b_q n (b_hit St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length) (b_q n (b_qu E W' St))] ++
              [b_g GateOp.and a (n + b_h n + (L1 ++ L2).length + 1)] ++
              [b_g GateOp.and (n + b_h n + (L1 ++ L2).length) (b_q n (b_qv E W' St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length + 2)
                (n + b_h n + (L1 ++ L2).length + 3)]).length).filter
              (fun j => 2 ≤ b_pc (L1 ++ L2 ++ [b_g GateOp.and rS (b_q n (b_hit St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length) (b_q n (b_qu E W' St))] ++
              [b_g GateOp.and a (n + b_h n + (L1 ++ L2).length + 1)] ++
              [b_g GateOp.and (n + b_h n + (L1 ++ L2).length) (b_q n (b_qv E W' St))] ++
              [b_g GateOp.or (n + b_h n + (L1 ++ L2).length + 2)
                (n + b_h n + (L1 ++ L2).length + 3)]) (n + b_h n + j)) ⊆
              insert (L1 ++ L2).length ((Finset.range L1.length).filter
                (fun j => 2 ≤ b_pc L1 (n + b_h n + j))) := by
            intro j hj
            rw [Finset.mem_filter, Finset.mem_range] at hj
            rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
            obtain ⟨hj1, hj2⟩ := hj
            rw [hl7] at hj1
            rw [hpc] at hj2
            have b1 := hbig1 (n + b_h n + j)
            have b2 := hz2 (n + b_h n + j)
            have b3 := ho2 (n + b_h n + j) (by omega)
            have b4 := hg2 (n + b_h n + j) (by omega)
            have b5 : n + b_h n + j = a → b_pc L1 (n + b_h n + j) = 0 := by
              intro h
              rw [h]
              exact ha0
            have b6 : n + b_h n + j = rS → b_pc L2 (n + b_h n + j) = 0 := by
              intro h
              rw [h]
              exact hrS0
            have d1 := b_d_spec rS (n + b_h n + j)
            have d2 := b_d_spec (b_q n (b_hit St)) (n + b_h n + j)
            have d3 := b_d_spec (n + b_h n + (L1 ++ L2).length) (n + b_h n + j)
            have d4 := b_d_spec (b_q n (b_qu E W' St)) (n + b_h n + j)
            have d5 := b_d_spec a (n + b_h n + j)
            have d6 := b_d_spec (n + b_h n + (L1 ++ L2).length + 1) (n + b_h n + j)
            have d7 := b_d_spec (b_q n (b_qv E W' St)) (n + b_h n + j)
            have d8 := b_d_spec (n + b_h n + (L1 ++ L2).length + 2) (n + b_h n + j)
            have d9 := b_d_spec (n + b_h n + (L1 ++ L2).length + 3) (n + b_h n + j)
            omega
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le (L1 ++ L2).length
            ((Finset.range L1.length).filter (fun j => 2 ≤ b_pc L1 (n + b_h n + j)))
          rw [hcardK]
          omega
        · intro x i j hit
          rw [b_val5 n (L1 ++ L2) rS a (b_hit St) (b_qu E W' St) (b_qv E W' St)
            (by omega) (by omega) x i j]
          rw [b_old n L1 L2 x i j a (by omega)]
          have eW : ∀ v : Fin n, decide (v ∈ W) = (decide (v ∈ W') || decide (v ∈ St)) := by
            intro v
            by_cases h1 : v ∈ W' <;> by_cases h2 : v ∈ St <;> simp [hmW, h1, h2]
          have hdb : ∀ v : Fin n, (decide (v ∈ W') && decide (v ∈ St)) = false := by
            intro v
            by_cases h1 : v ∈ W'
            · have h2 : v ∉ St := fun h => hdisj v h1 h
              simp [h1, h2]
            · simp [h1]
          rw [eW i, eW j] at hit ⊢
          simp only [b_hit, b_qu, b_qv]
          exact b_cv _ _ _ _ _ _ _ _ _ (hsp1 x i j) (hsp2 x i j) (hdb i) (hdb j) hit
      · have hWeq : W = W' := by
          ext v
          rw [hmW]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd ⟨v, h⟩ hSne
          · exact Or.inl
        refine ⟨L1, a, hwf1, ha1, ha2, ha0, ?_, ?_, ?_⟩
        · intro u
          have h := hd1 u
          by_cases hu : c u ∈ K'
          · rw [if_pos hu] at h
            rw [if_pos (Finset.mem_insert_of_mem hu)]
            exact h
          · rw [if_neg hu] at h
            exact le_trans h (Nat.zero_le _)
        · rw [hcardK]
          omega
        · rw [hWeq]
          exact hsp1
    · have hSne : St.Nonempty := by
        obtain ⟨v, hv⟩ := hne
        rcases (hmW v).mp hv with h | h
        · exact absurd ⟨v, h⟩ hWne
        · exact ⟨v, h⟩
      have hWeq : W = St := by
        ext v
        rw [hmW]
        constructor
        · rintro (h | h)
          · exact absurd ⟨v, h⟩ hWne
          · exact h
        · exact Or.inr
      obtain ⟨L, r, hwf, hr1, hr2, hr0, hd, ho, hg, hsp⟩ :=
        b_build n E hirr hsym _ St rfl hSne hfS [] (b_wf_nil _)
      rw [List.nil_append] at hwf hr2 hsp
      rw [List.length_nil] at hr1
      refine ⟨L, r, hwf, by omega, hr2, hr0, ?_, ?_, ?_⟩
      · intro u
        have h := hd u
        by_cases hu : c u = t
        · rw [if_pos (by rw [hu]; exact Finset.mem_insert_self t K')]
          rw [if_pos ((hmS u).mpr hu)] at h
          exact h
        · rw [if_neg (fun hh => hu ((hmS u).mp hh))] at h
          exact le_trans h (Nat.zero_le _)
      · have hempty : (Finset.range L.length).filter
            (fun j => 2 ≤ b_pc L (n + b_h n + j)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ h2
          have h3 := hg (n + b_h n + j) (by omega)
          omega
        rw [hempty, Finset.card_empty, hcardK]
        omega
      · rw [hWeq]
        exact hsp

theorem bwd (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Bool) (hirr : ∀ i, E i i = false)
    (hsym : ∀ i j, E i j = E j i) (f : ℕ) (c : Fin n → Fin (f+1))
    (hc : ¬ ∃ i j u v : Fin n, [i,j,u,v].Nodup ∧ c i = c j ∧ c j = c u ∧ c u = c v ∧
      E i j = true ∧ E j u = true ∧ E u v = true ∧
      E i u = false ∧ E i v = false ∧ E j v = false) :
    ∃ h : ℕ, ∃ A : Fin n → (Fin n → Bool) → Bool, ∃ B : Fin h → Fin n → Fin n → Bool,
      ∃ C : Circuit,
      PEqualNP.TopForm.IsAO2 (n+h) C ∧ C.output < n+h+C.size ∧
      (∀ i : Fin n, (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count i.val ≤ 1) ∧
      ((Finset.range C.size).filter (fun j => 2 ≤
        (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n+h+j))).card ≤ f ∧
      ∀ x : Fin n → Bool, ∀ i j : Fin n,
        C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
          (if E i j then (x i && x j) else (x i || x j)) := by
  have hfree : ∀ t, b_free E (Finset.univ.filter (fun v => c v = t)) := by
    intro t i j u v hi hj hu hv h1 h2 h3 h4 h5 h6
    have ci := (Finset.mem_filter.mp hi).2
    have cj := (Finset.mem_filter.mp hj).2
    have cu := (Finset.mem_filter.mp hu).2
    have cv := (Finset.mem_filter.mp hv).2
    have hij : i ≠ j := by
      intro h
      rw [← h, hirr] at h1
      exact Bool.false_ne_true h1
    have hiu : i ≠ u := by
      intro h
      rw [h] at h5
      rw [h5] at h3
      exact Bool.false_ne_true h3
    have hiv : i ≠ v := by
      intro h
      rw [← h, hsym u i, h4] at h3
      exact Bool.false_ne_true h3
    have hju : j ≠ u := by
      intro h
      rw [← h, hirr] at h2
      exact Bool.false_ne_true h2
    have hjv : j ≠ v := by
      intro h
      rw [← h, h1] at h5
      exact Bool.false_ne_true h5.symm
    have huv : u ≠ v := by
      intro h
      rw [← h, hirr] at h3
      exact Bool.false_ne_true h3
    exact hc ⟨i, j, u, v, by simp [hij, hiu, hiv, hju, hjv, huv],
      by rw [ci, cj], by rw [cj, cu], by rw [cu, cv], h1, h2, h3, h4, h5, h6⟩
  obtain ⟨L, r, hwf, hr1, hr2, hr0, hdata, hshare, hspec⟩ :=
    b_chain n E hirr hsym f c hfree Finset.univ
      ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  refine ⟨b_h n, fun u x => x u,
    fun v => (Fintype.equivFin (Fin n → Fin n → Bool)).symm v, ⟨L, r⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      exact (hwf j hj).1
    · intro j hj i hi
      have hj' : j < L.length := hj
      have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨L, r⟩ j = L[j] := by
        unfold PEqualNP.MetaComplexity.NestedCover.gateAt
        exact List.getD_eq_getElem _ _ hj'
      rw [e] at hi
      obtain ⟨-, a, b, hin, ha, hb⟩ := hwf j hj'
      rw [hin] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h
      · rw [h]
        exact ha
      · rw [h]
        exact hb
    · intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      obtain ⟨-, a, b, hin, -, -⟩ := hwf j hj
      rw [hin]
      rfl
  · exact hr2
  · intro i
    show ((L.flatMap (fun g => g.inputs)) ++ [r]).count i.val ≤ 1
    rw [List.count_append]
    have h := hdata i
    rw [if_pos (Finset.mem_univ _)] at h
    have e : ([r] : List ℕ).count i.val = 0 := by
      rw [List.count_eq_zero, List.mem_singleton]
      have hi := i.isLt
      omega
    have e2 : (L.flatMap (fun g => g.inputs)).count i.val = b_pc L i.val := rfl
    rw [e, e2]
    omega
  · have hsub : (Finset.range L.length).filter (fun j => 2 ≤
        ((L.flatMap (fun g => g.inputs)) ++ [r]).count (n + b_h n + j)) ⊆
        (Finset.range L.length).filter (fun j => 2 ≤ b_pc L (n + b_h n + j)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h2 := hj.2
      rw [List.count_append] at h2
      have e2 : (L.flatMap (fun g => g.inputs)).count (n + b_h n + j) =
          b_pc L (n + b_h n + j) := rfl
      rw [e2] at h2
      by_cases hrj : r = n + b_h n + j
      · rw [← hrj, hr0] at h2
        simp at h2
      · have e : ([r] : List ℕ).count (n + b_h n + j) = 0 := by
          rw [List.count_eq_zero, List.mem_singleton]
          exact fun h => hrj h.symm
        rw [e] at h2
        exact h2
    have h1 := Finset.card_le_card hsub
    have h3 : (Finset.univ : Finset (Fin (f+1))).card = f + 1 := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [h3] at hshare
    show ((Finset.range L.length).filter (fun j => 2 ≤
        ((L.flatMap (fun g => g.inputs)) ++ [r]).count (n + b_h n + j))).card ≤ f
    omega
  · intro x i j
    show b_v L (b_inp n x i j) r = _
    rw [hspec x i j (by simp)]
    simp [b_val]

end PEqualNP.Outside.L_lib_3117

theorem PEqualNP.Outside.L_lib_3117 : (
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Bool,
    (∀ i, E i i = false) → (∀ i j, E i j = E j i) →
    let can := fun (f : ℕ) =>
      ∃ h : ℕ, ∃ A : Fin n → (Fin n → Bool) → Bool,
      ∃ B : Fin h → Fin n → Fin n → Bool, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.TopForm.IsAO2 (n+h) C ∧ C.output < n+h+C.size ∧
        let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
        (∀ i : Fin n, pins.count i.val ≤ 1) ∧
        ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+h+j))).card ≤ f ∧
        ∀ x : Fin n → Bool, ∀ i j : Fin n,
          C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
            (if E i j then (x i && x j) else (x i || x j))
    ∀ f : ℕ, can f ↔ ∃ c : Fin n → Fin (f+1),
      ¬ ∃ i j u v : Fin n, [i,j,u,v].Nodup ∧
        c i = c j ∧ c j = c u ∧ c u = c v ∧
        E i j = true ∧ E j u = true ∧ E u v = true ∧
        E i u = false ∧ E i v = false ∧ E j v = false
  ) := by
  intro n hn E hirr hsym can f
  constructor
  · rintro ⟨h, A, B, C, hAO, hout, hpin, hsh, hev⟩
    exact PEqualNP.Outside.L_lib_3117.fwd n E hirr hsym f h A B C hAO hpin hsh hev
  · rintro ⟨c, hc⟩
    exact PEqualNP.Outside.L_lib_3117.bwd n hn E hirr hsym f c hc
