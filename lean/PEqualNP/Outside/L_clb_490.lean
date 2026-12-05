import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_490

open PEqualNP.BranchingProgram

/-- The successor taken by state `s` on input `x`. -/
def nxt (s : State) (x : List Bool) : Next := if x.getD s.var false then s.hi else s.lo

/-- The states visited by the run of `P` on `x` from `q` with `k` steps of fuel. -/
def vis (P : Program) (x : List Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, q =>
    match P[q]? with
    | none => []
    | some s =>
      match nxt s x with
      | Next.out _ => [q]
      | Next.state q' => q :: vis P x k q'

theorem run_zero (P : Program) (x : List Bool) (q : ℕ) : P.run x 0 q = false := rfl

theorem run_none (P : Program) (x : List Bool) (k q : ℕ) (h : P[q]? = none) :
    P.run x (k + 1) q = false := by
  simp [Program.run, h]

theorem run_out (P : Program) (x : List Bool) (k q : ℕ) (s : State) (b : Bool) (h : P[q]? = some s)
    (hn : nxt s x = Next.out b) : P.run x (k + 1) q = b := by
  simp only [Program.run, h]
  unfold nxt at hn
  rw [hn]

theorem run_state (P : Program) (x : List Bool) (k q : ℕ) (s : State) (q' : ℕ) (h : P[q]? = some s)
    (hn : nxt s x = Next.state q') : P.run x (k + 1) q = P.run x k q' := by
  simp only [Program.run, h]
  unfold nxt at hn
  rw [hn]

theorem vis_none (P : Program) (x : List Bool) (k q : ℕ) (h : P[q]? = none) :
    vis P x (k + 1) q = [] := by
  simp [vis, h]

theorem vis_out (P : Program) (x : List Bool) (k q : ℕ) (s : State) (b : Bool) (h : P[q]? = some s)
    (hn : nxt s x = Next.out b) : vis P x (k + 1) q = [q] := by
  simp only [vis, h, hn]

theorem vis_state (P : Program) (x : List Bool) (k q : ℕ) (s : State) (q' : ℕ) (h : P[q]? = some s)
    (hn : nxt s x = Next.state q') : vis P x (k + 1) q = q :: vis P x k q' := by
  simp only [vis, h, hn]

theorem nxt_cases (s : State) (x : List Bool) : nxt s x = s.lo ∨ nxt s x = s.hi := by
  unfold nxt; split <;> simp

/-- Two inputs that agree on every bit read along the run of the first give the same run. -/
theorem run_agree (P : Program) (x y : List Bool) : ∀ (k q : ℕ),
    (∀ w ∈ vis P x k q, ∀ s : State, P[w]? = some s → x.getD s.var false = y.getD s.var false) →
    P.run x k q = P.run y k q ∧ vis P x k q = vis P y k q := by
  intro k
  induction k with
  | zero => intro q _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro q h
    cases hq : P[q]? with
    | none => rw [run_none _ _ _ _ hq, run_none _ _ _ _ hq, vis_none _ _ _ _ hq, vis_none _ _ _ _ hq]; simp
    | some s =>
      have hmem : q ∈ vis P x (k + 1) q := by
        rcases hx : nxt s x with b | b
        · rw [vis_state _ _ _ _ _ _ hq hx]; simp
        · rw [vis_out _ _ _ _ _ _ hq hx]; simp
      have hs := h q hmem s hq
      have hxy : nxt s x = nxt s y := by unfold nxt; rw [hs]
      rcases hx : nxt s x with q' | b
      · have hy : nxt s y = Next.state q' := hxy ▸ hx
        rw [run_state _ _ _ _ _ _ hq hx, run_state _ _ _ _ _ _ hq hy,
          vis_state _ _ _ _ _ _ hq hx, vis_state _ _ _ _ _ _ hq hy]
        have := ih q' (fun w hw => h w (by rw [vis_state _ _ _ _ _ _ hq hx]; exact List.mem_cons_of_mem _ hw))
        exact ⟨this.1, by rw [this.2]⟩
      · have hy : nxt s y = Next.out b := hxy ▸ hx
        rw [run_out _ _ _ _ _ _ hq hx, run_out _ _ _ _ _ _ hq hy,
          vis_out _ _ _ _ _ _ hq hx, vis_out _ _ _ _ _ _ hq hy]
        exact ⟨rfl, rfl⟩

theorem fwd_succ {P : Program} (hF : P.Forward) {q : ℕ} {s : State} (hq : P[q]? = some s) (x : List Bool)
    {q' : ℕ} (hn : nxt s x = Next.state q') : q < q' ∧ q' < P.length := by
  apply hF q s hq q'
  rcases nxt_cases s x with h | h
  · exact Or.inl (h ▸ hn)
  · exact Or.inr (h ▸ hn)

/-- In a forward program, enough fuel gives a run that does not depend on the fuel. -/
theorem run_fuel {P : Program} (hF : P.Forward) (x : List Bool) : ∀ (k q k' : ℕ),
    P.length ≤ q + k → P.length ≤ q + k' → P.run x k q = P.run x k' q ∧ vis P x k q = vis P x k' q := by
  intro k
  induction k with
  | zero =>
    intro q k' h1 _
    have hq : P[q]? = none := List.getElem?_eq_none (by omega)
    cases k' with
    | zero => exact ⟨rfl, rfl⟩
    | succ k' => rw [run_none _ _ _ _ hq, vis_none _ _ _ _ hq]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro q k' h1 h2
    cases hq : P[q]? with
    | none =>
      cases k' with
      | zero => rw [run_none _ _ _ _ hq, vis_none _ _ _ _ hq]; exact ⟨rfl, rfl⟩
      | succ k' => rw [run_none _ _ _ _ hq, vis_none _ _ _ _ hq, run_none _ _ _ _ hq, vis_none _ _ _ _ hq]; exact ⟨rfl, rfl⟩
    | some s =>
      have hql : q < P.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hq
        exact absurd hq (by simp)
      obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      rcases hx : nxt s x with q' | b
      · have hlt := fwd_succ hF hq x hx
        rw [run_state _ _ _ _ _ _ hq hx, run_state _ _ _ _ _ _ hq hx,
          vis_state _ _ _ _ _ _ hq hx, vis_state _ _ _ _ _ _ hq hx]
        have := ih q' j (by omega) (by omega)
        exact ⟨this.1, by rw [this.2]⟩
      · rw [run_out _ _ _ _ _ _ hq hx, run_out _ _ _ _ _ _ hq hx,
          vis_out _ _ _ _ _ _ hq hx, vis_out _ _ _ _ _ _ hq hx]
        exact ⟨rfl, rfl⟩

/-- Every visited state exists. -/
theorem vis_some (P : Program) (x : List Bool) : ∀ (k q : ℕ), ∀ w ∈ vis P x k q, ∃ s, P[w]? = some s := by
  intro k
  induction k with
  | zero => intro q w hw; simp [vis] at hw
  | succ k ih =>
    intro q w hw
    cases hq : P[q]? with
    | none => rw [vis_none _ _ _ _ hq] at hw; simp at hw
    | some s =>
      rcases hx : nxt s x with q' | b
      · rw [vis_state _ _ _ _ _ _ hq hx] at hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨s, hq⟩
        · exact ih q' w hw
      · rw [vis_out _ _ _ _ _ _ hq hx] at hw
        rw [List.mem_singleton.1 hw]; exact ⟨s, hq⟩

/-- Visited states come at or after the starting state. -/
theorem vis_ge {P : Program} (hF : P.Forward) (x : List Bool) : ∀ (k q : ℕ), ∀ w ∈ vis P x k q, q ≤ w := by
  intro k
  induction k with
  | zero => intro q w hw; simp [vis] at hw
  | succ k ih =>
    intro q w hw
    cases hq : P[q]? with
    | none => rw [vis_none _ _ _ _ hq] at hw; simp at hw
    | some s =>
      rcases hx : nxt s x with q' | b
      · rw [vis_state _ _ _ _ _ _ hq hx] at hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact le_refl _
        · have := ih q' w hw; have := (fwd_succ hF hq x hx).1; omega
      · rw [vis_out _ _ _ _ _ _ hq hx] at hw
        rw [List.mem_singleton.1 hw]

/-- If the run from `q` visits `v`, the result is the run from `v` (canonical fuel). -/
theorem run_suffix {P : Program} (hF : P.Forward) (x : List Bool) : ∀ (k q : ℕ), P.length ≤ q + k →
    ∀ v ∈ vis P x k q, P.run x k q = P.run x P.length v := by
  intro k
  induction k with
  | zero => intro q _ v hv; simp [vis] at hv
  | succ k ih =>
    intro q hk v hv
    cases hq : P[q]? with
    | none => rw [vis_none _ _ _ _ hq] at hv; simp at hv
    | some s =>
      rcases hx : nxt s x with q' | b
      · rw [vis_state _ _ _ _ _ _ hq hx] at hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact (run_fuel hF x _ _ _ hk (by omega)).1
        · have hlt := fwd_succ hF hq x hx
          rw [run_state _ _ _ _ _ _ hq hx]
          exact ih q' (by omega) v hv
      · rw [vis_out _ _ _ _ _ _ hq hx] at hv
        rw [List.mem_singleton.1 hv]
        exact (run_fuel hF x _ _ _ hk (by omega)).1

/-! Parity. -/

/-- Parity: the number of true inputs is odd. -/
def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem dec_odd_succ (b : ℕ) : decide ((b + 1) % 2 = 1) = !decide (b % 2 = 1) := by
  by_cases h : b % 2 = 1
  · have : ¬ (b + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (b + 1) % 2 = 1 := by omega
    simp [h, this]

theorem card_filter_split {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (j : Fin n) :
    (Finset.univ.filter p).card = ((Finset.univ.erase j).filter p).card + (if p j then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  omega

theorem par_flip {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    par n (Function.update x j (!x j)) = !par n x := by
  unfold par
  have e : ((Finset.univ.erase j).filter fun i => Function.update x j (!x j) i = true) =
      ((Finset.univ.erase j).filter fun i => x i = true) := by
    apply Finset.filter_congr
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [card_filter_split (fun i => Function.update x j (!x j) i = true) j,
    card_filter_split (fun i => x i = true) j, e]
  simp only [Function.update_self]
  cases x j
  · simp [dec_odd_succ]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [dec_odd_succ]; simp

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (m : ℕ) :
    (List.ofFn x).getD m false = if h : m < n then x ⟨m, h⟩ else false := by
  by_cases h : m < n
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [h]

theorem getD_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) : (List.ofFn x).getD i.val false = x i := by
  rw [ofFn_getD]; simp

theorem getD_update {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b : Bool) (m : ℕ) (hm : m ≠ j.val) :
    (List.ofFn (Function.update x j b)).getD m false = (List.ofFn x).getD m false := by
  rw [ofFn_getD, ofFn_getD]
  by_cases h : m < n
  · simp only [h, ↓reduceDIte]
    rw [Function.update_of_ne]
    intro e; exact hm (by rw [← e])
  · simp [h]

/-- State `w` reads bit `j`. -/
def rdr (P : Program) (w j : ℕ) : Prop := P[w]?.map State.var = some j

instance (P : Program) (j : ℕ) : DecidablePred (fun w => rdr P w j) := fun w => by unfold rdr; infer_instance

theorem rdr_iff (P : Program) (w j : ℕ) : rdr P w j ↔ ∃ s, P[w]? = some s ∧ s.var = j := by
  unfold rdr
  cases P[w]? <;> simp

theorem rdr_lt {P : Program} {w j : ℕ} (h : rdr P w j) : w < P.length := by
  obtain ⟨s, hs, -⟩ := (rdr_iff P w j).1 h
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hs
  exact absurd hs (by simp)

theorem eval_eq (P : Program) (x : List Bool) : P.eval x = P.run x P.length 0 := rfl

/-- The number of states reading bit `j`. -/
def cnt (P : Program) (j : ℕ) : ℕ := ((Finset.range P.length).filter fun w => rdr P w j).card

theorem cnt_one {P : Program} (j : ℕ) (h : cnt P j = 1) : ∃ u, rdr P u j ∧ ∀ w, rdr P w j → w = u := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h
  have hmem : u ∈ (Finset.range P.length).filter fun w => rdr P w j := by rw [hu]; simp
  refine ⟨u, (Finset.mem_filter.1 hmem).2, fun w hw => ?_⟩
  have : w ∈ (Finset.range P.length).filter fun w => rdr P w j :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (rdr_lt hw), hw⟩
  rw [hu] at this
  exact Finset.mem_singleton.1 this

theorem rdr_inj {P : Program} {w j k : ℕ} (h1 : rdr P w j) (h2 : rdr P w k) : j = k := by
  unfold rdr at h1 h2; rw [h1] at h2; exact Option.some_injective _ h2

theorem sum_cnt_le {n : ℕ} (P : Program) : (∑ j : Fin n, cnt P j.val) ≤ P.length := by
  unfold cnt
  rw [← Finset.card_biUnion]
  · calc _ ≤ (Finset.range P.length).card := Finset.card_le_card (by
          intro w hw
          obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hw
          exact (Finset.mem_filter.1 hj).1)
      _ = P.length := Finset.card_range _
  · intro j _ k _ hjk
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact hjk (Fin.ext (rdr_inj (Finset.mem_filter.1 hw).2 (Finset.mem_filter.1 hw').2))

section lower

variable {n : ℕ} {P : Program} (hF : P.Forward)
  (hc : ∀ x : Fin n → Bool, P.eval (List.ofFn x) = par n x)
include hF hc

omit hF in
/-- Every run reads every bit. -/
theorem reads (x : Fin n → Bool) (j : Fin n) :
    ∃ w ∈ vis P (List.ofFn x) P.length 0, rdr P w j.val := by
  by_contra hno
  push Not at hno
  have hag := (run_agree P (List.ofFn x) (List.ofFn (Function.update x j (!x j))) P.length 0 (by
    intro w hw s hs
    have hne : s.var ≠ j.val := fun e => hno w hw ((rdr_iff P w j.val).2 ⟨s, hs, e⟩)
    exact (getD_update x j _ s.var hne).symm)).1
  have h1 := hc x
  have h2 := hc (Function.update x j (!x j))
  rw [eval_eq] at h1 h2
  rw [hag, h2, par_flip] at h1
  cases hp : par n x <;> simp [hp] at h1

/-- Two bits read by one state each are impossible. -/
theorem two_single (j k : Fin n) (u v : ℕ) (huv : u < v)
    (hu : ∀ w, rdr P w j.val → w = u) (hv : ∀ w, rdr P w k.val → w = v) : False := by
  let x0 : Fin n → Bool := fun _ => false
  let x1 : Fin n → Bool := Function.update x0 j (!x0 j)
  have hvis : ∀ x : Fin n → Bool, v ∈ vis P (List.ofFn x) P.length 0 := by
    intro x
    obtain ⟨w, hw, hr⟩ := reads hc x k
    rw [← hv w hr]; exact hw
  have e0 := run_suffix hF (List.ofFn x0) P.length 0 (by omega) v (hvis x0)
  have e1 := run_suffix hF (List.ofFn x1) P.length 0 (by omega) v (hvis x1)
  have hag := (run_agree P (List.ofFn x0) (List.ofFn x1) P.length v (by
    intro w hw s hs
    have hwv := vis_ge hF _ _ _ w hw
    have hne : s.var ≠ j.val := by
      intro e
      have := hu w ((rdr_iff P w j.val).2 ⟨s, hs, e⟩)
      omega
    exact (getD_update x0 j _ s.var hne).symm)).1
  have h0 := hc x0
  have h1 := hc x1
  rw [eval_eq, e0] at h0
  rw [eval_eq, e1, ← hag, h0, par_flip] at h1
  cases hp : par n x0 <;> simp [hp] at h1

omit hF in
theorem cnt_pos (j : Fin n) : 1 ≤ cnt P j.val := by
  obtain ⟨w, -, hr⟩ := reads hc (fun _ => false) j
  apply Finset.card_pos.2
  exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_range.2 (rdr_lt hr), hr⟩⟩

theorem cnt_two (j k : Fin n) (hjk : j ≠ k) (hj : cnt P j.val = 1) (hk : cnt P k.val = 1) : False := by
  obtain ⟨u, hu1, hu⟩ := cnt_one j.val hj
  obtain ⟨v, hv1, hv⟩ := cnt_one k.val hk
  have hne : u ≠ v := by
    intro e; subst e
    exact hjk (Fin.ext (rdr_inj hu1 hv1))
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact two_single hF hc j k u v h hu hv
  · exact two_single hF hc k j v u h hv hu

theorem lower : 2 * n - 1 ≤ P.length := by
  refine le_trans ?_ (sum_cnt_le (n := n) P)
  by_cases hall : ∀ j : Fin n, 2 ≤ cnt P j.val
  · calc 2 * n - 1 ≤ ∑ _j : Fin n, 2 := by simp; omega
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hall j)
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have h1 : cnt P j0.val = 1 := by have := cnt_pos hc j0; omega
    have hrest : ∀ j ∈ Finset.univ.erase j0, 2 ≤ cnt P j.val := by
      intro j hj
      by_contra hlt
      have : cnt P j.val = 1 := by have := cnt_pos hc j; omega
      exact cnt_two hF hc j j0 (Finset.ne_of_mem_erase hj) this h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), h1]
    have := Finset.sum_le_sum hrest
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin] at this
    omega

end lower

/-! The parity program: one state at level `0`, two states (even, odd) at each later level. -/

/-- The successor from level `i` when the parity so far, the bit included, is `p`. -/
def pnx (n i : ℕ) (p : Bool) : Next :=
  if i + 1 < n then Next.state (2 * i + 1 + (if p then 1 else 0)) else Next.out p

/-- The state at level `i` with parity `p` so far. -/
def pst (n i : ℕ) (p : Bool) : State := ⟨i, pnx n i p, pnx n i (!p)⟩

def lvl (t : ℕ) : ℕ := (t + 1) / 2

def ppar (t : ℕ) : Bool := decide (t ≠ 0 ∧ t % 2 = 0)

def pprog (n : ℕ) : Program := List.ofFn fun t : Fin (2 * n - 1) => pst n (lvl t) (ppar t)

def pidx (i : ℕ) (p : Bool) : ℕ := if i = 0 then 0 else 2 * i - 1 + (if p then 1 else 0)

/-- Parity of the bits from position `i` on. -/
def sfx (n : ℕ) (x : Fin n → Bool) (i : ℕ) : Bool :=
  decide ((Finset.univ.filter fun j : Fin n => i ≤ j.val ∧ x j = true).card % 2 = 1)

theorem sfx_step {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    sfx n x i = xor (x ⟨i, h⟩) (sfx n x (i + 1)) := by
  unfold sfx
  have e : (Finset.univ.filter fun j : Fin n => i ≤ j.val ∧ x j = true).card =
      (Finset.univ.filter fun j : Fin n => i + 1 ≤ j.val ∧ x j = true).card + (if x ⟨i, h⟩ then 1 else 0) := by
    rw [card_filter_split (fun j : Fin n => i ≤ j.val ∧ x j = true) ⟨i, h⟩,
      card_filter_split (fun j : Fin n => i + 1 ≤ j.val ∧ x j = true) ⟨i, h⟩]
    have e2 : ((Finset.univ.erase (⟨i, h⟩ : Fin n)).filter fun j : Fin n => i ≤ j.val ∧ x j = true) =
        ((Finset.univ.erase (⟨i, h⟩ : Fin n)).filter fun j : Fin n => i + 1 ≤ j.val ∧ x j = true) := by
      apply Finset.filter_congr
      intro j hj
      have : j.val ≠ i := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [e2]
    cases x ⟨i, h⟩ <;> simp
  rw [e]
  cases x ⟨i, h⟩
  · simp
  · simp only [↓reduceIte, Bool.true_xor]; rw [dec_odd_succ]

theorem sfx_end {n : ℕ} (x : Fin n → Bool) : sfx n x n = false := by
  unfold sfx
  have : (Finset.univ.filter fun j : Fin n => n ≤ j.val ∧ x j = true) = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _ h; have := j.isLt; omega
  rw [this]; simp

theorem sfx_zero {n : ℕ} (x : Fin n → Bool) : sfx n x 0 = par n x := by
  unfold sfx par; simp

theorem pprog_len (n : ℕ) : (pprog n).length = 2 * n - 1 := by simp [pprog]

theorem pprog_get (n t : ℕ) (h : t < 2 * n - 1) : (pprog n)[t]? = some (pst n (lvl t) (ppar t)) := by
  simp [pprog, h]

theorem pidx_lt {n i : ℕ} {p : Bool} (hi : i < n) (h0 : i = 0 → p = false) : pidx i p < 2 * n - 1 := by
  unfold pidx
  by_cases hz : i = 0
  · simp [hz]; omega
  · simp only [hz, ↓reduceIte]; cases p <;> simp <;> omega

theorem lvl_pidx {i : ℕ} {p : Bool} (h0 : i = 0 → p = false) : lvl (pidx i p) = i := by
  unfold lvl pidx
  by_cases hz : i = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]; cases p <;> simp <;> omega

theorem ppar_pidx {i : ℕ} {p : Bool} (h0 : i = 0 → p = false) : ppar (pidx i p) = p := by
  unfold ppar pidx
  by_cases hz : i = 0
  · simp [hz, h0 hz]
  · simp only [hz, ↓reduceIte]
    cases p
    · simp; omega
    · simp; omega

theorem nxt_pst {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) (p : Bool) :
    nxt (pst n i p) (List.ofFn x) = pnx n i (xor p (x ⟨i, hi⟩)) := by
  unfold nxt pst
  simp only [ofFn_getD, hi, ↓reduceDIte]
  cases x ⟨i, hi⟩ <;> simp

theorem prun {n : ℕ} (x : Fin n → Bool) : ∀ (d i : ℕ) (p : Bool), i + d + 1 = n → (i = 0 → p = false) →
    ∀ k, d + 1 ≤ k → (pprog n).run (List.ofFn x) k (pidx i p) = xor p (sfx n x i) := by
  intro d
  induction d with
  | zero =>
    intro i p hd h0 k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi : i < n := by omega
    have hg := pprog_get n (pidx i p) (pidx_lt hi h0)
    rw [lvl_pidx h0, ppar_pidx h0] at hg
    have hn : nxt (pst n i p) (List.ofFn x) = Next.out (xor p (x ⟨i, hi⟩)) := by
      rw [nxt_pst x i hi]; unfold pnx; simp; omega
    rw [run_out _ _ _ _ _ _ hg hn, sfx_step x i hi, show i + 1 = n by omega, sfx_end]
    simp
  | succ d ih =>
    intro i p hd h0 k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi : i < n := by omega
    have hg := pprog_get n (pidx i p) (pidx_lt hi h0)
    rw [lvl_pidx h0, ppar_pidx h0] at hg
    have hn : nxt (pst n i p) (List.ofFn x) = Next.state (pidx (i + 1) (xor p (x ⟨i, hi⟩))) := by
      rw [nxt_pst x i hi]; unfold pnx pidx
      simp only [show i + 1 < n by omega, ↓reduceIte, show i + 1 ≠ 0 by omega]
      congr 1
    rw [run_state _ _ _ _ _ _ hg hn, ih (i + 1) _ (by omega) (by omega) k (by omega), sfx_step x i hi]
    cases p <;> cases x ⟨i, hi⟩ <;> simp

theorem pprog_fwd (n : ℕ) : (pprog n).Forward := by
  intro i s hs q hq
  rw [pprog_len]
  have hi : i < 2 * n - 1 := by
    by_contra hc
    rw [List.getElem?_eq_none (by rw [pprog_len]; omega)] at hs
    exact absurd hs (by simp)
  rw [pprog_get n i hi] at hs
  cases hs
  simp only [pst, pnx] at hq
  unfold lvl at hq
  rcases hq with hq | hq <;>
  · split at hq
    · cases hq; split <;> omega
    · cases hq

theorem pprog_reads (n : ℕ) : (pprog n).ReadsBelow n := by
  intro s hs
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hs
  simp only [pst, lvl]
  have := t.isLt; omega

theorem par_upper (n : ℕ) : HasBPSize n (par n) (2 * n - 1) := by
  refine ⟨pprog n, pprog_fwd n, pprog_reads n, by rw [Program.size, pprog_len], fun x => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Program.eval, pprog, Program.run, par]
  · rw [eval_eq, pprog_len, show 0 = pidx 0 false by rfl]
    rw [prun x (n - 1) 0 false (by omega) (fun _ => rfl) (2 * n - 1) (by omega), sfx_zero]
    simp

/-- Rewrite the finset-cardinality parity function as the mod-2 sum of bits. -/
theorem par_eq_sum (n : ℕ) :
    (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) = par n := by
  funext x
  unfold par
  have hsum : (∑ i : Fin n, (x i).toNat) = (Finset.univ.filter fun i : Fin n => x i = true).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> rfl
  rw [hsum]
  have hlt : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 < 2 := Nat.mod_lt _ (by decide)
  have h01 : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 0 ∨
      (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1 := by omega
  rcases h01 with h | h <;> rw [h] <;> rfl

end PEqualNP.Outside.L_clb_490

open PEqualNP.Outside.L_clb_490 in
/-- Exact forward branching program size `2 * n - 1` for parity of `n ≥ 1` bits. -/
theorem PEqualNP.Outside.L_clb_490 :
    ∀ n : ℕ, 1 ≤ n → PEqualNP.BranchingProgram.HasBPSize n (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) (2 * n - 1) ∧ ¬ PEqualNP.BranchingProgram.HasBPSize n (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) (2 * n - 2) := by
  intro n hn
  rw [par_eq_sum n]
  refine ⟨par_upper n, ?_⟩
  rintro ⟨P, hF, -, hs, hc⟩
  have hlo := lower (n := n) hF hc
  change P.length ≤ 2 * n - 2 at hs
  omega
