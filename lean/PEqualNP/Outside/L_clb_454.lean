import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_454

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepGate w

private def notCount (gs : List Gate) : ℕ :=
  (gs.filter fun g => g.op.eval [true] = false).length

private def ValidGates (gs : List Gate) : Prop :=
  ∀ g ∈ gs,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    g.inputs.length ≤ 2

private lemma runGates_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    runGates (gs₁ ++ gs₂) w = runGates gs₂ (runGates gs₁ w) :=
  List.foldl_append

private lemma length_runGates (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g gs ih =>
    simp only [runGates, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, stepGate, List.length_append, List.length_singleton]
    omega

private lemma getD_runGates_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (runGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [runGates, List.foldl_cons]
    have hlt : i < (stepGate w g).length := by
      simp only [stepGate, List.length_append, List.length_cons, List.length_nil]; omega
    change (runGates gs (stepGate w g)).getD i false = w.getD i false
    rw [ih (stepGate w g) hlt]
    simp only [stepGate]
    rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getD_eq_getElem _ _ h,
        List.getElem_append_left h]

private lemma getD_step_last (w : List Bool) (g : Gate) :
    (stepGate w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp only [stepGate]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma valid_append {gs₁ gs₂ : List Gate} (h₁ : ValidGates gs₁) (h₂ : ValidGates gs₂) :
    ValidGates (gs₁ ++ gs₂) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

private lemma notCount_append (gs₁ gs₂ : List Gate) :
    notCount (gs₁ ++ gs₂) = notCount gs₁ + notCount gs₂ := by
  simp [notCount, List.filter_append]

private lemma valid_and (a b : ℕ) : ValidGates [⟨GateOp.and, [a, b]⟩] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp

private lemma valid_or (a b : ℕ) : ValidGates [⟨GateOp.or, [a, b]⟩] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp

private lemma valid_not (a : ℕ) : ValidGates [⟨GateOp.not, [a]⟩] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp

private lemma notCount_and (a b : ℕ) : notCount [⟨GateOp.and, [a, b]⟩] = 0 := by
  simp [notCount, GateOp.eval]

private lemma notCount_or (a b : ℕ) : notCount [⟨GateOp.or, [a, b]⟩] = 0 := by
  simp [notCount, GateOp.eval]

private lemma notCount_not (a : ℕ) : notCount [⟨GateOp.not, [a]⟩] = 1 := by
  simp [notCount, GateOp.eval]

private lemma eval_and_gate (w : List Bool) (a b : ℕ) :
    (stepGate w ⟨GateOp.and, [a, b]⟩).getD w.length false = (w.getD a false && w.getD b false) := by
  rw [getD_step_last]; simp [GateOp.eval]

private lemma eval_or_gate (w : List Bool) (a b : ℕ) :
    (stepGate w ⟨GateOp.or, [a, b]⟩).getD w.length false = (w.getD a false || w.getD b false) := by
  rw [getD_step_last]; simp [GateOp.eval]

private lemma eval_not_gate (w : List Bool) (a : ℕ) :
    (stepGate w ⟨GateOp.not, [a]⟩).getD w.length false = !(w.getD a false) := by
  rw [getD_step_last]; simp [GateOp.eval]

private def wt {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k ∧ x i = true)).card

private lemma wt_succ {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < n) :
    wt x (k + 1) = wt x k + if x ⟨k, hk⟩ = true then 1 else 0 := by
  unfold wt
  set S₁ := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k ∧ x i = true)
  set S₂ := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1 ∧ x i = true)
  by_cases hxk : x ⟨k, hk⟩ = true
  · have hmem : (⟨k, hk⟩ : Fin n) ∉ S₁ := by simp [S₁]
    have heq : S₂ = insert ⟨k, hk⟩ S₁ := by
      ext i
      simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hxi⟩
        by_cases hik : (i : ℕ) = k
        · left; exact Fin.ext hik
        · right; exact ⟨by omega, hxi⟩
      · rintro (rfl | ⟨hlt, hxi⟩)
        · exact ⟨by simp, hxk⟩
        · exact ⟨by omega, hxi⟩
    rw [heq, Finset.card_insert_of_notMem hmem, if_pos hxk]
  · have heq : S₂ = S₁ := by
      ext i
      simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hxi⟩
        refine ⟨?_, hxi⟩
        by_contra hge
        have hik : i = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        subst hik; exact hxk hxi
      · rintro ⟨hlt, hxi⟩; exact ⟨by omega, hxi⟩
    rw [heq, if_neg hxk]; simp

private lemma wt_le {n : ℕ} (x : Fin n → Bool) (k : ℕ) : wt x k ≤ n := by
  calc wt x k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

private lemma build_thresh_row (n k : ℕ) (hk : k < n) (gs : List Gate)
    (o z : ℕ) (ho : o < n + gs.length) (hz : z < n + gs.length)
    (th : ℕ → ℕ) (hth_lt : ∀ t, th t < n + gs.length)
    (ho_val : ∀ x : Fin n → Bool, (runGates gs (List.ofFn x)).getD o false = true)
    (hz_val : ∀ x : Fin n → Bool, (runGates gs (List.ofFn x)).getD z false = false)
    (hth_val : ∀ (x : Fin n → Bool) (t : ℕ),
      (runGates gs (List.ofFn x)).getD (th t) false = decide (t ≤ wt x k)) :
    ∀ m : ℕ, m ≤ n + 1 →
      ∃ (ext : List Gate) (th' : ℕ → ℕ),
        ValidGates ext ∧ notCount ext = 0 ∧ ext.length ≤ 2 * m ∧
        (∀ t, th' t < n + (gs ++ ext).length) ∧
        (∀ (x : Fin n → Bool) (t : ℕ), t ≤ m →
          (runGates (gs ++ ext) (List.ofFn x)).getD (th' t) false = decide (t ≤ wt x (k + 1))) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨[], fun _ => o, by intro g hg; simp at hg, by simp [notCount], by simp, ?_, ?_⟩
    · intro _; simpa using ho
    · intro x t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simpa using ho_val x
  | succ m ih =>
    obtain ⟨ext, th', hval, hnot, hlen, hlt, heval⟩ := ih (by omega)
    set base := n + (gs ++ ext).length
    let gAnd : Gate := ⟨GateOp.and, [k, th m]⟩
    let gOr : Gate := ⟨GateOp.or, [th (m + 1), base]⟩
    let ext2 := ext ++ [gAnd, gOr]
    let th2 : ℕ → ℕ := fun t => if t = m + 1 then base + 1 else th' t
    refine ⟨ext2, th2, ?_, ?_, ?_, ?_, ?_⟩
    · exact valid_append hval (valid_append (valid_and _ _) (valid_or _ _))
    · rw [show ext2 = ext ++ ([gAnd] ++ [gOr]) by rfl, notCount_append, notCount_append, hnot, notCount_and, notCount_or]
    · simp only [ext2, List.length_append, List.length_cons, List.length_nil]; omega
    · intro t
      dsimp only [th2]
      split_ifs
      · simp only [ext2, base, List.length_append, List.length_cons, List.length_nil]; omega
      · have h_lt := hlt t
        simp only [base, List.length_append] at h_lt
        simp only [ext2, List.length_append, List.length_cons, List.length_nil]; omega
    · intro x t ht
      set w0 := runGates (gs ++ ext) (List.ofFn x)
      have hw0_len : w0.length = base := by
        simp only [w0, base, length_runGates, List.length_ofFn]
      have hrun : runGates (gs ++ ext2) (List.ofFn x) = stepGate (stepGate w0 gAnd) gOr := by
        change runGates (gs ++ (ext ++ [gAnd, gOr])) (List.ofFn x) = _
        rw [← List.append_assoc, runGates_append]
        rfl
      rw [hrun]
      dsimp only [th2]
      by_cases htm : t = m + 1
      · subst htm
        simp only [↓reduceIte]
        have hlen1 : (stepGate w0 gAnd).length = base + 1 := by
          simp only [stepGate, List.length_append, List.length_singleton, hw0_len]
        rw [← hlen1, eval_or_gate]
        have hth_m1 : (stepGate w0 gAnd).getD (th (m + 1)) false = decide (m + 1 ≤ wt x k) := by
          have h1 : th (m + 1) < (runGates gs (List.ofFn x)).length := by
            rw [length_runGates, List.length_ofFn]; exact hth_lt (m + 1)
          have h2 : th (m + 1) < w0.length := by
            rw [hw0_len]; simp only [base, List.length_append]; have := hth_lt (m + 1); omega
          rw [show stepGate w0 gAnd = runGates [gAnd] w0 by rfl, getD_runGates_lt _ _ _ h2]
          simp only [w0, runGates_append]
          rw [getD_runGates_lt _ _ _ h1, hth_val x (m + 1)]
        have hband : (stepGate w0 gAnd).getD base false = (x ⟨k, hk⟩ && decide (m ≤ wt x k)) := by
          rw [← hw0_len, eval_and_gate]
          have hxk : w0.getD k false = x ⟨k, hk⟩ := by
            simp only [w0]
            rw [getD_runGates_lt _ _ _ (by simp; exact hk), List.getD_eq_getElem _ _ (by simp; exact hk)]
            simp
          have hthm : w0.getD (th m) false = decide (m ≤ wt x k) := by
            simp only [w0, runGates_append]
            rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hth_lt m), hth_val x m]
          rw [hxk, hthm]
        rw [hth_m1, hband, wt_succ x k hk]
        cases hxk_val : x ⟨k, hk⟩ <;> simp <;> omega
      · simp only [htm, ↓reduceIte]
        have hlt_w0 : th' t < w0.length := by rw [hw0_len]; exact hlt t
        have hrun2 : stepGate (stepGate w0 gAnd) gOr = runGates [gAnd, gOr] w0 := rfl
        rw [hrun2, getD_runGates_lt _ _ _ hlt_w0]
        exact heval x t (by omega)

private lemma build_thresholds (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      ∃ (gs : List Gate) (o z : ℕ) (th : ℕ → ℕ),
        ValidGates gs ∧ notCount gs = 0 ∧ gs.length ≤ 2 + 2 * k * (n + 1) ∧
        o < n + gs.length ∧ z < n + gs.length ∧ (∀ t, th t < n + gs.length) ∧
        (∀ x : Fin n → Bool, (runGates gs (List.ofFn x)).getD o false = true) ∧
        (∀ x : Fin n → Bool, (runGates gs (List.ofFn x)).getD z false = false) ∧
        (∀ (x : Fin n → Bool) (t : ℕ), (runGates gs (List.ofFn x)).getD (th t) false = decide (t ≤ wt x k)) := by
  intro k hk
  induction k with
  | zero =>
    let cT : Gate := ⟨GateOp.and, []⟩
    let cF : Gate := ⟨GateOp.or, []⟩
    refine ⟨[cT, cF], n, n + 1, fun t => if t = 0 then n else n + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> simp [cT, cF]
    · simp [notCount, cT, cF, GateOp.eval]
    · simp
    · simp
    · simp
    · intro t; dsimp only; split_ifs <;> simp
    · intro x
      have h : runGates [cT, cF] (List.ofFn x) = List.ofFn x ++ [true, false] := by
        simp [runGates, stepGate, cT, cF, GateOp.eval]
      rw [h, List.getD_eq_getElem _ _ (by simp)]
      simp
    · intro x
      have h : runGates [cT, cF] (List.ofFn x) = List.ofFn x ++ [true, false] := by
        simp [runGates, stepGate, cT, cF, GateOp.eval]
      rw [h, List.getD_eq_getElem _ _ (by simp)]
      simp
    · intro x t
      have hwt0 : wt x 0 = 0 := by simp [wt]
      have h : runGates [cT, cF] (List.ofFn x) = List.ofFn x ++ [true, false] := by
        simp [runGates, stepGate, cT, cF, GateOp.eval]
      rw [h, hwt0]
      cases t with
      | zero =>
        simp only [↓reduceIte, le_refl, decide_true]
        rw [List.getD_eq_getElem _ _ (by simp)]; simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.not_succ_le_zero, decide_false]
        rw [List.getD_eq_getElem _ _ (by simp)]; simp
  | succ k ih =>
    obtain ⟨gs, o, z, th, hval, hnot, hlen, ho, hz, hth_lt, ho_val, hz_val, hth_val⟩ := ih (by omega)
    obtain ⟨ext, th', hval_e, hnot_e, hlen_e, hlt_e, heval_e⟩ :=
      build_thresh_row n k (by omega) gs o z ho hz th hth_lt ho_val hz_val hth_val (n + 1) le_rfl
    refine ⟨gs ++ ext, o, z, fun t => if t ≤ n + 1 then th' t else z,
      valid_append hval hval_e, by rw [notCount_append, hnot, hnot_e], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      calc gs.length + ext.length
          ≤ (2 + 2 * k * (n + 1)) + 2 * (n + 1) := Nat.add_le_add hlen hlen_e
        _ = 2 + 2 * (k + 1) * (n + 1) := by ring
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · intro t; dsimp only; split_ifs
      · exact hlt_e t
      · simp only [List.length_append]; omega
    · intro x
      rw [runGates_append, getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact ho)]
      exact ho_val x
    · intro x
      rw [runGates_append, getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hz)]
      exact hz_val x
    · intro x t
      by_cases htn : t ≤ n + 1
      · simp only [htn, ↓reduceIte]
        exact heval_e x t htn
      · simp only [htn, ↓reduceIte]
        rw [runGates_append, getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hz), hz_val x]
        have hle := wt_le x (k + 1)
        have hnot_le : ¬ t ≤ wt x (k + 1) := by omega
        simp [hnot_le]

private lemma build_or_and_fold (n : ℕ) (gs : List Gate) (z : ℕ) (hz : z < n + gs.length)
    (hz_val : ∀ x : Fin n → Bool, (runGates gs (List.ofFn x)).getD z false = false)
    (A B : ℕ → ℕ) (hA : ∀ p, A p < n + gs.length) (hB : ∀ p, B p < n + gs.length) :
    ∀ m : ℕ, ∃ (ext : List Gate) (out : ℕ),
      ValidGates ext ∧ notCount ext = 0 ∧ ext.length ≤ 2 * m ∧ out < n + (gs ++ ext).length ∧
      ∀ x : Fin n → Bool,
        (runGates (gs ++ ext) (List.ofFn x)).getD out false =
        decide (∃ p < m, (runGates gs (List.ofFn x)).getD (A p) false = true ∧
                         (runGates gs (List.ofFn x)).getD (B p) false = true) := by
  intro m
  induction m with
  | zero =>
    refine ⟨[], z, by intro g hg; simp at hg, by simp [notCount], by simp, by simpa using hz, ?_⟩
    intro x; simpa using hz_val x
  | succ m ih =>
    obtain ⟨ext, out, hval, hnot, hlen, hout, heval⟩ := ih
    set base := n + (gs ++ ext).length
    let gAnd : Gate := ⟨GateOp.and, [A m, B m]⟩
    let gOr : Gate := ⟨GateOp.or, [out, base]⟩
    refine ⟨ext ++ [gAnd, gOr], base + 1,
      valid_append hval (valid_append (valid_and _ _) (valid_or _ _)),
      by rw [show ext ++ [gAnd, gOr] = ext ++ ([gAnd] ++ [gOr]) by rfl, notCount_append, notCount_append, hnot, notCount_and, notCount_or],
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      by simp only [base, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    intro x
    set w0 := runGates (gs ++ ext) (List.ofFn x)
    have hw0_len : w0.length = base := by simp only [w0, base, length_runGates, List.length_ofFn]
    have hrun : runGates (gs ++ (ext ++ [gAnd, gOr])) (List.ofFn x) = stepGate (stepGate w0 gAnd) gOr := by
      rw [← List.append_assoc, runGates_append]
      rfl
    rw [hrun]
    have hlen1 : (stepGate w0 gAnd).length = base + 1 := by
      simp only [stepGate, List.length_append, List.length_singleton, hw0_len]
    rw [← hlen1, eval_or_gate]
    have hout_v : (stepGate w0 gAnd).getD out false =
        decide (∃ p < m, (runGates gs (List.ofFn x)).getD (A p) false = true ∧
                         (runGates gs (List.ofFn x)).getD (B p) false = true) := by
      rw [show stepGate w0 gAnd = runGates [gAnd] w0 by rfl, getD_runGates_lt _ _ _ (by rw [hw0_len]; exact hout)]
      exact heval x
    have hand_v : (stepGate w0 gAnd).getD base false =
        ((runGates gs (List.ofFn x)).getD (A m) false && (runGates gs (List.ofFn x)).getD (B m) false) := by
      rw [← hw0_len, eval_and_gate]
      have h1 : w0.getD (A m) false = (runGates gs (List.ofFn x)).getD (A m) false := by
        simp only [w0, runGates_append]
        exact getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hA m)
      have h2 : w0.getD (B m) false = (runGates gs (List.ofFn x)).getD (B m) false := by
        simp only [w0, runGates_append]
        exact getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hB m)
      rw [h1, h2]
    rw [hout_v, hand_v]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨p, by omega, h1, h2⟩
      · exact ⟨m, by omega, h1, h2⟩
    · rintro ⟨p, hp, h1, h2⟩
      by_cases hpm : p = m
      · subst hpm; exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨p, by omega, h1, h2⟩

private lemma build_split_layer (n : ℕ) (gs : List Gate) (b nb : ℕ)
    (hb : b < n + gs.length) (hnb : nb < n + gs.length)
    (P : ℕ → ℕ) (hP : ∀ p, P p < n + gs.length) :
    ∀ m : ℕ, ∃ (ext : List Gate) (P' : ℕ → ℕ),
      ValidGates ext ∧ notCount ext = 0 ∧ ext.length ≤ 2 * m ∧
      (∀ q, P' q < n + (gs ++ ext).length) ∧
      ∀ (x : Fin n → Bool) (p : ℕ), p < m →
        (runGates (gs ++ ext) (List.ofFn x)).getD (P' (2 * p)) false =
          ((runGates gs (List.ofFn x)).getD (P p) false && (runGates gs (List.ofFn x)).getD nb false) ∧
        (runGates (gs ++ ext) (List.ofFn x)).getD (P' (2 * p + 1)) false =
          ((runGates gs (List.ofFn x)).getD (P p) false && (runGates gs (List.ofFn x)).getD b false) := by
  intro m
  induction m with
  | zero =>
    refine ⟨[], fun _ => b, by intro g hg; simp at hg, by simp [notCount], by simp, by intro _; simpa using hb, ?_⟩
    intro _ _ hp; omega
  | succ m ih =>
    obtain ⟨ext, P', hval, hnot, hlen, hlt, heval⟩ := ih
    set base := n + (gs ++ ext).length
    let g0 : Gate := ⟨GateOp.and, [P m, nb]⟩
    let g1 : Gate := ⟨GateOp.and, [P m, b]⟩
    let P2 : ℕ → ℕ := fun q => if q = 2 * m then base else if q = 2 * m + 1 then base + 1 else P' q
    refine ⟨ext ++ [g0, g1], P2,
      valid_append hval (valid_append (valid_and _ _) (valid_and _ _)),
      by rw [show ext ++ [g0, g1] = ext ++ ([g0] ++ [g1]) by rfl, notCount_append, notCount_append, hnot, notCount_and, notCount_and],
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      ?_, ?_⟩
    · intro q; dsimp only [P2]; split_ifs
      · simp only [base, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [base, List.length_append, List.length_cons, List.length_nil]; omega
      · have h_lt := hlt q; simp only [base, List.length_append] at h_lt; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro x p hp
      set w0 := runGates (gs ++ ext) (List.ofFn x)
      have hw0_len : w0.length = base := by simp only [w0, base, length_runGates, List.length_ofFn]
      have hrun : runGates (gs ++ (ext ++ [g0, g1])) (List.ofFn x) = stepGate (stepGate w0 g0) g1 := by
        rw [← List.append_assoc, runGates_append]
        rfl
      rw [hrun]
      by_cases hpm : p = m
      · subst hpm
        dsimp only [P2]
        have hne : ¬ (2 * p + 1 = 2 * p) := by omega
        simp only [↓reduceIte, hne]
        have hlen1 : (stepGate w0 g0).length = base + 1 := by
          simp only [stepGate, List.length_append, List.length_singleton, hw0_len]
        have hv0 : (stepGate (stepGate w0 g0) g1).getD base false =
            ((runGates gs (List.ofFn x)).getD (P p) false && (runGates gs (List.ofFn x)).getD nb false) := by
          rw [show stepGate (stepGate w0 g0) g1 = runGates [g1] (stepGate w0 g0) by rfl,
              getD_runGates_lt _ _ _ (by rw [hlen1]; omega), ← hw0_len, eval_and_gate]
          simp only [w0, runGates_append]
          rw [getD_runGates_lt ext _ _ (by rw [length_runGates, List.length_ofFn]; exact hP p),
              getD_runGates_lt ext _ _ (by rw [length_runGates, List.length_ofFn]; exact hnb)]
        have hv1 : (stepGate (stepGate w0 g0) g1).getD (base + 1) false =
            ((runGates gs (List.ofFn x)).getD (P p) false && (runGates gs (List.ofFn x)).getD b false) := by
          rw [← hlen1, eval_and_gate]
          have h1 : (stepGate w0 g0).getD (P p) false = (runGates gs (List.ofFn x)).getD (P p) false := by
            rw [show stepGate w0 g0 = runGates [g0] w0 by rfl,
                getD_runGates_lt _ _ _ (by rw [hw0_len]; simp only [base, List.length_append]; have := hP p; omega)]
            simp only [w0, runGates_append]
            exact getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hP p)
          have h2 : (stepGate w0 g0).getD b false = (runGates gs (List.ofFn x)).getD b false := by
            rw [show stepGate w0 g0 = runGates [g0] w0 by rfl,
                getD_runGates_lt _ _ _ (by rw [hw0_len]; simp only [base, List.length_append]; omega)]
            simp only [w0, runGates_append]
            exact getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hb)
          rw [h1, h2]
        exact ⟨hv0, hv1⟩
      · have hne1 : ¬ (2 * p = 2 * m) := by omega
        have hne2 : ¬ (2 * p = 2 * m + 1) := by omega
        have hne3 : ¬ (2 * p + 1 = 2 * m) := by omega
        have hne4 : ¬ (2 * p + 1 = 2 * m + 1) := by omega
        dsimp only [P2]
        simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
        have hrun2 : stepGate (stepGate w0 g0) g1 = runGates [g0, g1] w0 := rfl
        rw [hrun2,
            getD_runGates_lt [g0, g1] _ _ (by rw [hw0_len]; exact hlt (2 * p)),
            getD_runGates_lt [g0, g1] _ _ (by rw [hw0_len]; exact hlt (2 * p + 1))]
        exact heval x p (by omega)

private lemma build_bands (n T w : ℕ) (hnw : n < w * 2 ^ T)
    (gs₀ : List Gate) (o z : ℕ) (th : ℕ → ℕ)
    (ho : o < n + gs₀.length) (hz : z < n + gs₀.length) (hth : ∀ t, th t < n + gs₀.length)
    (ho_val : ∀ x : Fin n → Bool, (runGates gs₀ (List.ofFn x)).getD o false = true)
    (hz_val : ∀ x : Fin n → Bool, (runGates gs₀ (List.ofFn x)).getD z false = false)
    (hth_val : ∀ (x : Fin n → Bool) (t : ℕ), (runGates gs₀ (List.ofFn x)).getD (th t) false = decide (t ≤ wt x n)) :
    ∀ d : ℕ, d ≤ T →
      ∃ (ext : List Gate) (P : ℕ → ℕ),
        ValidGates ext ∧ notCount ext = d ∧ ext.length ≤ 5 * 2 ^ d ∧
        (∀ p, P p < n + (gs₀ ++ ext).length) ∧
        ∀ (x : Fin n → Bool) (p : ℕ), p < 2 ^ d →
          (runGates (gs₀ ++ ext) (List.ofFn x)).getD (P p) false =
            decide (p * (w * 2 ^ (T - d)) ≤ wt x n ∧ wt x n < (p + 1) * (w * 2 ^ (T - d))) := by
  intro d hd
  induction d with
  | zero =>
    refine ⟨[], fun _ => o, by intro g hg; simp at hg, by simp [notCount], by simp,
      by intro _; simpa using ho, ?_⟩
    intro x p hp
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [List.append_nil, ho_val x, zero_mul, Nat.zero_le, true_and, zero_add, one_mul, Nat.sub_zero]
    have hlt : wt x n < w * 2 ^ T := lt_of_le_of_lt (wt_le x n) hnw
    simp [hlt]
  | succ d ih =>
    obtain ⟨ext, P, hval, hnot, hlen, hP_lt, hP_val⟩ := ih (by omega)
    set gs1 := gs₀ ++ ext
    have hgs1_z : z < n + gs1.length := by simp only [gs1, List.length_append]; omega
    have hgs1_zval : ∀ x : Fin n → Bool, (runGates gs1 (List.ofFn x)).getD z false = false := by
      intro x; simp only [gs1, runGates_append]
      rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hz), hz_val x]
    set S := w * 2 ^ (T - (d + 1))
    have h2S : w * 2 ^ (T - d) = 2 * S := by
      dsimp only [S]
      have : T - d = (T - (d + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    let B : ℕ → ℕ := fun p => th ((2 * p + 1) * S)
    have hB_lt : ∀ p, B p < n + gs1.length := by
      intro p; simp only [B, gs1, List.length_append]; have := hth ((2 * p + 1) * S); omega
    obtain ⟨extB, b, hvalB, hnotB, hlenB, hb_lt, hb_val⟩ :=
      build_or_and_fold n gs1 z hgs1_z hgs1_zval P B hP_lt hB_lt (2 ^ d)
    set gs2 := gs1 ++ extB
    set nb := n + gs2.length
    let gNot : Gate := ⟨GateOp.not, [b]⟩
    set gs3 := gs2 ++ [gNot]
    have hb_lt3 : b < n + gs3.length := by simp only [gs3, List.length_append, List.length_singleton]; omega
    have hnb_lt3 : nb < n + gs3.length := by simp only [gs3, nb, List.length_append, List.length_singleton]; omega
    have hP_lt3 : ∀ p, P p < n + gs3.length := by
      intro p; simp only [gs3, gs2, List.length_append, List.length_singleton]; have := hP_lt p; omega
    obtain ⟨extS, P', hvalS, hnotS, hlenS, hP'_lt, hP'_val⟩ :=
      build_split_layer n gs3 b nb hb_lt3 hnb_lt3 P hP_lt3 (2 ^ d)
    let ext_all := ext ++ extB ++ [gNot] ++ extS
    have hcat : gs₀ ++ ext_all = gs3 ++ extS := by
      simp only [ext_all, gs3, gs2, gs1, List.append_assoc]
    refine ⟨ext_all, P', ?_, ?_, ?_, ?_, ?_⟩
    · exact valid_append (valid_append (valid_append hval hvalB) (valid_not b)) hvalS
    · simp only [ext_all, gNot, notCount_append, hnot, hnotB, notCount_not, hnotS]
    · simp only [ext_all, List.length_append, List.length_singleton]
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [pow_succ]
      omega
    · intro p; rw [hcat]; exact hP'_lt p
    · intro x q hq
      rw [hcat]
      set p := q / 2
      have hp : p < 2 ^ d := by
        rw [pow_succ] at hq; omega
      have hP_gs3 : ∀ r, (runGates gs3 (List.ofFn x)).getD (P r) false =
          (runGates gs1 (List.ofFn x)).getD (P r) false := by
        intro r
        have hgs3_eq : gs3 = gs1 ++ (extB ++ [gNot]) := by simp only [gs3, gs2, List.append_assoc]
        rw [hgs3_eq, runGates_append]
        exact getD_runGates_lt (extB ++ [gNot]) _ _ (by rw [length_runGates, List.length_ofFn]; exact hP_lt r)
      have hb_gs3 : (runGates gs3 (List.ofFn x)).getD b false =
          decide (∃ r < 2 ^ d, (runGates gs1 (List.ofFn x)).getD (P r) false = true ∧
                               (2 * r + 1) * S ≤ wt x n) := by
        simp only [gs3, runGates_append]
        rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hb_lt)]
        rw [hb_val x]
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        constructor <;> rintro ⟨r, hr, h1, h2⟩
        · refine ⟨r, hr, h1, ?_⟩
          simp only [B, gs1, runGates_append] at h2
          rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hth _), hth_val] at h2
          exact of_decide_eq_true h2
        · refine ⟨r, hr, h1, ?_⟩
          simp only [B, gs1, runGates_append]
          rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hth _), hth_val]
          exact decide_eq_true h2
      have hnb_gs3 : (runGates gs3 (List.ofFn x)).getD nb false = !((runGates gs3 (List.ofFn x)).getD b false) := by
        have hgs3_run : runGates gs3 (List.ofFn x) = stepGate (runGates gs2 (List.ofFn x)) gNot := by
          change runGates (gs2 ++ [gNot]) (List.ofFn x) = _
          rw [runGates_append]; rfl
        rw [hgs3_run]
        have hlen2 : (runGates gs2 (List.ofFn x)).length = nb := by
          simp only [nb, length_runGates, List.length_ofFn]
        dsimp only [gNot]
        rw [← hlen2, eval_not_gate]
        congr 1
        symm
        exact getD_runGates_lt [⟨GateOp.not, [b]⟩] (runGates gs2 (List.ofFn x)) b (by rw [hlen2]; exact hb_lt)
      -- Simplify b when P p is true: then r = p is the unique index with P r = true!
      have hsplit := hP'_val x p hp
      have hmod : q = 2 * p ∨ q = 2 * p + 1 := by omega
      have hp0_eq : (2 * p) * S = p * (2 * S) := by ring
      have hp01_eq : p * (2 * S) + S = (2 * p + 1) * S := by ring
      have hp1_eq : (2 * p + 1) * S + S = (p + 1) * (2 * S) := by ring
      have hp2_eq : (2 * p + 1 + 1) * S = (p + 1) * (2 * S) := by ring
      rcases hmod with hq0 | hq1
      · rw [hq0, hsplit.1, hP_gs3 p, hnb_gs3, hb_gs3, hP_val x p hp, h2S]
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hno⟩
          refine ⟨by omega, ?_⟩
          have := hno p hp (by rw [hP_val x p hp, h2S]; exact decide_eq_true ⟨hlo, hhi⟩)
          omega
        · rintro ⟨hlo, hhi⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro r hr hPr
          rw [hP_val x r hr, h2S, decide_eq_true_eq] at hPr
          have hrp : r = p := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (r + 1) * (2 * S) ≤ p * (2 * S) := Nat.mul_le_mul_right _ (by omega)
              omega
            · have : (p + 1) * (2 * S) ≤ r * (2 * S) := Nat.mul_le_mul_right _ (by omega)
              omega
          subst hrp; omega
      · rw [hq1, hsplit.2, hP_gs3 p, hb_gs3, hP_val x p hp, h2S]
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, ⟨r, hr, hPr, hge⟩⟩
          rw [hP_val x r hr, h2S, decide_eq_true_eq] at hPr
          have hrp : r = p := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (r + 1) * (2 * S) ≤ p * (2 * S) := Nat.mul_le_mul_right _ (by omega)
              omega
            · have : (p + 1) * (2 * S) ≤ r * (2 * S) := Nat.mul_le_mul_right _ (by omega)
              omega
          subst hrp
          exact ⟨hge, by omega⟩
        · rintro ⟨hlo, hhi⟩
          refine ⟨⟨by omega, by omega⟩, ⟨p, hp, ?_, hlo⟩⟩
          rw [hP_val x p hp, h2S]
          exact decide_eq_true ⟨by omega, by omega⟩

private def shiftIdx (n base z lenM : ℕ) (idx : ℕ) : ℕ :=
  if idx < n then idx
  else if idx < n + lenM then base + (idx - n)
  else z

private lemma foldl_shift_monotone (n base z total : ℕ)
    (gsM : List Gate) (wM wC : List Bool)
    (hnbase : n ≤ base)
    (hlenM : n ≤ wM.length) (hlenC : wC.length = base + (wM.length - n))
    (hz_lt : z < base) (hz_val : wC.getD z false = false)
    (htot_eq : wM.length - n + gsM.length = total)
    (hinv : ∀ idx < wM.length, wC.getD (shiftIdx n base z total idx) false = wM.getD idx false) :
    ∀ idx < wM.length + gsM.length,
      (runGates (gsM.map fun g => ⟨g.op, g.inputs.map (shiftIdx n base z total)⟩) wC).getD
        (shiftIdx n base z total idx) false =
      (runGates gsM wM).getD idx false := by
  induction gsM generalizing wM wC with
  | nil =>
    intro idx hidx
    simpa [runGates] using hinv idx hidx
  | cons g gs ih =>
    simp only [List.map_cons, runGates, List.foldl_cons]
    have htot : (stepGate wM g).length - n + gs.length = total := by
      simp only [stepGate, List.length_append, List.length_cons, List.length_nil] at htot_eq ⊢; omega
    have hval : (g.inputs.map (shiftIdx n base z total)).map (fun i => wC.getD i false) =
        g.inputs.map (fun i => wM.getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      by_cases hi : i < wM.length
      · exact hinv i hi
      · rw [List.getD_eq_default wM false (by omega)]
        by_cases hi2 : i < n + total
        · unfold shiftIdx
          have h1 : ¬ i < n := by omega
          simp only [h1, hi2, ↓reduceIte]
          rw [List.getD_eq_default wC false (by omega)]
        · unfold shiftIdx
          have h1 : ¬ i < n := by omega
          simp only [h1, hi2, ↓reduceIte]
          exact hz_val
    have hstep_eq : stepGate wC ⟨g.op, g.inputs.map (shiftIdx n base z total)⟩ =
        wC ++ [g.op.eval (g.inputs.map fun i => wM.getD i false)] := by
      simp only [stepGate, hval]
    have hih := ih (stepGate wM g) (stepGate wC ⟨g.op, g.inputs.map (shiftIdx n base z total)⟩)
      (by simp only [stepGate, List.length_append, List.length_singleton]; omega)
      (by simp only [stepGate, List.length_append, List.length_singleton]; omega)
      (by rw [hstep_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]; exact hz_val)
      htot
      (by
        intro idx hidx
        simp only [stepGate, List.length_append, List.length_singleton] at hidx
        by_cases hlt : idx < wM.length
        · have hs_lt : shiftIdx n base z total idx < wC.length := by
            unfold shiftIdx; split_ifs <;> omega
          rw [hstep_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hs_lt,
              ← List.getD_eq_getElem _ _ hs_lt,
              show stepGate wM g = wM ++ [g.op.eval (g.inputs.map fun i => wM.getD i false)] by rfl,
              List.getD_eq_getElem (wM ++ [g.op.eval (g.inputs.map fun i => wM.getD i false)]) _ (by simp; omega),
              List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt]
          exact hinv idx hlt
        · have heq : idx = wM.length := by omega
          subst heq
          have hs_eq : shiftIdx n base z total wM.length = wC.length := by
            unfold shiftIdx
            have h1 : ¬ wM.length < n := by omega
            have h2 : wM.length < n + total := by simp only [List.length_cons] at htot_eq; omega
            simp only [h1, h2, ↓reduceIte]; omega
          rw [hs_eq, hstep_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          rw [show stepGate wM g = wM ++ [g.op.eval (g.inputs.map fun i => wM.getD i false)] by rfl,
              List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp)
    intro idx hidx
    exact hih idx (by simp only [stepGate, List.length_append, List.length_cons] at hidx ⊢; omega)

private lemma glue_monotone (n T w s : ℕ) (f : (Fin n → Bool) → Bool)
    (hM : ∀ j : ℕ, j < 2 ^ T → ∃ M : Circuit, Monotone2 M ∧ M.size ≤ s ∧
      ∀ x : Fin n → Bool, j * w ≤ wt x n → wt x n < (j + 1) * w → M.eval (List.ofFn x) = f x)
    (gs₁ : List Gate) (z : ℕ) (P : ℕ → ℕ)
    (hz : z < n + gs₁.length) (hP : ∀ j, P j < n + gs₁.length)
    (hz_val : ∀ x : Fin n → Bool, (runGates gs₁ (List.ofFn x)).getD z false = false)
    (hP_val : ∀ (x : Fin n → Bool) (j : ℕ), j < 2 ^ T →
      (runGates gs₁ (List.ofFn x)).getD (P j) false = decide (j * w ≤ wt x n ∧ wt x n < (j + 1) * w)) :
    ∀ m : ℕ, m ≤ 2 ^ T →
      ∃ (ext : List Gate) (out : ℕ),
        ValidGates ext ∧ notCount ext = 0 ∧ ext.length ≤ m * (s + 2) ∧
        out < n + (gs₁ ++ ext).length ∧
        ∀ x : Fin n → Bool,
          (runGates (gs₁ ++ ext) (List.ofFn x)).getD out false =
          decide (∃ j < m, j * w ≤ wt x n ∧ wt x n < (j + 1) * w ∧ f x = true) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨[], z, by intro g hg; simp at hg, by simp [notCount], by simp, by simpa using hz, ?_⟩
    intro x; simpa using hz_val x
  | succ m ih =>
    obtain ⟨ext, out, hval, hnot, hlen, hout, heval⟩ := ih (by omega)
    obtain ⟨M, hMono, hMsize, hMeval⟩ := hM m (by omega)
    set base := n + (gs₁ ++ ext).length
    let sh := shiftIdx n base z M.gates.length
    let mapped : List Gate := M.gates.map fun g => ⟨g.op, g.inputs.map sh⟩
    let mOut := sh M.output
    let gAnd : Gate := ⟨GateOp.and, [P m, mOut]⟩
    let gOr : Gate := ⟨GateOp.or, [out, base + M.gates.length]⟩
    let ext2 := ext ++ mapped ++ [gAnd, gOr]
    refine ⟨ext2, base + M.gates.length + 1, ?_, ?_, ?_, ?_, ?_⟩
    · apply valid_append (valid_append hval ?_) (valid_append (valid_and _ _) (valid_or _ _))
      intro g hg
      simp only [mapped, List.mem_map] at hg
      obtain ⟨g0, hg0, rfl⟩ := hg
      obtain ⟨hop, hlen0⟩ := hMono g0 hg0
      refine ⟨?_, by simpa using hlen0⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
      rcases hop with h | h <;> simp [h]
    · rw [show ext2 = ext ++ mapped ++ ([gAnd] ++ [gOr]) by rfl,
          notCount_append, notCount_append, notCount_append, hnot, notCount_and, notCount_or]
      have hm0 : notCount mapped = 0 := by
        unfold notCount
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g hg
        simp only [mapped, List.mem_map] at hg
        obtain ⟨g0, hg0, rfl⟩ := hg
        obtain ⟨hop, _⟩ := hMono g0 hg0
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with h | h <;> simp [h, GateOp.eval]
      omega
    · simp only [ext2, mapped, List.length_append, List.length_map, List.length_cons, List.length_nil]
      simp only [Circuit.size] at hMsize
      calc ext.length + M.gates.length + 2
          ≤ m * (s + 2) + s + 2 := by omega
        _ = (m + 1) * (s + 2) := by ring
    · simp only [ext2, base, mapped, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · intro x
      set w0 := runGates (gs₁ ++ ext) (List.ofFn x)
      have hw0_len : w0.length = base := by simp only [w0, base, length_runGates, List.length_ofFn]
      set w1 := runGates mapped w0
      have hw1_len : w1.length = base + M.gates.length := by
        simp only [w1, mapped, length_runGates, List.length_map, hw0_len]
      have hrun : runGates (gs₁ ++ ext2) (List.ofFn x) = stepGate (stepGate w1 gAnd) gOr := by
        change runGates (gs₁ ++ (ext ++ mapped ++ [gAnd, gOr])) (List.ofFn x) = _
        rw [← List.append_assoc, ← List.append_assoc, runGates_append, runGates_append]
        rfl
      rw [hrun]
      have hlen2 : (stepGate w1 gAnd).length = base + M.gates.length + 1 := by
        simp only [stepGate, List.length_append, List.length_singleton, hw1_len]
      rw [← hlen2, eval_or_gate]
      have hout_v : (stepGate w1 gAnd).getD out false =
          decide (∃ j < m, j * w ≤ wt x n ∧ wt x n < (j + 1) * w ∧ f x = true) := by
        rw [show stepGate w1 gAnd = runGates (mapped ++ [gAnd]) w0 by rw [runGates_append]; rfl,
            getD_runGates_lt _ _ _ (by rw [hw0_len]; exact hout)]
        exact heval x
      have hand_v : (stepGate w1 gAnd).getD (base + M.gates.length) false =
          (decide (m * w ≤ wt x n ∧ wt x n < (m + 1) * w) && M.eval (List.ofFn x)) := by
        rw [← hw1_len, eval_and_gate]
        have hPm : w1.getD (P m) false = decide (m * w ≤ wt x n ∧ wt x n < (m + 1) * w) := by
          have h1 : w1.getD (P m) false = w0.getD (P m) false := by
            simp only [w1]
            exact getD_runGates_lt mapped w0 (P m) (by rw [hw0_len]; simp only [base, List.length_append]; have := hP m; omega)
          have h2 : w0.getD (P m) false = (runGates gs₁ (List.ofFn x)).getD (P m) false := by
            simp only [w0, runGates_append]
            exact getD_runGates_lt ext _ (P m) (by rw [length_runGates, List.length_ofFn]; exact hP m)
          rw [h1, h2, hP_val x m (by omega)]
        have hMv : w1.getD mOut false = M.eval (List.ofFn x) := by
          have hz_w0 : w0.getD z false = false := by
            simp only [w0, runGates_append]
            rw [getD_runGates_lt _ _ _ (by rw [length_runGates, List.length_ofFn]; exact hz), hz_val x]
          by_cases hoM : M.output < n + M.gates.length
          · have hfold := foldl_shift_monotone n base z M.gates.length M.gates (List.ofFn x) w0
              (by simp only [base]; omega)
              (by simp) (by simp [hw0_len]) (by simp only [base, List.length_append]; omega) hz_w0
              (by simp)
              (by
                intro idx hidx
                have hlt_n : idx < n := by simpa using hidx
                simp only [shiftIdx, hlt_n, ↓reduceIte]
                simp only [w0]
                exact getD_runGates_lt _ _ _ (by simp; exact hlt_n))
              M.output (by simpa using hoM)
            change (runGates mapped w0).getD mOut false = (runGates M.gates (List.ofFn x)).getD M.output false
            exact hfold
          · have hsh_z : mOut = z := by
              simp only [mOut, sh, shiftIdx]
              have h1 : ¬ M.output < n := by omega
              simp [h1, hoM]
            rw [hsh_z]
            have hz_w1 : w1.getD z false = false := by
              simp only [w1]
              rw [getD_runGates_lt _ _ _ (by rw [hw0_len]; simp only [base, List.length_append]; omega), hz_w0]
            rw [hz_w1]
            symm
            unfold Circuit.eval Circuit.wires
            change (runGates M.gates (List.ofFn x)).getD M.output false = false
            exact List.getD_eq_default _ _ (by
              have hlenM := length_runGates M.gates (List.ofFn x)
              simp only [List.length_ofFn] at hlenM
              omega)
        rw [hPm, hMv]
      rw [hout_v, hand_v]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨j, by omega, h1, h2, h3⟩
        · exact ⟨m, by omega, h1, h2, by rwa [← hMeval x h1 h2]⟩
      · rintro ⟨j, hj, h1, h2, h3⟩
        by_cases hjm : j = m
        · subst hjm; exact Or.inr ⟨⟨h1, h2⟩, by rwa [hMeval x h1 h2]⟩
        · exact Or.inl ⟨j, by omega, h1, h2, h3⟩

end PEqualNP.Outside.L_clb_454

theorem PEqualNP.Outside.L_clb_454 : ∀ (n T w s : ℕ) (f : (Fin n → Bool) → Bool),
  2 ^ T ≤ n + 1 → n < w * 2 ^ T →
  (∀ j : ℕ, j < 2 ^ T → ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s ∧
    ∀ x : Fin n → Bool,
      j * w ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card < (j + 1) * w →
      M.eval (List.ofFn x) = f x) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T + 1 ∧
    C.size ≤ 2 ^ T * (s + 2) + 1000 * (n + 1) ^ 5 ∧
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro n T w s f hT hnw hM
  have hwt_eq : ∀ x : Fin n → Bool,
      PEqualNP.Outside.L_clb_454.wt x n = (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
    intro x
    unfold PEqualNP.Outside.L_clb_454.wt
    congr 1; ext i; simp
  have hM' : ∀ j : ℕ, j < 2 ^ T → ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s ∧
      ∀ x : Fin n → Bool, j * w ≤ PEqualNP.Outside.L_clb_454.wt x n →
        PEqualNP.Outside.L_clb_454.wt x n < (j + 1) * w → M.eval (List.ofFn x) = f x := by
    intro j hj
    obtain ⟨M, h1, h2, h3⟩ := hM j hj
    exact ⟨M, h1, h2, fun x hlo hhi => h3 x (by rwa [← hwt_eq x]) (by rwa [← hwt_eq x])⟩
  obtain ⟨gs₀, o, z, th, hval0, hnot0, hlen0, ho, hz, hth, ho_v, hz_v, hth_v⟩ :=
    PEqualNP.Outside.L_clb_454.build_thresholds n n le_rfl
  obtain ⟨ext1, P, hval1, hnot1, hlen1, hP_lt, hP_v⟩ :=
    PEqualNP.Outside.L_clb_454.build_bands n T w hnw gs₀ o z th ho hz hth ho_v hz_v hth_v T le_rfl
  set gs₁ := gs₀ ++ ext1
  have hz1 : z < n + gs₁.length := by simp only [gs₁, List.length_append]; omega
  have hz1_v : ∀ x : Fin n → Bool, (PEqualNP.Outside.L_clb_454.runGates gs₁ (List.ofFn x)).getD z false = false := by
    intro x; simp only [gs₁, PEqualNP.Outside.L_clb_454.runGates_append]
    rw [PEqualNP.Outside.L_clb_454.getD_runGates_lt _ _ _
      (by rw [PEqualNP.Outside.L_clb_454.length_runGates, List.length_ofFn]; exact hz), hz_v x]
  have hP1_v : ∀ (x : Fin n → Bool) (j : ℕ), j < 2 ^ T →
      (PEqualNP.Outside.L_clb_454.runGates gs₁ (List.ofFn x)).getD (P j) false =
        decide (j * w ≤ PEqualNP.Outside.L_clb_454.wt x n ∧ PEqualNP.Outside.L_clb_454.wt x n < (j + 1) * w) := by
    intro x j hj
    simpa [Nat.sub_self] using hP_v x j hj
  obtain ⟨ext2, out, hval2, hnot2, hlen2, _, hout_v⟩ :=
    PEqualNP.Outside.L_clb_454.glue_monotone n T w s f hM' gs₁ z P hz1 hP_lt hz1_v hP1_v (2 ^ T) le_rfl
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs₁ ++ ext2, out⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_clb_454.valid_append
      (PEqualNP.Outside.L_clb_454.valid_append hval0 hval1) hval2
  · change PEqualNP.Outside.L_clb_454.notCount (gs₁ ++ ext2) ≤ T + 1
    simp only [gs₁, PEqualNP.Outside.L_clb_454.notCount_append, hnot0, hnot1, hnot2]; omega
  · simp only [PEqualNP.CircuitLowerBounds.Circuit.size, C, gs₁, List.length_append]
    have h1 : 2 + 2 * n * (n + 1) + 5 * 2 ^ T ≤ 1000 * (n + 1) ^ 5 := by
      have hn1 : 1 ≤ n + 1 := by omega
      have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right hn1 (by decide)
      have hlin : n + 1 ≤ (n + 1) ^ 5 := le_trans (by nlinarith) hsq
      have h2n : 2 * n * (n + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
      omega
    omega
  · intro x
    have hev : C.eval (List.ofFn x) =
        (PEqualNP.Outside.L_clb_454.runGates (gs₁ ++ ext2) (List.ofFn x)).getD out false := rfl
    rw [hev, hout_v x]
    have hw_pos : 0 < w := by
      by_contra h0; push Not at h0
      have hw0 : w = 0 := by omega
      subst hw0; simp at hnw
    set wx := PEqualNP.Outside.L_clb_454.wt x n
    have hwx_lt : wx < w * 2 ^ T := lt_of_le_of_lt (PEqualNP.Outside.L_clb_454.wt_le x n) hnw
    set j0 := wx / w
    have hj0_lt : j0 < 2 ^ T := (Nat.div_lt_iff_lt_mul hw_pos).2 (by rw [mul_comm]; exact hwx_lt)
    have hj0_lo : j0 * w ≤ wx := by rw [mul_comm]; exact Nat.mul_div_le wx w
    have hj0_hi : wx < (j0 + 1) * w := by
      have hmod : w * j0 + wx % w = wx := Nat.div_add_mod wx w
      have hlt := Nat.mod_lt wx hw_pos
      have : (j0 + 1) * w = w * j0 + w := by ring
      omega
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, _, _, hfx⟩; exact hfx
    · intro hfx; exact ⟨j0, hj0_lt, hj0_lo, hj0_hi, hfx⟩
