import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_610_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepWire w

private lemma wires_eq_runGates (C : Circuit) (x : List Bool) :
    C.wires x = runGates C.gates x := rfl

private lemma runGates_nil (w : List Bool) : runGates [] w = w := rfl

private lemma runGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    runGates (gs1 ++ gs2) w = runGates gs2 (runGates gs1 w) := by
  simp [runGates, List.foldl_append]

private lemma runGates_singleton (g : Gate) (w : List Bool) :
    runGates [g] w = stepWire w g := rfl

private lemma runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g rest ih =>
    simp only [runGates, List.foldl_cons] at ih ⊢
    rw [ih (stepWire w g)]
    simp [stepWire]; omega

private lemma runGates_prefix (gs : List Gate) (w : List Bool) :
    ∃ tail : List Bool, runGates gs w = w ++ tail := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [runGates]⟩
  | cons g rest ih =>
    obtain ⟨tail, ht⟩ := ih (stepWire w g)
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ tail, ?_⟩
    simpa [runGates, stepWire, List.append_assoc] using ht

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

private lemma getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_singleton_zero {α : Type*} (a d : α) : [a].getD 0 d = a := rfl

private lemma runGates_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runGates gs w).getD i false = w.getD i false := by
  obtain ⟨tail, ht⟩ := runGates_prefix gs w
  rw [ht, getD_append_left _ _ _ _ hi]

private def shiftIdx (k inOff base j idx : ℕ) : ℕ :=
  if idx < k then inOff + idx
  else if idx < k + j then base + (idx - k)
  else base + j

private def shiftGate (k inOff base j : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shiftIdx k inOff base j)⟩

private def shiftGates (k inOff base : ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | j, g :: rest => shiftGate k inOff base j g :: shiftGates k inOff base (j + 1) rest

private lemma shiftGates_length (k inOff base j : ℕ) (gs : List Gate) :
    (shiftGates k inOff base j gs).length = gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g rest ih => simp [shiftGates, ih]

private lemma shiftGates_append (k inOff base j : ℕ) (gs1 gs2 : List Gate) :
    shiftGates k inOff base j (gs1 ++ gs2) =
      shiftGates k inOff base j gs1 ++ shiftGates k inOff base (j + gs1.length) gs2 := by
  induction gs1 generalizing j with
  | nil => simp [shiftGates]
  | cons g rest ih =>
    simp only [List.cons_append, shiftGates, List.length_cons]
    rw [ih (j + 1)]
    congr 1
    rw [show j + (rest.length + 1) = j + 1 + rest.length by omega]

private lemma shiftGates_monotone2 (k inOff base j : ℕ) (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ shiftGates k inOff base j gs,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing j with
  | nil => intro g hg; simp [shiftGates] at hg
  | cons g rest ih =>
    intro g' hg'
    simp only [shiftGates, List.mem_cons] at hg'
    rcases hg' with rfl | hrest
    · have h := hmono g (List.mem_cons_self ..)
      simpa [shiftGate] using h
    · exact ih (j + 1) (fun x hx => hmono x (List.mem_cons_of_mem g hx)) g' hrest

private lemma runGates_shiftGates (k inOff : ℕ) (gs : List Gate)
    (xSmall wBig : List Bool) (hx : xSmall.length = k)
    (hmatch : ∀ t : ℕ, t < k → wBig.getD (inOff + t) false = xSmall.getD t false)
    (hinOff : inOff + k ≤ wBig.length) :
    ∀ t : ℕ, t < gs.length →
      (runGates (shiftGates k inOff wBig.length 0 gs) wBig).getD (wBig.length + t) false =
        (runGates gs xSmall).getD (k + t) false := by
  induction gs using List.reverseRecOn with
  | nil => intro t ht; simp at ht
  | append_singleton gs g ih =>
    intro t ht
    rw [shiftGates_append, Nat.zero_add, runGates_append, runGates_append]
    simp only [shiftGates, runGates_singleton, stepWire]
    have hlen_big : (runGates (shiftGates k inOff wBig.length 0 gs) wBig).length = wBig.length + gs.length := by
      rw [runGates_length, shiftGates_length]
    have hlen_small : (runGates gs xSmall).length = k + gs.length := by
      rw [runGates_length, hx]
    rw [List.length_append, List.length_singleton] at ht
    by_cases hlt : t < gs.length
    · rw [getD_append_left _ _ _ _ (by omega), getD_append_left _ _ _ _ (by omega)]
      exact ih t hlt
    · have hteq : t = gs.length := by omega
      subst hteq
      rw [getD_append_right _ _ _ _ (by omega), getD_append_right _ _ _ _ (by omega)]
      rw [hlen_big, hlen_small, Nat.sub_self, Nat.sub_self, getD_singleton_zero, getD_singleton_zero]
      simp only [shiftGate, List.map_map]
      congr 1
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, shiftIdx]
      by_cases h1 : idx < k
      · rw [if_pos h1]
        rw [runGates_getD_lt _ _ _ (by omega), runGates_getD_lt _ _ _ (by omega)]
        exact hmatch idx h1
      · rw [if_neg h1]
        by_cases h2 : idx < k + gs.length
        · rw [if_pos h2]
          have := ih (idx - k) (by omega)
          rwa [show k + (idx - k) = idx by omega] at this
        · rw [if_neg h2]
          rw [getD_of_ge _ _ _ (by omega), getD_of_ge _ _ _ (by omega)]

private def copiesGates (k : ℕ) (C : Circuit) (m : ℕ) : ℕ → List Gate
  | 0 => []
  | r + 1 =>
    copiesGates k C m r ++ shiftGates k (r * k) (m * k + r * C.size) 0 C.gates

private lemma copiesGates_length (k : ℕ) (C : Circuit) (m r : ℕ) :
    (copiesGates k C m r).length = r * C.size := by
  induction r with
  | zero => simp [copiesGates]
  | succ r ih =>
    simp only [copiesGates, List.length_append, ih, shiftGates_length, Circuit.size]
    ring

private lemma copiesGates_monotone2 (k : ℕ) (C : Circuit) (m r : ℕ) (hC : Monotone2 C) :
    ∀ g ∈ copiesGates k C m r, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction r with
  | zero => intro g hg; simp [copiesGates] at hg
  | succ r ih =>
    intro g hg
    simp only [copiesGates, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact ih g h1
    · exact shiftGates_monotone2 k (r * k) (m * k + r * C.size) 0 C.gates hC g h2

private def copyOut (k : ℕ) (C : Circuit) (m r : ℕ) : ℕ :=
  if C.output < k then r * k + C.output
  else if C.output < k + C.size then m * k + r * C.size + (C.output - k)
  else m * k + m * C.size + m + 1

private lemma copiesGates_eval (k : ℕ) (C : Circuit) (m : ℕ) (x : Fin (m * k) → Bool)
    (r : ℕ) (hr : r ≤ m) (i : ℕ) (hi : i < r) :
    (runGates (copiesGates k C m r) (List.ofFn x)).getD (copyOut k C m i) false =
      C.eval (List.ofFn (fun j : Fin k => (List.ofFn x).getD (i * k + (j : ℕ)) false)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [copiesGates, runGates_append]
    let wPrev := runGates (copiesGates k C m r) (List.ofFn x)
    have hwPrev_len : wPrev.length = m * k + r * C.size := by
      simp [wPrev, runGates_length, copiesGates_length]
    by_cases hir : i < r
    ·
      unfold copyOut
      by_cases h1 : C.output < k
      · rw [if_pos h1]
        have hlt_in : i * k + C.output < wPrev.length := by
          rw [hwPrev_len]
          have h1' : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
          have h2' : i * k + k = (i + 1) * k := by ring
          omega
        rw [runGates_getD_lt _ _ _ hlt_in]
        have hprev := ih (by omega) hir
        simpa [copyOut, h1, wPrev] using hprev
      · rw [if_neg h1]
        by_cases h2 : C.output < k + C.size
        · rw [if_pos h2]
          have hlt : m * k + i * C.size + (C.output - k) < wPrev.length := by
            rw [hwPrev_len]
            have : (i + 1) * C.size ≤ r * C.size := Nat.mul_le_mul_right C.size (by omega)
            have : i * C.size + C.size ≤ r * C.size := by linarith
            omega
          rw [runGates_getD_lt _ _ _ hlt]
          have hprev := ih (by omega) hir
          simpa [copyOut, h1, h2, wPrev] using hprev
        · rw [if_neg h2]
          have hbig : (runGates (shiftGates k (r * k) (m * k + r * C.size) 0 C.gates) wPrev).length ≤
              m * k + m * C.size + m + 1 := by
            rw [runGates_length, shiftGates_length, hwPrev_len]
            have : (r + 1) * C.size ≤ m * C.size := Nat.mul_le_mul_right C.size hr
            have : r * C.size + C.size ≤ m * C.size := by linarith
            simp only [Circuit.size] at this ⊢; omega
          rw [getD_of_ge _ _ _ hbig]
          simp only [Circuit.eval, wires_eq_runGates]
          rw [getD_of_ge _ _ _ (by rw [runGates_length, List.length_ofFn]; simp only [Circuit.size] at h2; omega)]
    · have hieq : i = r := by omega
      subst hieq
      let z : Fin k → Bool := fun j => (List.ofFn x).getD (i * k + (j : ℕ)) false
      have hxlen : (List.ofFn z).length = k := List.length_ofFn
      have hmatch : ∀ t : ℕ, t < k → wPrev.getD (i * k + t) false = (List.ofFn z).getD t false := by
        intro t ht
        have hlt_in : i * k + t < (List.ofFn x).length := by
          rw [List.length_ofFn]
          have : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k hr
          have : i * k + k ≤ m * k := by linarith
          omega
        rw [show wPrev.getD (i * k + t) false = (List.ofFn x).getD (i * k + t) false from
          runGates_getD_lt _ _ _ hlt_in]
        simp [List.getD, List.getElem?_ofFn, ht, z]
      have hinOff : i * k + k ≤ wPrev.length := by
        rw [hwPrev_len]
        have h1' : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k hr
        have h2' : i * k + k = (i + 1) * k := by ring
        omega
      unfold copyOut
      by_cases h1 : C.output < k
      · rw [if_pos h1]
        have hlt_w : i * k + C.output < wPrev.length := by omega
        rw [runGates_getD_lt _ _ _ hlt_w]
        rw [hmatch C.output h1]
        simp only [Circuit.eval, wires_eq_runGates]
        rw [runGates_getD_lt _ _ _ (by rw [hxlen]; exact h1)]
      · rw [if_neg h1]
        by_cases h2 : C.output < k + C.size
        · rw [if_pos h2]
          have hrun := runGates_shiftGates k (i * k) C.gates (List.ofFn z) wPrev hxlen hmatch hinOff
            (C.output - k) (by simp only [Circuit.size] at h2; omega)
          rw [hwPrev_len] at hrun
          rw [hrun]
          simp only [Circuit.eval, wires_eq_runGates]
          rw [show k + (C.output - k) = C.output by omega]
        · rw [if_neg h2]
          have hbig : (runGates (shiftGates k (i * k) (m * k + i * C.size) 0 C.gates) wPrev).length ≤
              m * k + m * C.size + m + 1 := by
            rw [runGates_length, shiftGates_length, hwPrev_len]
            have : (i + 1) * C.size ≤ m * C.size := Nat.mul_le_mul_right C.size hr
            have : i * C.size + C.size ≤ m * C.size := by linarith
            simp only [Circuit.size] at this ⊢; omega
          rw [getD_of_ge _ _ _ hbig]
          simp only [Circuit.eval, wires_eq_runGates]
          rw [getD_of_ge _ _ _ (by rw [runGates_length, List.length_ofFn]; simp only [Circuit.size] at h2; omega)]

private def orAccWire (base : ℕ) (outs : ℕ → ℕ) : ℕ → ℕ
  | 0 => outs 0
  | t + 1 => base + t

private def orChain (base : ℕ) (outs : ℕ → ℕ) : ℕ → List Gate
  | 0 => []
  | t + 1 => orChain base outs t ++ [⟨GateOp.or, [orAccWire base outs t, outs (t + 1)]⟩]

private lemma orChain_length (base : ℕ) (outs : ℕ → ℕ) (t : ℕ) :
    (orChain base outs t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [orChain, ih]

private lemma orChain_monotone2 (base : ℕ) (outs : ℕ → ℕ) (t : ℕ) :
    ∀ g ∈ orChain base outs t, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction t with
  | zero => intro g hg; simp [orChain] at hg
  | succ t ih =>
    intro g hg
    simp only [orChain, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact ih g h1
    · simp

private lemma orChain_eval (outs : ℕ → ℕ) (w0 : List Bool) (t : ℕ)
    (houts : ∀ j ≤ t, outs j < w0.length ∨ w0.length + t < outs j) :
    (runGates (orChain w0.length outs t) w0).getD (orAccWire w0.length outs t) false =
      decide (∃ j : ℕ, j ≤ t ∧ w0.getD (outs j) false = true) := by
  induction t with
  | zero =>
    simp only [orChain, runGates_nil, orAccWire]
    cases h : w0.getD (outs 0) false
    · symm; rw [decide_eq_false_iff_not]; rintro ⟨j, hj, htrue⟩; rw [show j = 0 by omega] at htrue; rw [h] at htrue; exact Bool.noConfusion htrue
    · symm; rw [decide_eq_true_iff]; exact ⟨0, le_refl 0, h⟩
  | succ t ih =>
    have hacc_succ : orAccWire w0.length outs (t + 1) = w0.length + t := rfl
    rw [hacc_succ]
    simp only [orChain, runGates_append, runGates_singleton, stepWire]
    have hwT_len : (runGates (orChain w0.length outs t) w0).length = w0.length + t := by
      rw [runGates_length, orChain_length]
    rw [getD_append_right _ _ _ _ (by omega), hwT_len, Nat.sub_self, getD_singleton_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    have hih := ih (fun j hj => by
      rcases houts j (by omega) with h | h
      · left; exact h
      · right; omega)
    have hget1 : (runGates (orChain w0.length outs t) w0).getD (orAccWire w0.length outs t) false =
        decide (∃ j : ℕ, j ≤ t ∧ w0.getD (outs j) false = true) := hih
    have hget2 : (runGates (orChain w0.length outs t) w0).getD (outs (t + 1)) false =
        w0.getD (outs (t + 1)) false := by
      rcases houts (t + 1) (le_refl _) with hlt | hgt
      · exact runGates_getD_lt _ _ _ hlt
      · rw [getD_of_ge _ _ _ (by omega), getD_of_ge _ _ _ (by omega)]
    rw [hget1, hget2]
    cases h1 : decide (∃ j : ℕ, j ≤ t ∧ w0.getD (outs j) false = true)
    · cases h2 : w0.getD (outs (t + 1)) false
      · simp only [Bool.false_or]
        symm; rw [decide_eq_false_iff_not]; rintro ⟨j, hj, htrue⟩
        by_cases hjeq : j = t + 1
        · subst hjeq; rw [h2] at htrue; exact Bool.noConfusion htrue
        · rw [decide_eq_false_iff_not] at h1; exact h1 ⟨j, by omega, htrue⟩
      · simp only [Bool.false_or]
        symm; rw [decide_eq_true_iff]; exact ⟨t + 1, le_refl _, h2⟩
    · simp only [Bool.true_or]
      rw [decide_eq_true_iff] at h1
      rcases h1 with ⟨j, hj, htrue⟩
      symm; rw [decide_eq_true_iff]; exact ⟨j, by omega, htrue⟩

private lemma main_proof :
    ∀ (k m S : ℕ) (g : (Fin k → Bool) → Bool),
      1 ≤ m → Monotone g →
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ S ∧ ∀ z : Fin k → Bool, C.eval (List.ofFn z) = g z) →
      Monotone (fun x : Fin (m * k) → Bool =>
        decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)) ∧
      ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ m * S + m - 1 ∧
        ∀ x : Fin (m * k) → Bool,
          M.eval (List.ofFn x) =
            decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true) := by
  intro k m S g hm hg ⟨C, hCmono, hCsize, hCeval⟩
  constructor
  ·
    intro x y hxy
    dsimp only
    have hblk : ∀ (i : Fin m) (j : Fin k),
        (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false ≤ (List.ofFn y).getD ((i : ℕ) * k + (j : ℕ)) false := by
      intro i j
      have hlt : (i : ℕ) * k + (j : ℕ) < m * k := by
        have hi : (i : ℕ) + 1 ≤ m := i.isLt
        have : (i : ℕ) * k + k ≤ m * k := by
          calc (i : ℕ) * k + k = ((i : ℕ) + 1) * k := by ring
            _ ≤ m * k := Nat.mul_le_mul_right k hi
        have hj : (j : ℕ) < k := j.isLt
        omega
      simp only [List.getD, List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
      exact hxy ⟨(i : ℕ) * k + (j : ℕ), hlt⟩
    cases h : decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)
    · exact Bool.false_le _
    · rw [decide_eq_true_iff] at h
      rcases h with ⟨i, hi⟩
      have hgy : g (fun j : Fin k => (List.ofFn y).getD ((i : ℕ) * k + (j : ℕ)) false) = true := by
        have hle := hg (a := fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false)
          (b := fun j : Fin k => (List.ofFn y).getD ((i : ℕ) * k + (j : ℕ)) false) (hblk i)
        rw [hi] at hle
        exact le_antisymm (Bool.le_true _) hle
      have htrue : decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn y).getD ((i : ℕ) * k + (j : ℕ)) false) = true) = true :=
        decide_eq_true ⟨i, hgy⟩
      rw [htrue]
  ·
    let base := m * k + m * C.size
    let outs : ℕ → ℕ := copyOut k C m
    let M : Circuit := {
      gates := copiesGates k C m m ++ orChain base outs (m - 1)
      output := orAccWire base outs (m - 1)
    }
    refine ⟨M, ?_, ?_, ?_⟩
    · intro gate hgate
      simp only [M, List.mem_append] at hgate
      rcases hgate with h1 | h2
      · exact copiesGates_monotone2 k C m m hCmono gate h1
      · exact orChain_monotone2 base outs (m - 1) gate h2
    · change (copiesGates k C m m ++ orChain base outs (m - 1)).length ≤ m * S + m - 1
      rw [List.length_append, copiesGates_length, orChain_length]
      have : m * C.size ≤ m * S := Nat.mul_le_mul_left m hCsize
      omega
    · intro x
      simp only [M, Circuit.eval, wires_eq_runGates, runGates_append]
      let w0 := runGates (copiesGates k C m m) (List.ofFn x)
      have hw0_len : w0.length = base := by
        simp [w0, base, runGates_length, copiesGates_length]
      have houts_range : ∀ j ≤ m - 1, outs j < w0.length ∨ w0.length + (m - 1) < outs j := by
        intro j hj
        rw [hw0_len]
        unfold outs copyOut base
        by_cases h1 : C.output < k
        · rw [if_pos h1]; left
          have hmul : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
          have hadd : j * k + k = (j + 1) * k := by ring
          omega
        · rw [if_neg h1]
          by_cases h2 : C.output < k + C.size
          · rw [if_pos h2]; left
            have hmul : (j + 1) * C.size ≤ m * C.size := Nat.mul_le_mul_right C.size (by omega)
            have hadd : j * C.size + C.size = (j + 1) * C.size := by ring
            omega
          · rw [if_neg h2]; right; omega
      have hor := orChain_eval outs w0 (m - 1) houts_range
      rw [hw0_len] at hor
      rw [hor]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, hj, htrue⟩
        have hjm : j < m := by omega
        have hev : w0.getD (outs j) false =
            g (fun j_1 : Fin k => (List.ofFn x).getD (j * k + (j_1 : ℕ)) false) := by
          rw [← hCeval]
          exact copiesGates_eval k C m x m (le_refl m) j hjm
        exact ⟨⟨j, hjm⟩, hev ▸ htrue⟩
      · rintro ⟨⟨j, hjm⟩, htrue⟩
        have hev : w0.getD (outs j) false =
            g (fun j_1 : Fin k => (List.ofFn x).getD (j * k + (j_1 : ℕ)) false) := by
          rw [← hCeval]
          exact copiesGates_eval k C m x m (le_refl m) j hjm
        exact ⟨j, by omega, hev.symm ▸ htrue⟩

end PEqualNP.Outside.L_clb_610_aux

theorem PEqualNP.Outside.L_clb_610 : ∀ (k m S : ℕ) (g : (Fin k → Bool) → Bool),
  1 ≤ m → Monotone g →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ S ∧ ∀ z : Fin k → Bool, C.eval (List.ofFn z) = g z) →
  Monotone (fun x : Fin (m * k) → Bool =>
    decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)) ∧
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ m * S + m - 1 ∧
    ∀ x : Fin (m * k) → Bool,
      M.eval (List.ofFn x) =
        decide (∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true) := by
  exact PEqualNP.Outside.L_clb_610_aux.main_proof
