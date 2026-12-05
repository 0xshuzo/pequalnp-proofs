import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_467_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

lemma run_nil (w : List Bool) : run [] w = w := rfl

lemma run_append (gs1 gs2 : List Gate) (w : List Bool) :
    run (gs1 ++ gs2) w = run gs2 (run gs1 w) := by
  simp [run, List.foldl_append]

lemma run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  rw [run_append]; rfl

lemma length_run (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

lemma getD_snoc_lt (l : List Bool) (a : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [a]).getD i false = l.getD i false := List.getD_append _ _ _ _ h

lemma getD_snoc_eq (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

lemma getD_snoc_gt (l : List Bool) (a : Bool) (i : ℕ) (h : l.length < i) :
    (l ++ [a]).getD i false = false := List.getD_eq_default _ _ (by simp; omega)

lemma run_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [run_snoc, getD_snoc_lt _ _ _ (by rw [length_run]; omega), ih]

lemma run_getD_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (run gs w).getD i false = false := List.getD_eq_default _ _ (by rw [length_run]; omega)

/-! embedding a circuit at chosen input positions -/

def embIdx (k m : ℕ) (ι : ℕ → ℕ) (j : ℕ) : ℕ := if j < k then ι j else m + (j - k)

def embGate (k m : ℕ) (ι : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (embIdx k m ι)⟩

def readIn (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) : List Bool := (List.range k).map fun j => w.getD (ι j) false

lemma readIn_length (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) : (readIn k ι w).length = k := by simp [readIn]

lemma readIn_getD (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) (j : ℕ) (hj : j < k) :
    (readIn k ι w).getD j false = w.getD (ι j) false := by
  simp [readIn, List.getD_eq_getElem?_getD, hj]

lemma run_emb (k m : ℕ) (ι : ℕ → ℕ) (w : List Bool) (hw : w.length = m) (hι : ∀ j < k, ι j < m)
    (gs : List Gate) : ∀ j, (run (gs.map (embGate k m ι)) w).getD (embIdx k m ι j) false
      = (run gs (readIn k ι w)).getD j false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro j
    simp only [List.map_nil, run_nil, embIdx]
    split_ifs with hj
    · rw [readIn_getD _ _ _ _ hj]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [readIn_length]; omega)]
  | append_singleton gs g ih =>
    intro j
    rw [List.map_append, List.map_singleton, run_snoc, run_snoc]
    have L1 : (run (gs.map (embGate k m ι)) w).length = m + gs.length := by rw [length_run]; simp [hw]
    have L2 : (run gs (readIn k ι w)).length = k + gs.length := by rw [length_run, readIn_length]
    by_cases hj : j < k
    · have e : embIdx k m ι j = ι j := by simp [embIdx, hj]
      rw [e, getD_snoc_lt _ _ _ (by have := hι j hj; omega), getD_snoc_lt _ _ _ (by omega)]
      have := ih j; rw [e] at this; exact this
    · have e : embIdx k m ι j = m + (j - k) := by simp [embIdx, hj]
      rcases lt_trichotomy (j - k) gs.length with h | h | h
      · rw [e, getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        have := ih j; rw [e] at this; exact this
      · have e1 : m + (j - k) = (run (gs.map (embGate k m ι)) w).length := by rw [L1, h]
        have e2 : j = (run gs (readIn k ι w)).length := by rw [L2]; omega
        rw [e, e1, getD_snoc_eq]
        conv_rhs => rw [e2, getD_snoc_eq]
        simp only [embGate, List.map_map]
        congr 2
        funext i
        simp only [Function.comp]
        exact ih i
      · rw [e, getD_snoc_gt _ _ _ (by omega), getD_snoc_gt _ _ _ (by omega)]

lemma embIdx_lt (k m : ℕ) (ι : ℕ → ℕ) (hι : ∀ j < k, ι j < m) (len j : ℕ) (hj : j < k + len) :
    embIdx k m ι j < m + len := by
  unfold embIdx; split_ifs with h
  · have := hι j h; omega
  · omega

/-! monotone gate lists are monotone -/

def Mono (gs : List Gate) : Prop := ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

lemma all_mono (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i, f i ≤ f' i) :
    (l.map f).all id ≤ (l.map f').all id := by
  cases h1 : (l.map f).all id
  · exact Bool.false_le _
  · have h2 : (l.map f').all id = true := by
      rw [List.all_eq_true] at h1 ⊢
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact Bool.le_iff_imp.mp (h a) (h1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rw [h2]

lemma any_mono (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i, f i ≤ f' i) :
    (l.map f).any id ≤ (l.map f').any id := by
  cases h1 : (l.map f).any id
  · exact Bool.false_le _
  · have h2 : (l.map f').any id = true := by
      rw [List.any_eq_true] at h1 ⊢
      obtain ⟨b, hb, hbt⟩ := h1
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ⟨f' a, List.mem_map.mpr ⟨a, ha, rfl⟩, Bool.le_iff_imp.mp (h a) hbt⟩
    rw [h2]

lemma run_mono (gs : List Gate) (hm : Mono gs) (w1 w2 : List Bool) (hl : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false ≤ w2.getD i false) :
    ∀ i, (run gs w1).getD i false ≤ (run gs w2).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => exact hle
  | append_singleton gs g ih =>
    have hm' : Mono gs := fun g' hg' => hm g' (by simp [hg'])
    have ih' := ih hm'
    have hg := (hm g (by simp)).1
    intro i
    rw [run_snoc, run_snoc]
    have L : (run gs w1).length = (run gs w2).length := by rw [length_run, length_run, hl]
    rcases lt_trichotomy i (run gs w1).length with h | h | h
    · rw [getD_snoc_lt _ _ _ h, getD_snoc_lt _ _ _ (by omega)]; exact ih' i
    · rw [h, getD_snoc_eq]; rw [L, getD_snoc_eq]
      rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
      · exact all_mono _ _ _ ih'
      · exact any_mono _ _ _ ih'
    · rw [getD_snoc_gt _ _ _ h]; exact Bool.false_le _


/-! dual rail: inputs x (0..n-1), z (n..2n-1), false (2n), true (2n+1) -/

structure DRS where
  gs : List Gate
  pos : List ℕ
  neg : List ℕ

def drP (n : ℕ) (st : DRS) (i : ℕ) : ℕ := if i < st.pos.length then st.pos.getD i 0 else 2 * n
def drN (n : ℕ) (st : DRS) (i : ℕ) : ℕ := if i < st.pos.length then st.neg.getD i 0 else 2 * n + 1

def drStep (n : ℕ) (st : DRS) (g : Gate) : DRS :=
  match g.op, g.inputs with
  | GateOp.and, [a, b] => ⟨st.gs ++ [⟨GateOp.and, [drP n st a, drP n st b]⟩, ⟨GateOp.or, [drN n st a, drN n st b]⟩],
      st.pos ++ [2 * n + 2 + st.gs.length], st.neg ++ [2 * n + 2 + st.gs.length + 1]⟩
  | GateOp.and, [a] => ⟨st.gs, st.pos ++ [drP n st a], st.neg ++ [drN n st a]⟩
  | GateOp.or, [a, b] => ⟨st.gs ++ [⟨GateOp.or, [drP n st a, drP n st b]⟩, ⟨GateOp.and, [drN n st a, drN n st b]⟩],
      st.pos ++ [2 * n + 2 + st.gs.length], st.neg ++ [2 * n + 2 + st.gs.length + 1]⟩
  | GateOp.or, [a] => ⟨st.gs, st.pos ++ [drP n st a], st.neg ++ [drN n st a]⟩
  | GateOp.not, a :: _ => ⟨st.gs, st.pos ++ [drN n st a], st.neg ++ [drP n st a]⟩
  | GateOp.or, _ => ⟨st.gs, st.pos ++ [2 * n], st.neg ++ [2 * n + 1]⟩
  | _, _ => ⟨st.gs, st.pos ++ [2 * n + 1], st.neg ++ [2 * n]⟩

def drInit (n : ℕ) : DRS := ⟨[], List.range n, (List.range n).map (· + n)⟩

def dr (n : ℕ) (gs : List Gate) : DRS := gs.foldl (drStep n) (drInit n)

def xin (x : List Bool) : List Bool := x ++ x.map (fun b => !b) ++ [false, true]

lemma xin_length (x : List Bool) : (xin x).length = 2 * x.length + 2 := by simp [xin]; omega

lemma xin_F (x : List Bool) : (xin x).getD (2 * x.length) false = false := by
  unfold xin
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp [show 2 * x.length - (x.length + x.length) = 0 by omega]

lemma xin_T (x : List Bool) : (xin x).getD (2 * x.length + 1) false = true := by
  unfold xin
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp [show 2 * x.length + 1 - (x.length + x.length) = 1 by omega]

def OkG (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

structure Inv (n : ℕ) (x : List Bool) (gs : List Gate) (st : DRS) : Prop where
  lp : st.pos.length = n + gs.length
  ln : st.neg.length = n + gs.length
  vp : ∀ i < n + gs.length, st.pos.getD i 0 < 2 * n + 2 + st.gs.length
  vn : ∀ i < n + gs.length, st.neg.getD i 0 < 2 * n + 2 + st.gs.length
  ep : ∀ i < n + gs.length, (run st.gs (xin x)).getD (st.pos.getD i 0) false = (run gs x).getD i false
  en : ∀ i < n + gs.length, (run st.gs (xin x)).getD (st.neg.getD i 0) false = !(run gs x).getD i false
  mo : Mono st.gs
  sz : st.gs.length ≤ 2 * gs.length

lemma inv_init (n : ℕ) (x : List Bool) (hx : x.length = n) : Inv n x [] (drInit n) := by
  refine ⟨by simp [drInit], by simp [drInit], ?_, ?_, ?_, ?_, by simp [Mono, drInit], by simp [drInit]⟩
  · intro i hi; simp [drInit] at *; simp [List.getD_eq_getElem?_getD, hi]; omega
  · intro i hi; simp [drInit] at *; simp [List.getD_eq_getElem?_getD, hi]; omega
  · intro i hi
    simp only [List.length_nil, Nat.add_zero] at hi
    simp only [drInit, run_nil]
    rw [show (List.range n).getD i 0 = i by simp [List.getD_eq_getElem?_getD, hi]]
    simp only [xin, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
  · intro i hi
    simp only [List.length_nil, Nat.add_zero] at hi
    simp only [drInit, run_nil]
    rw [show ((List.range n).map (· + n)).getD i 0 = i + n by simp [List.getD_eq_getElem?_getD, hi]]
    simp only [xin, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, show i + n - x.length = i by omega, hi, hx]

lemma drP_spec (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (st : DRS) (I : Inv n x gs st) (i : ℕ) :
    drP n st i < 2 * n + 2 + st.gs.length ∧ (run st.gs (xin x)).getD (drP n st i) false = (run gs x).getD i false := by
  unfold drP
  split_ifs with h
  · rw [I.lp] at h; exact ⟨I.vp i h, I.ep i h⟩
  · rw [I.lp] at h
    refine ⟨by omega, ?_⟩
    rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), run_getD_ge _ _ _ (by rw [hx]; omega)]
    rw [← hx, xin_F]

lemma drN_spec (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (st : DRS) (I : Inv n x gs st) (i : ℕ) :
    drN n st i < 2 * n + 2 + st.gs.length ∧ (run st.gs (xin x)).getD (drN n st i) false = !(run gs x).getD i false := by
  unfold drN
  split_ifs with h
  · rw [I.lp] at h; exact ⟨I.vn i h, I.en i h⟩
  · rw [I.lp] at h
    refine ⟨by omega, ?_⟩
    rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), run_getD_ge _ _ _ (by rw [hx]; omega)]
    rw [← hx, xin_T]; rfl

/-- extending with no new gates -/
lemma inv_ext0 (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (g : Gate) (st : DRS) (I : Inv n x gs st)
    (p q : ℕ) (hp : p < 2 * n + 2 + st.gs.length) (hq : q < 2 * n + 2 + st.gs.length)
    (ep : (run st.gs (xin x)).getD p false = g.op.eval (g.inputs.map fun i => (run gs x).getD i false))
    (eq : (run st.gs (xin x)).getD q false = !g.op.eval (g.inputs.map fun i => (run gs x).getD i false)) :
    Inv n x (gs ++ [g]) ⟨st.gs, st.pos ++ [p], st.neg ++ [q]⟩ := by
  have L : (run gs x).length = n + gs.length := by rw [length_run, hx]
  refine ⟨by simp [I.lp]; omega, by simp [I.ln]; omega, ?_, ?_, ?_, ?_, I.mo, by simp; have := I.sz; omega⟩
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.lp]; exact h)]; exact I.vp i h
    · rw [List.getD_append_right _ _ _ _ (by rw [I.lp]; exact h)]
      simp [show i - st.pos.length = 0 by rw [I.lp]; omega, hp]
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.ln]; exact h)]; exact I.vn i h
    · rw [List.getD_append_right _ _ _ _ (by rw [I.ln]; exact h)]
      simp [show i - st.neg.length = 0 by rw [I.ln]; omega, hq]
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    rw [run_snoc]
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.lp]; exact h), getD_snoc_lt _ _ _ (by omega)]; exact I.ep i h
    · have hi' : i = (run gs x).length := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [I.lp]; exact h)]
      simp only [show i - st.pos.length = 0 by rw [I.lp]; omega, List.getD_cons_zero]
      rw [hi', getD_snoc_eq]; exact ep
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    rw [run_snoc]
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.ln]; exact h), getD_snoc_lt _ _ _ (by omega)]; exact I.en i h
    · have hi' : i = (run gs x).length := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [I.ln]; exact h)]
      simp only [show i - st.neg.length = 0 by rw [I.ln]; omega, List.getD_cons_zero]
      rw [hi', getD_snoc_eq]; exact eq


lemma inv_ext2 (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (g : Gate) (st : DRS) (I : Inv n x gs st)
    (o1 o2 : GateOp) (ho1 : o1 = GateOp.and ∨ o1 = GateOp.or) (ho2 : o2 = GateOp.and ∨ o2 = GateOp.or)
    (a1 b1 a2 b2 : ℕ) (ha1 : a1 < 2 * n + 2 + st.gs.length) (hb1 : b1 < 2 * n + 2 + st.gs.length)
    (ha2 : a2 < 2 * n + 2 + st.gs.length) (hb2 : b2 < 2 * n + 2 + st.gs.length)
    (h1 : o1.eval ([a1, b1].map fun i => (run st.gs (xin x)).getD i false) = g.op.eval (g.inputs.map fun i => (run gs x).getD i false))
    (h2 : o2.eval ([a2, b2].map fun i => (run st.gs (xin x)).getD i false) = !g.op.eval (g.inputs.map fun i => (run gs x).getD i false)) :
    Inv n x (gs ++ [g]) ⟨st.gs ++ [⟨o1, [a1, b1]⟩, ⟨o2, [a2, b2]⟩], st.pos ++ [2 * n + 2 + st.gs.length],
      st.neg ++ [2 * n + 2 + st.gs.length + 1]⟩ := by
  set ew := run st.gs (xin x) with hew
  have Lw : ew.length = 2 * n + 2 + st.gs.length := by rw [hew, length_run, xin_length, hx]
  have L : (run gs x).length = n + gs.length := by rw [length_run, hx]
  set cv := g.op.eval (g.inputs.map fun i => (run gs x).getD i false) with hcv
  have E : run (st.gs ++ [⟨o1, [a1, b1]⟩, ⟨o2, [a2, b2]⟩]) (xin x)
      = (ew ++ [cv]) ++ [!cv] := by
    rw [show st.gs ++ [⟨o1, [a1, b1]⟩, ⟨o2, [a2, b2]⟩] = (st.gs ++ [⟨o1, [a1, b1]⟩]) ++ [⟨o2, [a2, b2]⟩] by simp,
      run_snoc, run_snoc, ← hew]
    simp only [List.map_cons, List.map_nil] at h1 h2 ⊢
    rw [h1, getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega), h2]
  have keep : ∀ j < ew.length, ((ew ++ [cv]) ++ [!cv]).getD j false = ew.getD j false := by
    intro j hj; rw [getD_snoc_lt _ _ _ (by simp; omega), getD_snoc_lt _ _ _ hj]
  refine ⟨by simp [I.lp]; omega, by simp [I.ln]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only; simp only [List.length_append, List.length_singleton] at hi ⊢
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.lp]; exact h)]; have := I.vp i h; omega
    · rw [List.getD_append_right _ _ _ _ (by rw [I.lp]; exact h)]
      simp [show i - st.pos.length = 0 by rw [I.lp]; omega]
  · intro i hi; dsimp only; simp only [List.length_append, List.length_singleton] at hi ⊢
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [I.ln]; exact h)]; have := I.vn i h; omega
    · rw [List.getD_append_right _ _ _ _ (by rw [I.ln]; exact h)]
      simp [show i - st.neg.length = 0 by rw [I.ln]; omega]; omega
  · intro i hi; dsimp only; simp only [List.length_append, List.length_singleton] at hi
    rw [E, run_snoc]
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append st.pos _ 0 i (by rw [I.lp]; exact h), keep _ (by rw [Lw]; exact I.vp i h),
        getD_snoc_lt (run gs x) _ i (by omega)]; exact I.ep i h
    · have hi' : i = (run gs x).length := by omega
      rw [List.getD_append_right st.pos _ 0 i (by rw [I.lp]; exact h)]
      simp only [show i - st.pos.length = 0 by rw [I.lp]; omega, List.getD_cons_zero]
      rw [← Lw, getD_snoc_lt (ew ++ [cv]) _ _ (by simp), getD_snoc_eq, hi', getD_snoc_eq]
  · intro i hi; dsimp only; simp only [List.length_append, List.length_singleton] at hi
    rw [E, run_snoc]
    rcases Nat.lt_or_ge i (n + gs.length) with h | h
    · rw [List.getD_append st.neg _ 0 i (by rw [I.ln]; exact h), keep _ (by rw [Lw]; exact I.vn i h),
        getD_snoc_lt (run gs x) _ i (by omega)]; exact I.en i h
    · have hi' : i = (run gs x).length := by omega
      rw [List.getD_append_right st.neg _ 0 i (by rw [I.ln]; exact h)]
      simp only [show i - st.neg.length = 0 by rw [I.ln]; omega, List.getD_cons_zero]
      rw [show 2 * n + 2 + st.gs.length + 1 = (ew ++ [cv]).length by simp [Lw], getD_snoc_eq, hi', getD_snoc_eq]
  · intro g' hg'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with hg' | hg' | hg'
    · exact I.mo g' hg'
    · subst hg'; exact ⟨ho1, by simp⟩
    · subst hg'; exact ⟨ho2, by simp⟩
  · simp; have := I.sz; omega

lemma inv_step (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (g : Gate) (hg : OkG g) (st : DRS)
    (I : Inv n x gs st) : Inv n x (gs ++ [g]) (drStep n st g) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen
  have P := drP_spec n x hx gs st I
  have N := drN_spec n x hx gs st I
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact inv_ext0 n x hx gs _ st I _ _ (by omega) (by omega)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_T]; rfl)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_F]; rfl)
    · exact inv_ext0 n x hx gs _ st I _ _ (P a).1 (N a).1
        (by rw [(P a).2]; simp [GateOp.eval]) (by rw [(N a).2]; simp [GateOp.eval])
    · exact inv_ext2 n x hx gs _ st I _ _ (Or.inl rfl) (Or.inr rfl) _ _ _ _ (P a).1 (P b).1 (N a).1 (N b).1
        (by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id]; rw [(P a).2, (P b).2]) (by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id]; rw [(N a).2, (N b).2]; cases (run gs x).getD a false <;> cases (run gs x).getD b false <;> rfl)
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact inv_ext0 n x hx gs _ st I _ _ (by omega) (by omega)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_F]; rfl)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_T]; rfl)
    · exact inv_ext0 n x hx gs _ st I _ _ (P a).1 (N a).1
        (by rw [(P a).2]; simp [GateOp.eval]) (by rw [(N a).2]; simp [GateOp.eval])
    · exact inv_ext2 n x hx gs _ st I _ _ (Or.inr rfl) (Or.inl rfl) _ _ _ _ (P a).1 (P b).1 (N a).1 (N b).1
        (by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id]; rw [(P a).2, (P b).2]) (by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id]; rw [(N a).2, (N b).2]; cases (run gs x).getD a false <;> cases (run gs x).getD b false <;> rfl)
    · simp at hlen
  · rcases ins with _ | ⟨a, rest⟩
    · exact inv_ext0 n x hx gs _ st I _ _ (by omega) (by omega)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_T]; rfl)
        (by rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), ← hx, xin_F]; rfl)
    · exact inv_ext0 n x hx gs _ st I _ _ (N a).1 (P a).1
        (by rw [(N a).2]; simp [GateOp.eval]) (by rw [(P a).2]; simp [GateOp.eval])

lemma inv_dr (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (hg : ∀ g ∈ gs, OkG g) :
    Inv n x gs (dr n gs) := by
  induction gs using List.reverseRecOn with
  | nil => exact inv_init n x hx
  | append_singleton gs g ih =>
    have := ih (fun g' hg' => hg g' (by simp [hg']))
    rw [dr, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step n x hx gs g (hg g (by simp)) _ this

def drCirc (n : ℕ) (C : Circuit) : Circuit :=
  ⟨(dr n C.gates).gs, if C.output < (dr n C.gates).pos.length then (dr n C.gates).pos.getD C.output 0 else 2 * n⟩

lemma drCirc_spec (n : ℕ) (C : Circuit) (hC : FanInTwo C) (x : List Bool) (hx : x.length = n) :
    (run (drCirc n C).gates (xin x)).getD (drCirc n C).output false = C.eval x := by
  have I := inv_dr n x hx C.gates (fun g hg => by
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1)
  unfold Circuit.eval drCirc
  rw [wires_eq]
  simp only
  split_ifs with h
  · rw [I.lp] at h; exact I.ep _ h
  · rw [I.lp] at h
    rw [run_getD_lt _ _ _ (by rw [xin_length]; omega), run_getD_ge _ _ _ (by rw [hx]; omega), ← hx, xin_F]

lemma drCirc_mono (n : ℕ) (C : Circuit) (hC : FanInTwo C) : Mono (drCirc n C).gates := by
  have I := inv_dr n (List.replicate n false) (by simp) C.gates (fun g hg => by
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1)
  exact I.mo

lemma drCirc_size (n : ℕ) (C : Circuit) (hC : FanInTwo C) : (drCirc n C).gates.length ≤ 2 * C.size := by
  have I := inv_dr n (List.replicate n false) (by simp) C.gates (fun g hg => by
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1)
  exact I.sz

lemma drCirc_out (n : ℕ) (C : Circuit) (hC : FanInTwo C) :
    (drCirc n C).output < 2 * n + 2 + (drCirc n C).gates.length := by
  have I := inv_dr n (List.replicate n false) (by simp) C.gates (fun g hg => by
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1)
  unfold drCirc; simp only
  split_ifs with h
  · rw [I.lp] at h; exact I.vp _ h
  · omega


/-! threshold counters -/

def pairG (b a : ℕ) (c : List ℕ) (j : ℕ) : List Gate :=
  [⟨GateOp.and, [a, c.getD j 0]⟩, ⟨GateOp.or, [c.getD (j + 1) 0, b + 1 + 2 * j]⟩]

def stepG (b a : ℕ) (c : List ℕ) (r : ℕ) : List Gate :=
  [⟨GateOp.or, [c.getD 0 0, a]⟩] ++ (List.range r).flatMap (pairG b a c)

lemma stepG_len (b a : ℕ) (c : List ℕ) (r : ℕ) : (stepG b a c r).length = 2 * r + 1 := by
  induction r with
  | zero => simp [stepG]
  | succ r ih =>
    simp only [stepG, List.range_succ, List.flatMap_append, List.length_append, List.length_singleton,
      List.flatMap_singleton] at ih ⊢
    simp [pairG]; omega

lemma stepG_mono (b a : ℕ) (c : List ℕ) (r : ℕ) : Mono (stepG b a c r) := by
  intro g hg
  simp only [stepG, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range, pairG,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | ⟨j, _, rfl | rfl⟩ <;> simp

lemma stepG_val (w : List Bool) (a : ℕ) (c : List ℕ) (r : ℕ) (ha : a < w.length)
    (hc : ∀ j, c.getD j 0 < w.length) :
    (∀ i < w.length, (run (stepG w.length a c r) w).getD i false = w.getD i false) ∧
    (run (stepG w.length a c r) w).getD w.length false = (w.getD (c.getD 0 0) false || w.getD a false) ∧
    (∀ j < r, (run (stepG w.length a c r) w).getD (w.length + 2 + 2 * j) false =
      (w.getD (c.getD (j + 1) 0) false || (w.getD a false && w.getD (c.getD j 0) false))) := by
  induction r with
  | zero =>
    refine ⟨fun i hi => run_getD_lt _ _ _ hi, ?_, fun j hj => absurd hj (by omega)⟩
    simp only [stepG, List.range_zero, List.flatMap_nil, List.append_nil]
    rw [show ([⟨GateOp.or, [c.getD 0 0, a]⟩] : List Gate) = [] ++ [⟨GateOp.or, [c.getD 0 0, a]⟩] from rfl,
      run_snoc, run_nil, getD_snoc_eq]
    simp [GateOp.eval]
  | succ r ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    set W := run (stepG w.length a c r) w with hW
    have LW : W.length = w.length + 2 * r + 1 := by rw [hW, length_run, stepG_len]; omega
    have E : run (stepG w.length a c (r + 1)) w = (W ++ [W.getD a false && W.getD (c.getD r 0) false]) ++
        [W.getD (c.getD (r + 1) 0) false || (W.getD a false && W.getD (c.getD r 0) false)] := by
      have : stepG w.length a c (r + 1) = (stepG w.length a c r ++ [⟨GateOp.and, [a, c.getD r 0]⟩]) ++
          [⟨GateOp.or, [c.getD (r + 1) 0, w.length + 1 + 2 * r]⟩] := by
        simp [stepG, List.range_succ, List.flatMap_append, pairG]
      rw [this, run_snoc, run_snoc, ← hW]
      simp only [List.map_cons, List.map_nil]
      rw [getD_snoc_lt W _ (c.getD (r + 1) 0) (by have := hc (r + 1); omega),
        show w.length + 1 + 2 * r = W.length by omega, getD_snoc_eq]
      simp [GateOp.eval]
    have keep : ∀ i < W.length, (run (stepG w.length a c (r + 1)) w).getD i false = W.getD i false := by
      intro i hi; rw [E, getD_snoc_lt _ _ _ (by simp; omega), getD_snoc_lt _ _ _ hi]
    have Wa : W.getD a false = w.getD a false := i1 a ha
    have Wc : ∀ j, W.getD (c.getD j 0) false = w.getD (c.getD j 0) false := fun j => i1 _ (hc j)
    refine ⟨fun i hi => by rw [keep i (by omega)]; exact i1 i hi, by rw [keep _ (by omega)]; exact i2, ?_⟩
    intro j hj
    rcases Nat.lt_or_ge j r with h | h
    · rw [keep _ (by omega)]; exact i3 j h
    · have hj' : j = r := by omega
      subst hj'
      rw [E, show w.length + 2 + 2 * j = (W ++ [W.getD a false && W.getD (c.getD j 0) false]).length by simp; omega,
        getD_snoc_eq, Wa, Wc, Wc]

def cnt (l : List Bool) : ℕ := l.count true

structure ThS where
  gs : List Gate
  cells : List ℕ

def thStep (b0 t : ℕ) (st : ThS) (a : ℕ) : ThS :=
  ⟨st.gs ++ stepG (b0 + st.gs.length) a st.cells (t - 1),
   (List.range t).map fun j => b0 + st.gs.length + 2 * j⟩

def thRun (b0 t F : ℕ) (L : List ℕ) : ThS := L.foldl (thStep b0 t) ⟨[], List.replicate t F⟩

/-- the threshold block: gates appended after `b0` wires, and its output wire. -/
def thGates (b0 t F : ℕ) (L : List ℕ) : List Gate := (thRun b0 t F L).gs
def thOut (b0 t F : ℕ) (L : List ℕ) : ℕ := (thRun b0 t F L).cells.getD (t - 1) 0

structure ThInv (w0 : List Bool) (t : ℕ) (L : List ℕ) (st : ThS) : Prop where
  len : st.gs.length = L.length * (2 * t - 1)
  cl : st.cells.length = t
  lt : ∀ j, st.cells.getD j 0 < w0.length + st.gs.length
  val : ∀ j < t, (run st.gs w0).getD (st.cells.getD j 0) false = decide (j + 1 ≤ cnt (L.map fun a => w0.getD a false))
  mo : Mono st.gs

lemma thInv_run (w0 : List Bool) (t F : ℕ) (ht : 1 ≤ t) (hF : F < w0.length) (hFv : w0.getD F false = false)
    (L : List ℕ) (hL : ∀ a ∈ L, a < w0.length) : ThInv w0 t L (thRun w0.length t F L) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [thRun], by simp [thRun], ?_, ?_, by simp [thRun, Mono]⟩
    · intro j; simp only [thRun, List.foldl_nil, List.length_nil, Nat.add_zero]
      rw [List.getD_eq_getElem?_getD]
      rcases Nat.lt_or_ge j t with h | h
      · simp [h, hF]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp; omega
    · intro j hj; simp only [thRun, List.foldl_nil, run_nil]
      rw [show (List.replicate t F).getD j 0 = F by simp [List.getD_eq_getElem?_getD, hj], hFv]
      simp [cnt]
  | append_singleton L a ih =>
    have I := ih (fun a' h' => hL a' (by simp [h']))
    have haL : a < w0.length := hL a (by simp)
    rw [thRun, List.foldl_append, List.foldl_cons, List.foldl_nil, ← thRun]
    set st := thRun w0.length t F L
    set W := run st.gs w0 with hW
    have LW : W.length = w0.length + st.gs.length := by rw [hW, length_run]
    have hc : ∀ j, st.cells.getD j 0 < W.length := fun j => by rw [LW]; exact I.lt j
    obtain ⟨v1, v2, v3⟩ := stepG_val W a st.cells (t - 1) (by omega) hc
    rw [LW] at v1 v2 v3
    have cntA : ∀ k, decide (k + 1 ≤ cnt ((L ++ [a]).map fun a => w0.getD a false)) =
        (decide (k + 1 ≤ cnt (L.map fun a => w0.getD a false)) ||
          (w0.getD a false && decide (k ≤ cnt (L.map fun a => w0.getD a false)))) := by
      intro k
      simp only [cnt, List.map_append, List.map_singleton, List.count_append, List.count_singleton]
      cases w0.getD a false <;> simp <;> omega
    have Wa : W.getD a false = w0.getD a false := by rw [hW]; exact run_getD_lt _ _ _ haL
    refine ⟨?_, by simp [thStep], ?_, ?_, ?_⟩
    · simp only [thStep, List.length_append, stepG_len, I.len, List.length_append, List.length_singleton]
      have : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
      rw [this]; ring
    · intro j
      simp only [thStep, List.length_append, stepG_len]
      rw [List.getD_eq_getElem?_getD]
      rcases Nat.lt_or_ge j t with h | h
      · simp [h]; omega
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · intro j hj
      simp only [thStep]
      rw [show ((List.range t).map fun j => w0.length + st.gs.length + 2 * j).getD j 0 = w0.length + st.gs.length + 2 * j by
        simp [List.getD_eq_getElem?_getD, hj]]
      rw [run_append, ← hW]
      rcases j with _ | j
      · rw [Nat.mul_zero, Nat.add_zero, v2, cntA, I.val 0 (by omega), Wa]
        cases w0.getD a false <;> simp [cnt]
      · rw [show w0.length + st.gs.length + 2 * (j + 1) = w0.length + st.gs.length + 2 + 2 * j by ring,
          v3 j (by omega), cntA, I.val (j + 1) hj, I.val j (by omega), Wa]
    · intro g hg
      simp only [thStep, List.mem_append] at hg
      rcases hg with hg | hg
      · exact I.mo g hg
      · exact stepG_mono _ _ _ _ g hg

lemma th_spec (w0 : List Bool) (t F : ℕ) (ht : 1 ≤ t) (hF : F < w0.length) (hFv : w0.getD F false = false)
    (L : List ℕ) (hL : ∀ a ∈ L, a < w0.length) :
    (thGates w0.length t F L).length = L.length * (2 * t - 1) ∧
    thOut w0.length t F L < w0.length + (thGates w0.length t F L).length ∧
    (run (thGates w0.length t F L) w0).getD (thOut w0.length t F L) false =
      decide (t ≤ cnt (L.map fun a => w0.getD a false)) ∧
    Mono (thGates w0.length t F L) := by
  have I := thInv_run w0 t F ht hF hFv L hL
  refine ⟨I.len, I.lt _, ?_, I.mo⟩
  have := I.val (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at this
  exact this


/-! many thresholds, flat gate blocks, embedded copies -/

def thMany (b0 F : ℕ) (jobs : List (ℕ × List ℕ)) : List Gate × List ℕ :=
  jobs.foldl (fun acc jb => (acc.1 ++ thGates (b0 + acc.1.length) jb.1 F jb.2,
    acc.2 ++ [thOut (b0 + acc.1.length) jb.1 F jb.2])) ([], [])

def jobCost (jobs : List (ℕ × List ℕ)) : ℕ := (jobs.map fun jb => jb.2.length * (2 * jb.1 - 1)).sum

lemma thMany_spec (w0 : List Bool) (F : ℕ) (hF : F < w0.length) (hFv : w0.getD F false = false)
    (jobs : List (ℕ × List ℕ)) (hj : ∀ jb ∈ jobs, 1 ≤ jb.1 ∧ ∀ a ∈ jb.2, a < w0.length) :
    (thMany w0.length F jobs).1.length = jobCost jobs ∧
    (thMany w0.length F jobs).2.length = jobs.length ∧
    (∀ k < jobs.length, (thMany w0.length F jobs).2.getD k 0 < w0.length + (thMany w0.length F jobs).1.length ∧
      (run (thMany w0.length F jobs).1 w0).getD ((thMany w0.length F jobs).2.getD k 0) false =
        decide ((jobs.getD k (0, [])).1 ≤ cnt ((jobs.getD k (0, [])).2.map fun a => w0.getD a false))) ∧
    Mono (thMany w0.length F jobs).1 := by
  induction jobs using List.reverseRecOn with
  | nil => simp [thMany, jobCost, Mono]
  | append_singleton jobs jb ih =>
    obtain ⟨l1, l2, v, mo⟩ := ih (fun j h => hj j (by simp [h]))
    obtain ⟨ht, hL⟩ := hj jb (by simp)
    rw [thMany, List.foldl_append, List.foldl_cons, List.foldl_nil, ← thMany]
    set acc := thMany w0.length F jobs
    set W := run acc.1 w0 with hW
    have LW : W.length = w0.length + acc.1.length := by rw [hW, length_run]
    have keepW : ∀ i < w0.length, W.getD i false = w0.getD i false := fun i hi => run_getD_lt _ _ _ hi
    obtain ⟨t1, t2, t3, t4⟩ := th_spec W jb.1 F ht (by omega) (by rw [keepW F hF]; exact hFv) jb.2
      (fun a h => by have := hL a h; omega)
    rw [LW] at t1 t2 t3 t4
    refine ⟨?_, by simp [l2], ?_, ?_⟩
    · rw [List.length_append, t1, l1]
      simp [jobCost]
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rw [run_append, ← hW]
      rcases Nat.lt_or_ge k jobs.length with h | h
      · rw [List.getD_append _ _ _ _ (by rw [l2]; exact h), List.getD_append _ _ _ _ h]
        obtain ⟨b1, b2⟩ := v k h
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [run_getD_lt _ _ _ (by rw [LW]; exact b1), b2]
      · have hk' : k = jobs.length := by omega
        subst hk'
        rw [List.getD_append_right _ _ _ _ (by rw [l2]), l2, Nat.sub_self, List.getD_append_right _ _ _ _ le_rfl,
          Nat.sub_self]
        simp only [List.getD_cons_zero]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [t3, List.map_congr_left (fun a ha => keepW a (hL a ha))]
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact mo g hg
      · exact t4 g hg

/-- a block of gates each reading only wires that already exist -/
lemma flat_val (w : List Bool) (G : List Gate) (hG : ∀ g ∈ G, ∀ i ∈ g.inputs, i < w.length) :
    ∀ k < G.length, (run G w).getD (w.length + k) false =
      (G.getD k ⟨GateOp.and, []⟩).op.eval ((G.getD k ⟨GateOp.and, []⟩).inputs.map fun i => w.getD i false) := by
  induction G using List.reverseRecOn with
  | nil => intro k hk; simp at hk
  | append_singleton G g ih =>
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [run_snoc]
    have LW : (run G w).length = w.length + G.length := length_run _ _
    have rd : ∀ g' ∈ G ++ [g], (g'.inputs.map fun i => (run G w).getD i false) = g'.inputs.map fun i => w.getD i false :=
      fun g' hg' => List.map_congr_left (fun i hi => run_getD_lt _ _ _ (hG g' hg' i hi))
    rcases Nat.lt_or_ge k G.length with h | h
    · rw [getD_snoc_lt _ _ _ (by omega), ih (fun g' h' => hG g' (by simp [h'])) k h,
        List.getD_append _ _ _ _ h]
    · have hk' : k = G.length := by omega
      subst hk'
      rw [← LW, getD_snoc_eq, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [rd g (by simp)]


def copies (k m0 D : ℕ) (EG : List Gate) (ι : ℕ → ℕ → ℕ) (N : ℕ) : List Gate :=
  (List.range N).flatMap fun c => EG.map (embGate k (m0 + c * D) (ι c))

lemma readIn_congr (k : ℕ) (ι : ℕ → ℕ) (w w' : List Bool) (h : ∀ j < k, w.getD (ι j) false = w'.getD (ι j) false) :
    readIn k ι w = readIn k ι w' := by
  unfold readIn; apply List.map_congr_left; intro j hj; exact h j (by simpa using hj)

lemma copies_spec (k m0 : ℕ) (EG : List Gate) (ι : ℕ → ℕ → ℕ) (eo : ℕ) (heo : eo < k + EG.length)
    (w0 : List Bool) (hw : w0.length = m0) (hι : ∀ c j, j < k → ι c j < m0) (hm : Mono EG) (N : ℕ) :
    (copies k m0 EG.length EG ι N).length = N * EG.length ∧
    (∀ c < N, embIdx k (m0 + c * EG.length) (ι c) eo < m0 + N * EG.length ∧
      (run (copies k m0 EG.length EG ι N) w0).getD (embIdx k (m0 + c * EG.length) (ι c) eo) false =
        (run EG (readIn k (ι c) w0)).getD eo false) ∧
    Mono (copies k m0 EG.length EG ι N) := by
  induction N with
  | zero => simp [copies, Mono]
  | succ N ih =>
    obtain ⟨l1, v, mo⟩ := ih
    have split : copies k m0 EG.length EG ι (N + 1) = copies k m0 EG.length EG ι N ++
        EG.map (embGate k (m0 + N * EG.length) (ι N)) := by
      simp [copies, List.range_succ, List.flatMap_append]
    set W := run (copies k m0 EG.length EG ι N) w0 with hW
    have LW : W.length = m0 + N * EG.length := by rw [hW, length_run, l1, hw]
    have keepW : ∀ i < m0, W.getD i false = w0.getD i false := fun i hi => run_getD_lt _ _ _ (by omega)
    have LE : (EG.map (embGate k (m0 + N * EG.length) (ι N))).length = EG.length := by simp
    refine ⟨by rw [split, List.length_append, l1, LE]; ring, ?_, ?_⟩
    · intro c hc
      rw [split, run_append, ← hW]
      rcases Nat.lt_or_ge c N with h | h
      · obtain ⟨b1, b2⟩ := v c h
        refine ⟨by nlinarith, ?_⟩
        rw [run_getD_lt _ _ _ (by rw [LW]; exact b1), b2]
      · have hc' : c = N := by omega
        subst hc'
        have hb := embIdx_lt k (m0 + c * EG.length) (ι c) (fun j hj => by have := hι c j hj; omega) EG.length eo heo
        refine ⟨by nlinarith, ?_⟩
        rw [run_emb k (m0 + c * EG.length) (ι c) W LW (fun j hj => by have := hι c j hj; omega) EG eo]
        rw [readIn_congr k (ι c) W w0 (fun j hj => keepW _ (hι c j hj))]
    · intro g hg
      rw [split, List.mem_append] at hg
      rcases hg with hg | hg
      · exact mo g hg
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact ⟨(hm g' hg').1, by simp [embGate, (hm g' hg').2]⟩

lemma dr_le (n : ℕ) (C : Circuit) (hC : FanInTwo C) (u y : List Bool) (hu : u.length = 2 * n + 2) (hy : y.length = n)
    (h : ∀ i < 2 * n + 2, u.getD i false ≤ (xin y).getD i false) :
    (run (drCirc n C).gates u).getD (drCirc n C).output false ≤ C.eval y := by
  rw [← drCirc_spec n C hC y hy]
  refine run_mono _ (drCirc_mono n C hC) u (xin y) (by rw [hu, xin_length, hy]) ?_ _
  intro i
  rcases Nat.lt_or_ge i (2 * n + 2) with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]; exact Bool.false_le _

lemma dr_ge (n : ℕ) (C : Circuit) (hC : FanInTwo C) (u y : List Bool) (hu : u.length = 2 * n + 2) (hy : y.length = n)
    (h : ∀ i < 2 * n + 2, (xin y).getD i false ≤ u.getD i false) :
    C.eval y ≤ (run (drCirc n C).gates u).getD (drCirc n C).output false := by
  rw [← drCirc_spec n C hC y hy]
  refine run_mono _ (drCirc_mono n C hC) (xin y) u (by rw [hu, xin_length, hy]) ?_ _
  intro i
  rcases Nat.lt_or_ge i (2 * n + 2) with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by rw [xin_length]; omega)]; exact Bool.false_le _

lemma xin_getD (y : List Bool) (i : ℕ) : (xin y).getD i false =
    if i < y.length then y.getD i false else if i < 2 * y.length then !(y.getD (i - y.length) false)
    else if i = 2 * y.length + 1 then true else false := by
  unfold xin
  simp only [List.append_assoc]
  split_ifs with h1 h2 h3
  · rw [List.getD_append _ _ _ _ h1]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; simp
  · subst h3
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show 2 * y.length + 1 - y.length - y.length = 1 by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    rw [List.length_map]
    rcases Nat.lt_or_ge (i - y.length - y.length) 2 with h | h
    · have h0 : i - y.length - y.length = 0 := by omega
      rw [h0]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma cntF (p : ℕ → Prop) [DecidablePred p] (g : ℕ → Bool) (n : ℕ) :
    cnt (((List.range n).filter (fun a => decide (p a))).map g) = ((Finset.range n).filter (fun a => p a ∧ g a = true)).card := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, cnt, List.count_append, ← cnt, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n <;> by_cases hg : g n = true
    · simp [hp, hg, cnt]
    · simp [hp, hg, cnt]
    · simp [hp, hg, cnt]
    · simp [hp, hg, cnt]


/-! the construction -/

def L1 (n i j : ℕ) : List ℕ := if i ≤ j then (List.range n).filter (fun a => decide (a ≠ i ∧ a ≠ j)) else []
def jobs1 (n e : ℕ) : List (ℕ × List ℕ) := (List.range (n * n)).map fun k => (e, L1 n (k / n) (k % n))
def G0 : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]
def R1 (n e : ℕ) : List Gate × List ℕ := thMany (n + 2) n (jobs1 n e)
def Tw (n e i j : ℕ) : ℕ := (R1 n e).2.getD (min i j * n + max i j) 0
def b2 (n e : ℕ) : ℕ := n + 2 + (R1 n e).1.length
def G2 (n e : ℕ) : List Gate := (List.range (n * n)).map fun k => ⟨GateOp.and, [k % n, Tw n e (k / n) (k % n)]⟩
def b3 (n e : ℕ) : ℕ := b2 n e + n * n
def jobs3 (n e : ℕ) : List (ℕ × List ℕ) :=
  (List.range n).map fun i => (1, ((List.range n).filter (fun j => decide (j ≠ i))).map fun j => b2 n e + i * n + j)
def R3 (n e : ℕ) : List Gate × List ℕ := thMany (b3 n e) n (jobs3 n e)
def PZ (n e i : ℕ) : ℕ := (R3 n e).2.getD i 0
def b4 (n e : ℕ) : ℕ := b3 n e + (R3 n e).1.length
def ιc (n e c q : ℕ) : ℕ :=
  if q < n then (if c = 0 then q else if q = c - 1 then n else q)
  else if q < 2 * n then (if c = 0 then PZ n e (q - n) else if q - n = c - 1 then Tw n e (q - n) (q - n) else Tw n e (q - n) (c - 1))
  else if q = 2 * n then n else n + 1
def G4 (n e : ℕ) (C : Circuit) : List Gate :=
  copies (2 * n + 2) (b4 n e) (drCirc n C).gates.length (drCirc n C).gates (ιc n e) (n + 1)
def Vw (n e : ℕ) (C : Circuit) (c : ℕ) : ℕ :=
  embIdx (2 * n + 2) (b4 n e + c * (drCirc n C).gates.length) (ιc n e c) (drCirc n C).output
def b5 (n e : ℕ) (C : Circuit) : ℕ := b4 n e + (n + 1) * (drCirc n C).gates.length
def L5 (n e : ℕ) (C : Circuit) : List ℕ := (List.range n).map fun j => Vw n e C (j + 1)
def G5 (n e : ℕ) (C : Circuit) : List Gate := thGates (b5 n e C) (n - e) n (L5 n e C)
def o5 (n e : ℕ) (C : Circuit) : ℕ := thOut (b5 n e C) (n - e) n (L5 n e C)
def b6 (n e : ℕ) (C : Circuit) : ℕ := b5 n e C + (G5 n e C).length
def G6 (n e : ℕ) (C : Circuit) : List Gate := thGates (b6 n e C) 1 n [Vw n e C 0, o5 n e C]
def o6 (n e : ℕ) (C : Circuit) : ℕ := thOut (b6 n e C) 1 n [Vw n e C 0, o5 n e C]
def build (n e : ℕ) (C : Circuit) : Circuit :=
  ⟨G0 ++ (R1 n e).1 ++ G2 n e ++ (R3 n e).1 ++ G4 n e C ++ G5 n e C ++ G6 n e C, o6 n e C⟩

lemma L1_lt (n i j : ℕ) : ∀ a ∈ L1 n i j, a < n := by
  intro a ha; unfold L1 at ha; split_ifs at ha
  · simp at ha; exact ha.1
  · simp at ha

lemma jobs1_ok (n e : ℕ) (he : 1 ≤ e) : ∀ jb ∈ jobs1 n e, 1 ≤ jb.1 ∧ ∀ a ∈ jb.2, a < n := by
  intro jb hjb; simp only [jobs1, List.mem_map] at hjb
  obtain ⟨k, _, rfl⟩ := hjb; exact ⟨he, L1_lt n _ _⟩

lemma jobs3_ok (n e : ℕ) : ∀ jb ∈ jobs3 n e, 1 ≤ jb.1 ∧ ∀ a ∈ jb.2, a < b3 n e := by
  intro jb hjb; simp only [jobs3, List.mem_map] at hjb
  obtain ⟨i, hi, rfl⟩ := hjb
  refine ⟨le_rfl, ?_⟩
  intro a ha; simp only [List.mem_map, List.mem_filter, List.mem_range] at ha hi
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := ha
  unfold b3; nlinarith

lemma R1_len (n e : ℕ) (he : 1 ≤ e) : (R1 n e).1.length = jobCost (jobs1 n e) := by
  have := (thMany_spec (List.replicate (n + 2) false) n (by simp) (by simp [List.getD_eq_getElem?_getD])
    (jobs1 n e) (fun jb h => ⟨(jobs1_ok n e he jb h).1, fun a ha => by simp; have := (jobs1_ok n e he jb h).2 a ha; omega⟩)).1
  simpa [R1] using this

lemma R3_len (n e : ℕ) : (R3 n e).1.length = jobCost (jobs3 n e) := by
  have := (thMany_spec (List.replicate (b3 n e) false) n (by simp [b3, b2]; omega) (by simp [List.getD_eq_getElem?_getD])
    (jobs3 n e) (fun jb h => ⟨(jobs3_ok n e jb h).1, fun a ha => by simp; exact (jobs3_ok n e jb h).2 a ha⟩)).1
  simpa [R3] using this


lemma getD_lt_of (l : List ℕ) (B k : ℕ) (hB : 0 < B) (h : ∀ k < l.length, l.getD k 0 < B) : l.getD k 0 < B := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · exact h k hk
  · rw [List.getD_eq_default _ _ hk]; exact hB

lemma Tw_lt (n e : ℕ) (he : 1 ≤ e) (i j : ℕ) : Tw n e i j < b2 n e := by
  have S := thMany_spec (List.replicate (n + 2) false) n (by simp) (by simp [List.getD_eq_getElem?_getD])
    (jobs1 n e) (fun jb h => ⟨(jobs1_ok n e he jb h).1, fun a ha => by simp; have := (jobs1_ok n e he jb h).2 a ha; omega⟩)
  simp only [List.length_replicate] at S
  unfold Tw b2 R1
  exact getD_lt_of _ _ _ (by omega) (fun k hk => by rw [S.2.1] at hk; exact (S.2.2.1 k hk).1)

lemma PZ_lt (n e i : ℕ) : PZ n e i < b4 n e := by
  have S := thMany_spec (List.replicate (b3 n e) false) n (by simp [b3, b2]; omega) (by simp [List.getD_eq_getElem?_getD])
    (jobs3 n e) (fun jb h => ⟨(jobs3_ok n e jb h).1, fun a ha => by simp; exact (jobs3_ok n e jb h).2 a ha⟩)
  simp only [List.length_replicate] at S
  unfold PZ b4 R3
  exact getD_lt_of _ _ _ (by unfold b3 b2; omega) (fun k hk => by rw [S.2.1] at hk; exact (S.2.2.1 k hk).1)

lemma b2_le_b4 (n e : ℕ) : b2 n e ≤ b4 n e := by unfold b4 b3; omega
lemma n2_le_b2 (n e : ℕ) : n + 2 ≤ b2 n e := by unfold b2; omega

lemma ιc_lt (n e : ℕ) (he : 1 ≤ e) (c q : ℕ) : ιc n e c q < b4 n e := by
  have h1 := b2_le_b4 n e; have h2 := n2_le_b2 n e
  have h3 := Tw_lt n e he (q - n) (q - n); have h4 := Tw_lt n e he (q - n) (c - 1); have h5 := PZ_lt n e (q - n)
  unfold ιc; split_ifs <;> omega

lemma G4_spec (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) (w0 : List Bool) (hw : w0.length = b4 n e) :
    (G4 n e C).length = (n + 1) * (drCirc n C).gates.length ∧
    (∀ c < n + 1, Vw n e C c < b5 n e C ∧
      (run (G4 n e C) w0).getD (Vw n e C c) false =
        (run (drCirc n C).gates (readIn (2 * n + 2) (ιc n e c) w0)).getD (drCirc n C).output false) ∧
    Mono (G4 n e C) :=
  copies_spec (2 * n + 2) (b4 n e) (drCirc n C).gates (ιc n e) _ (drCirc_out n C hC) w0 hw
    (fun c q _ => ιc_lt n e he c q) (drCirc_mono n C hC) (n + 1)

lemma L5_lt (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) : ∀ a ∈ L5 n e C, a < b5 n e C := by
  intro a ha; simp only [L5, List.mem_map, List.mem_range] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  exact ((G4_spec n e C hC he (List.replicate (b4 n e) false) (by simp)).2.1 (j + 1) (by omega)).1

lemma G5_spec (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) (hen : e + 1 ≤ n) (w0 : List Bool)
    (hw : w0.length = b5 n e C) (hF : w0.getD n false = false) :
    (G5 n e C).length = n * (2 * (n - e) - 1) ∧ o5 n e C < b6 n e C ∧
    (run (G5 n e C) w0).getD (o5 n e C) false = decide (n - e ≤ cnt ((L5 n e C).map fun a => w0.getD a false)) ∧
    Mono (G5 n e C) := by
  have := th_spec w0 (n - e) n (by omega) (by rw [hw]; unfold b5 b4 b3 b2; omega) hF (L5 n e C)
    (fun a ha => by rw [hw]; exact L5_lt n e C hC he a ha)
  rw [hw] at this
  obtain ⟨t1, t2, t3, t4⟩ := this
  refine ⟨by rw [G5, t1]; simp [L5], by unfold b6; rw [G5] at *; exact t2, t3, t4⟩

lemma G6_spec (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) (hen : e + 1 ≤ n) (w0 : List Bool)
    (hw : w0.length = b6 n e C) (hF : w0.getD n false = false) :
    (G6 n e C).length = 2 ∧
    (run (G6 n e C) w0).getD (o6 n e C) false = (w0.getD (Vw n e C 0) false || w0.getD (o5 n e C) false) ∧
    Mono (G6 n e C) := by
  have hV : Vw n e C 0 < b6 n e C := by
    have := ((G4_spec n e C hC he (List.replicate (b4 n e) false) (by simp)).2.1 0 (by omega)).1
    unfold b6; omega
  have ho : o5 n e C < b6 n e C := (G5_spec n e C hC he hen (List.replicate (b5 n e C) false) (by simp)
    (by simp [List.getD_eq_getElem?_getD])).2.1
  have := th_spec w0 1 n le_rfl (by rw [hw]; unfold b6 b5 b4 b3 b2; omega) hF [Vw n e C 0, o5 n e C]
    (fun a ha => by rw [hw]; simp at ha; rcases ha with rfl | rfl <;> assumption)
  rw [hw] at this
  obtain ⟨t1, _, t3, t4⟩ := this
  refine ⟨by rw [G6, t1]; rfl, ?_, t4⟩
  rw [o6, G6, t3]
  simp only [List.map_cons, List.map_nil, cnt]
  cases w0.getD (Vw n e C 0) false <;> cases w0.getD (o5 n e C) false <;> simp

lemma mono_build (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) (hen : e + 1 ≤ n) :
    Mono (build n e C).gates := by
  have m1 := (thMany_spec (List.replicate (n + 2) false) n (by simp) (by simp [List.getD_eq_getElem?_getD])
    (jobs1 n e) (fun jb h => ⟨(jobs1_ok n e he jb h).1, fun a ha => by simp; have := (jobs1_ok n e he jb h).2 a ha; omega⟩)).2.2.2
  have m3 := (thMany_spec (List.replicate (b3 n e) false) n (by simp [b3, b2]; omega) (by simp [List.getD_eq_getElem?_getD])
    (jobs3 n e) (fun jb h => ⟨(jobs3_ok n e jb h).1, fun a ha => by simp; exact (jobs3_ok n e jb h).2 a ha⟩)).2.2.2
  have m4 := (G4_spec n e C hC he (List.replicate (b4 n e) false) (by simp)).2.2
  have m5 := (G5_spec n e C hC he hen (List.replicate (b5 n e C) false) (by simp) (by simp [List.getD_eq_getElem?_getD])).2.2.2
  have m6 := (G6_spec n e C hC he hen (List.replicate (b6 n e C) false) (by simp) (by simp [List.getD_eq_getElem?_getD])).2.2
  simp only [List.length_replicate] at m1 m3
  intro g hg
  simp only [build, List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · simp [G0] at hg; rcases hg with rfl | rfl <;> simp
  · exact m1 g hg
  · simp only [G2, List.mem_map] at hg; obtain ⟨k, _, rfl⟩ := hg; simp
  · exact m3 g hg
  · exact m4 g hg
  · exact m5 g hg
  · exact m6 g hg


/-! size -/

lemma len_filter_range (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((List.range n).filter (fun a => decide (p a))).length = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n
    · simp [hp]
    · simp [hp]

lemma L1_len (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (L1 n i j).length = if i < j then n - 2 else if i = j then n - 1 else 0 := by
  unfold L1
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.le, if_pos h, len_filter_range]
    rw [show (Finset.range n).filter (fun a => a ≠ i ∧ a ≠ j) = ((Finset.range n).erase i).erase j by
      ext a; simp; tauto]
    rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega)]; simp; omega
  · subst h
    rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, len_filter_range]
    rw [show (Finset.range n).filter (fun a => a ≠ i ∧ a ≠ i) = (Finset.range n).erase i by ext a; simp; tauto]
    rw [Finset.card_erase_of_mem (by simp; omega)]; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl

lemma sum_tri (A B i : ℕ) (m : ℕ) :
    ((List.range m).map fun j => if i < j then A else if i = j then B else 0).sum =
      if i < m then B + (m - 1 - i) * A else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    rcases lt_trichotomy i m with h | h | h
    · simp only [h, if_true, show i < m + 1 from by omega, show m + 1 - 1 - i = (m - 1 - i) + 1 by omega]; ring
    · subst h; simp
    · simp only [show ¬ i < m by omega, show ¬ i < m + 1 by omega, show i ≠ m by omega, if_false]

lemma sum_rev (n : ℕ) : 2 * ((List.range n).map fun i => n - 1 - i).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have : ((List.range n).map ((fun i => n + 1 - 1 - i) ∘ Nat.succ)) = (List.range n).map fun i => n - 1 - i := by
      apply List.map_congr_left; intro i _; simp; omega
    rw [this, Nat.mul_add, ih]
    rcases n with _ | n
    · simp
    · simp; ring

lemma sum_split (n : ℕ) (f : ℕ → ℕ) :
    ((List.range (n * n)).map fun k => f k).sum = ((List.range n).map fun i => ((List.range n).map fun j => f (i * n + j)).sum).sum := by
  suffices h : ∀ m, ((List.range (m * n)).map fun k => f k).sum = ((List.range m).map fun i => ((List.range n).map fun j => f (i * n + j)).sum).sum from h n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * n = m * n + n by ring, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_singleton, List.sum_singleton]
    rfl

lemma S1_eq (n e : ℕ) : 2 * jobCost (jobs1 n e) = (2 * e - 1) * (n * n * (n - 1)) := by
  have hc : jobCost (jobs1 n e) = ((List.range (n * n)).map fun k => (L1 n (k / n) (k % n)).length).sum * (2 * e - 1) := by
    unfold jobCost jobs1; rw [List.map_map, ← List.sum_map_mul_right]; rfl
  rw [hc, sum_split n (fun k => (L1 n (k / n) (k % n)).length)]
  have inner : ∀ i ∈ List.range n, ((List.range n).map fun j => (L1 n ((i * n + j) / n) ((i * n + j) % n)).length).sum
      = (n - 1) + (n - 1 - i) * (n - 2) := by
    intro i hi; simp only [List.mem_range] at hi
    have : ((List.range n).map fun j => (L1 n ((i * n + j) / n) ((i * n + j) % n)).length) =
        (List.range n).map fun j => if i < j then n - 2 else if i = j then n - 1 else 0 := by
      apply List.map_congr_left; intro j hj; simp only [List.mem_range] at hj
      have h1 : (i * n + j) / n = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp
      have h2 : (i * n + j) % n = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [h1, h2, L1_len n i j hi hj]
    rw [this, sum_tri, if_pos hi]
  rw [List.map_congr_left inner, List.sum_map_add, List.sum_map_mul_right]
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  have hr := sum_rev n
  set R := ((List.range n).map fun i => n - 1 - i).sum
  rcases n with _ | _ | n
  · simp
  · simp
  · rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel] at hr ⊢
      have : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
      rw [this, show n + 1 + 1 - 2 = n by omega]
      have e1 : 2 * (((n + 1 + 1) * (n + 1) + R * n) * (2 * e + 1)) =
          (2 * e + 1) * (2 * (n + 1 + 1) * (n + 1) + (2 * R) * n) := by ring
      rw [e1, hr]; ring

lemma jobs3_cost (n e : ℕ) : jobCost (jobs3 n e) = n * (n - 1) := by
  unfold jobCost jobs3
  rw [List.map_map]
  have : ∀ i ∈ List.range n, ((fun jb : ℕ × List ℕ => jb.2.length * (2 * jb.1 - 1)) ∘
      (fun i => (1, ((List.range n).filter (fun j => decide (j ≠ i))).map fun j => b2 n e + i * n + j))) i = n - 1 := by
    intro i hi; simp only [List.mem_range] at hi
    simp only [Function.comp, List.length_map, Nat.mul_one]
    rw [len_filter_range, show (Finset.range n).filter (fun j => j ≠ i) = (Finset.range n).erase i by ext; simp; tauto,
      Finset.card_erase_of_mem (by simp; omega)]; simp
  rw [List.map_congr_left this]; simp

lemma size_build (n e : ℕ) (C : Circuit) (hC : FanInTwo C) (he : 1 ≤ e) (hen : e + 1 ≤ n) (s : ℕ) (hs : C.size ≤ s) :
    (build n e C).size ≤ 2 * (n + 1) * s + n ^ 2 * (n - 1) * e + 2 * n ^ 2 + 2 := by
  have h4 := (G4_spec n e C hC he (List.replicate (b4 n e) false) (by simp)).1
  have h5 := (G5_spec n e C hC he hen (List.replicate (b5 n e C) false) (by simp) (by simp [List.getD_eq_getElem?_getD])).1
  have h6 := (G6_spec n e C hC he hen (List.replicate (b6 n e C) false) (by simp) (by simp [List.getD_eq_getElem?_getD])).1
  have hD := drCirc_size n C hC
  have h1 := S1_eq n e
  have h3 := jobs3_cost n e
  unfold Circuit.size at hs hD
  simp only [Circuit.size, build, List.length_append, h4, h5, h6, R1_len n e he, R3_len n e, h3]
  have hG0 : G0.length = 2 := rfl
  have hG2 : (G2 n e).length = n * n := by simp [G2]
  rw [hG0, hG2]
  obtain ⟨m, rfl⟩ : ∃ m, n = e + 1 + m := ⟨n - e - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have a1 : f + 1 + 1 + m - (f + 1) = m + 1 := by omega
  have a2 : f + 1 + 1 + m - 1 = f + 1 + m := by omega
  have a3 : 2 * (f + 1) - 1 = 2 * f + 1 := by omega
  have a4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [a2, a3] at h1
  rw [a1, a4, a2]
  have hDs : (f + 1 + 1 + m + 1) * (drCirc (f + 1 + 1 + m) C).gates.length ≤ 2 * (f + 1 + 1 + m + 1) * s := by
    have : (drCirc (f + 1 + 1 + m) C).gates.length ≤ 2 * s := by omega
    calc _ ≤ (f + 1 + 1 + m + 1) * (2 * s) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  nlinarith [h1, hDs, Nat.zero_le (f ^ 3), Nat.zero_le (f ^ 2 * m), Nat.zero_le (f ^ 2), Nat.zero_le (f * m ^ 2),
    Nat.zero_le (f * m), Nat.zero_le f, Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]


/-! semantics -/

section sem
variable (n e : ℕ) (x : List Bool)

def gx (a : ℕ) : Bool := x.getD a false
def cE (i j : ℕ) : ℕ := ((Finset.range n).filter (fun a => (a ≠ i ∧ a ≠ j) ∧ gx x a = true)).card
def TwV (i j : ℕ) : Bool := decide (e ≤ cE n x i j)
def PZV (i : ℕ) : Bool := decide (1 ≤ ((Finset.range n).filter (fun j => j ≠ i ∧ (gx x j && TwV n e x i j) = true)).card)

def W0 : List Bool := run G0 x
def W1 : List Bool := run (R1 n e).1 (W0 x)
def W2 : List Bool := run (G2 n e) (W1 n e x)
def W3 : List Bool := run (R3 n e).1 (W2 n e x)

variable {n e x}

lemma W0_eq : W0 x = x ++ [false, true] := by
  simp [W0, G0, run, stepW, GateOp.eval]

lemma W0_len (hx : x.length = n) : (W0 x).length = n + 2 := by rw [W0_eq]; simp [hx]

lemma W0_lt (hx : x.length = n) (a : ℕ) (ha : a < n) : (W0 x).getD a false = gx x a := by
  rw [W0_eq, List.getD_append _ _ _ _ (by omega)]; rfl

lemma W0_F (hx : x.length = n) : (W0 x).getD n false = false := by
  rw [W0_eq, List.getD_append_right _ _ _ _ (by omega)]; simp [hx]

lemma W0_T (hx : x.length = n) : (W0 x).getD (n + 1) false = true := by
  rw [W0_eq, List.getD_append_right _ _ _ _ (by omega)]; simp [hx]

lemma R1_spec (hx : x.length = n) (he : 1 ≤ e) :
    (W1 n e x).length = b2 n e ∧ (∀ a < n + 2, (W1 n e x).getD a false = (W0 x).getD a false) ∧
    ∀ i < n, ∀ j < n, (W1 n e x).getD (Tw n e i j) false = TwV n e x i j := by
  have S := thMany_spec (W0 x) n (by rw [W0_len hx]; omega) (W0_F hx) (jobs1 n e)
    (fun jb h => ⟨(jobs1_ok n e he jb h).1, fun a ha => by rw [W0_len hx]; have := (jobs1_ok n e he jb h).2 a ha; omega⟩)
  rw [W0_len hx] at S
  obtain ⟨_, l2, v, _⟩ := S
  have LW : (W1 n e x).length = b2 n e := by unfold W1 b2 R1; rw [length_run, W0_len hx]
  refine ⟨LW, fun a ha => run_getD_lt _ _ _ (by rw [W0_len hx]; exact ha), ?_⟩
  intro i hi j hj
  have hk : min i j * n + max i j < (jobs1 n e).length := by
    simp only [jobs1, List.length_map, List.length_range]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]; nlinarith
    · rw [min_eq_right h, max_eq_left h]; nlinarith
  have := (v _ hk).2
  unfold W1 Tw R1
  rw [this]
  have hjob : (jobs1 n e).getD (min i j * n + max i j) (0, []) = (e, L1 n (min i j) (max i j)) := by
    simp only [jobs1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa [jobs1] using hk)]
    simp only [Option.map_some, Option.getD_some]
    have hm : max i j < n := max_lt hi hj
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hm]; simp
  rw [hjob]
  unfold TwV cE
  congr 2
  unfold L1
  rw [if_pos (min_le_max)]
  rw [List.map_congr_left (fun a ha => by
    simp only [List.mem_filter, List.mem_range] at ha
    exact W0_lt hx a ha.1)]
  rw [cntF (fun a => a ≠ min i j ∧ a ≠ max i j) (gx x) n]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; tauto


lemma divmod (n i j : ℕ) (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma R2_spec (hx : x.length = n) (he : 1 ≤ e) :
    (W2 n e x).length = b3 n e ∧ (∀ a < b2 n e, (W2 n e x).getD a false = (W1 n e x).getD a false) ∧
    ∀ i < n, ∀ j < n, (W2 n e x).getD (b2 n e + (i * n + j)) false = (gx x j && TwV n e x i j) := by
  obtain ⟨L1', p1, v1⟩ := R1_spec (n := n) (e := e) (x := x) hx he
  have LW : (W2 n e x).length = b3 n e := by unfold W2 b3; rw [length_run, L1']; simp [G2]
  refine ⟨LW, fun a ha => run_getD_lt _ _ _ (by rw [L1']; exact ha), ?_⟩
  intro i hi j hj
  have hk : i * n + j < (G2 n e).length := by simp [G2]; nlinarith
  have hG : ∀ g ∈ G2 n e, ∀ a ∈ g.inputs, a < (W1 n e x).length := by
    intro g hg a ha
    simp only [G2, List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [L1']
    rcases ha with rfl | rfl
    · have := Nat.mod_lt k (show n > 0 by omega); have := n2_le_b2 n e; omega
    · exact Tw_lt n e he _ _
  have := flat_val (W1 n e x) (G2 n e) hG _ hk
  rw [L1'] at this
  unfold W2; rw [this]
  obtain ⟨d1, d2⟩ := divmod n i j hj
  have hgk : (G2 n e).getD (i * n + j) ⟨GateOp.and, []⟩ = ⟨GateOp.and, [j, Tw n e i j]⟩ := by
    simp only [G2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa [G2] using hk)]
    simp [d1, d2]
  rw [hgk]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true]
  rw [p1 j (by omega), W0_lt hx j hj, v1 i hi j hj]

lemma R3_spec (hx : x.length = n) (he : 1 ≤ e) :
    (W3 n e x).length = b4 n e ∧ (∀ a < b3 n e, (W3 n e x).getD a false = (W2 n e x).getD a false) ∧
    ∀ i < n, (W3 n e x).getD (PZ n e i) false = PZV n e x i := by
  obtain ⟨L2', p2, v2⟩ := R2_spec (n := n) (e := e) (x := x) hx he
  obtain ⟨L1', p1, _⟩ := R1_spec (n := n) (e := e) (x := x) hx he
  have hF : (W2 n e x).getD n false = false := by
    rw [p2 n (by have := n2_le_b2 n e; omega), p1 n (by omega), W0_F hx]
  have S := thMany_spec (W2 n e x) n (by rw [L2']; unfold b3 b2; omega) hF (jobs3 n e)
    (fun jb h => ⟨(jobs3_ok n e jb h).1, fun a ha => by rw [L2']; exact (jobs3_ok n e jb h).2 a ha⟩)
  rw [L2'] at S
  obtain ⟨_, _, v, _⟩ := S
  have LW : (W3 n e x).length = b4 n e := by unfold W3 b4 R3; rw [length_run, L2']
  refine ⟨LW, fun a ha => run_getD_lt _ _ _ (by rw [L2']; exact ha), ?_⟩
  intro i hi
  have hk : i < (jobs3 n e).length := by simp [jobs3, hi]
  unfold W3 PZ R3
  rw [(v i hk).2]
  have hjob : (jobs3 n e).getD i (0, []) =
      (1, ((List.range n).filter (fun j => decide (j ≠ i))).map fun j => b2 n e + i * n + j) := by
    simp only [jobs3]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; simp
  rw [hjob]
  unfold PZV
  congr 2
  rw [List.map_map]
  rw [List.map_congr_left (fun j hj => by
    simp only [List.mem_filter, List.mem_range] at hj
    show (W2 n e x).getD (b2 n e + i * n + j) false = (gx x j && TwV n e x i j)
    rw [Nat.add_assoc]; exact v2 i hi j hj.1)]
  rw [cntF (fun j => j ≠ i) (fun j => gx x j && TwV n e x i j) n]


def bI (x : List Bool) (i : ℕ) : ℕ := if gx x i = true then 1 else 0
def Nr (n : ℕ) (x : List Bool) : ℕ := ((Finset.range n).filter (fun a => gx x a = true)).card

lemma card_erase' (S : Finset ℕ) (i : ℕ) : (S.erase i).card + (if i ∈ S then 1 else 0) = S.card := by
  split_ifs with h
  · exact Finset.card_erase_add_one h
  · rw [Finset.erase_eq_of_notMem h]; simp

lemma cE_ne (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) : cE n x i j + bI x i + bI x j = Nr n x := by
  unfold cE Nr bI
  have : (Finset.range n).filter (fun a => (a ≠ i ∧ a ≠ j) ∧ gx x a = true) =
      (((Finset.range n).filter (fun a => gx x a = true)).erase i).erase j := by ext a; simp; tauto
  rw [this]
  have h1 := card_erase' (((Finset.range n).filter (fun a => gx x a = true)).erase i) j
  have h2 := card_erase' ((Finset.range n).filter (fun a => gx x a = true)) i
  have hji : j ≠ i := Ne.symm hij
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, hji, hi, hj, ne_eq, not_false_eq_true,
    true_and] at h1 h2
  by_cases gi : gx x i = true <;> by_cases gj : gx x j = true <;> simp only [gi, gj, if_true, if_false] at h1 h2 ⊢ <;> omega

lemma cE_eq (i : ℕ) (hi : i < n) : cE n x i i + bI x i = Nr n x := by
  unfold cE Nr bI
  have : (Finset.range n).filter (fun a => (a ≠ i ∧ a ≠ i) ∧ gx x a = true) =
      ((Finset.range n).filter (fun a => gx x a = true)).erase i := by ext a; simp; tauto
  rw [this]
  have h2 := card_erase' ((Finset.range n).filter (fun a => gx x a = true)) i
  simp only [Finset.mem_filter, Finset.mem_range] at h2
  by_cases gi : gx x i = true <;> simp_all

lemma PZV_eq (he : 1 ≤ e) (i : ℕ) (hi : i < n) : PZV n e x i = decide (e + 1 + bI x i ≤ Nr n x) := by
  unfold PZV
  by_cases ht : e + 1 + bI x i ≤ Nr n x
  · have : (Finset.range n).filter (fun j => j ≠ i ∧ (gx x j && TwV n e x i j) = true) =
        ((Finset.range n).filter (fun a => gx x a = true)).erase i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Bool.and_eq_true]
      constructor
      · rintro ⟨hj, hji, gj, _⟩; exact ⟨hji, hj, gj⟩
      · rintro ⟨hji, hj, gj⟩
        refine ⟨hj, hji, gj, ?_⟩
        have := cE_ne (n := n) (x := x) i j hi hj (Ne.symm hji)
        unfold TwV; simp only [decide_eq_true_eq]; unfold bI at this ht; simp only [gj, if_true] at this; omega
    rw [this]
    have h2 := card_erase' ((Finset.range n).filter (fun a => gx x a = true)) i
    simp only [Finset.mem_filter, Finset.mem_range] at h2
    unfold Nr bI at ht ⊢
    rw [decide_eq_true ht]
    simp only [decide_eq_true_eq]
    by_cases gi : gx x i = true <;> simp only [gi, hi, ite_true, ite_false, and_true, Bool.false_eq_true, Bool.not_eq_true, and_false] at h2 ht <;> omega
  · rw [decide_eq_false ht]
    simp only [decide_eq_false_iff_not, not_le, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_range, Bool.and_eq_true, not_and]
    intro j hj hji gj htw
    have := cE_ne (n := n) (x := x) i j hi hj (Ne.symm hji)
    unfold TwV at htw; simp only [decide_eq_true_eq] at htw; unfold bI at this ht; simp [gj] at this; omega

lemma TwV_ne (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    TwV n e x i j = decide (e + bI x i + bI x j ≤ Nr n x) := by
  have := cE_ne (n := n) (x := x) i j hi hj hij
  unfold TwV; congr 1; apply propext; omega

lemma TwV_eq (i : ℕ) (hi : i < n) : TwV n e x i i = decide (e + bI x i ≤ Nr n x) := by
  have := cE_eq (n := n) (x := x) i hi
  unfold TwV; congr 1; apply propext; omega

def inp (n e : ℕ) (x : List Bool) (c q : ℕ) : Bool :=
  if q < n then (if c = 0 then gx x q else if q = c - 1 then false else gx x q)
  else if q < 2 * n then (if c = 0 then PZV n e x (q - n) else if q - n = c - 1 then TwV n e x (q - n) (q - n)
    else TwV n e x (q - n) (c - 1))
  else if q = 2 * n then false else true

lemma readIn_W3 (hx : x.length = n) (he : 1 ≤ e) (c : ℕ) (hc : c ≤ n) (q : ℕ) (hq : q < 2 * n + 2) :
    (readIn (2 * n + 2) (ιc n e c) (W3 n e x)).getD q false = inp n e x c q := by
  obtain ⟨_, p3, v3⟩ := R3_spec (n := n) (e := e) (x := x) hx he
  obtain ⟨_, p2, _⟩ := R2_spec (n := n) (e := e) (x := x) hx he
  obtain ⟨_, p1, v1⟩ := R1_spec (n := n) (e := e) (x := x) hx he
  have hb := n2_le_b2 n e
  have low : ∀ a < n + 2, (W3 n e x).getD a false = (W0 x).getD a false := by
    intro a ha; rw [p3 a (by unfold b3; omega), p2 a (by omega), p1 a ha]
  have tw : ∀ i < n, ∀ j < n, (W3 n e x).getD (Tw n e i j) false = TwV n e x i j := by
    intro i hi j hj
    have := Tw_lt n e he i j
    rw [p3 _ (by unfold b3; omega), p2 _ this, v1 i hi j hj]
  rw [readIn_getD _ _ _ _ hq]
  unfold ιc inp
  by_cases h1 : q < n
  · simp only [h1, if_true]
    split_ifs with h2 h3
    · rw [low q (by omega), W0_lt hx q h1]
    · rw [low n (by omega), W0_F hx]
    · rw [low q (by omega), W0_lt hx q h1]
  · simp only [h1, if_false]
    by_cases h2 : q < 2 * n
    · simp only [h2, if_true]
      split_ifs with h3 h4
      · exact v3 _ (by omega)
      · exact tw _ (by omega) _ (by omega)
      · exact tw _ (by omega) _ (by omega)
    · simp only [h2, if_false]
      split_ifs with h3
      · rw [low n (by omega), W0_F hx]
      · rw [low (n + 1) (by omega), W0_T hx]


def Vv (n e : ℕ) (C : Circuit) (x : List Bool) (c : ℕ) : Bool :=
  (run (drCirc n C).gates (readIn (2 * n + 2) (ιc n e c) (W3 n e x))).getD (drCirc n C).output false

lemma cnt_range (g : ℕ → Bool) (n : ℕ) : cnt ((List.range n).map g) = ((Finset.range n).filter (fun a => g a = true)).card := by
  have := cntF (fun _ => True) g n
  simpa using this

lemma eval_build (C : Circuit) (hC : FanInTwo C) (hx : x.length = n) (he : 1 ≤ e) (hen : e + 1 ≤ n) :
    (build n e C).eval x = (Vv n e C x 0 ||
      decide (n - e ≤ ((Finset.range n).filter (fun j => Vv n e C x (j + 1) = true)).card)) := by
  obtain ⟨L3', p3, _⟩ := R3_spec (n := n) (e := e) (x := x) hx he
  obtain ⟨_, p2, _⟩ := R2_spec (n := n) (e := e) (x := x) hx he
  obtain ⟨_, p1, _⟩ := R1_spec (n := n) (e := e) (x := x) hx he
  have hb := n2_le_b2 n e
  have F3 : (W3 n e x).getD n false = false := by
    rw [p3 n (by unfold b3; omega), p2 n (by omega), p1 n (by omega), W0_F hx]
  obtain ⟨l4, v4, _⟩ := G4_spec n e C hC he (W3 n e x) L3'
  set W4 := run (G4 n e C) (W3 n e x) with hW4
  have L4 : W4.length = b5 n e C := by rw [hW4, length_run, L3', l4]; rfl
  have F4 : W4.getD n false = false := by rw [hW4, run_getD_lt _ _ _ (by rw [L3']; unfold b4 b3; omega), F3]
  obtain ⟨_, _, t5, _⟩ := G5_spec n e C hC he hen W4 L4 F4
  set W5 := run (G5 n e C) W4 with hW5
  have L5' : W5.length = b6 n e C := by rw [hW5, length_run, L4]; rfl
  have F5 : W5.getD n false = false := by rw [hW5, run_getD_lt _ _ _ (by rw [L4]; unfold b5 b4 b3; omega), F4]
  obtain ⟨_, t6, _⟩ := G6_spec n e C hC he hen W5 L5' F5
  have E : run (build n e C).gates x = run (G6 n e C) W5 := by
    simp only [build, run_append]; rfl
  unfold Circuit.eval
  rw [wires_eq, E]
  show (run (G6 n e C) W5).getD (o6 n e C) false = _
  rw [t6]
  have hV0 := v4 0 (by omega)
  rw [hW5, run_getD_lt _ _ _ (by rw [L4]; exact hV0.1), hV0.2, t5]
  congr 2
  unfold L5
  rw [List.map_map]
  rw [List.map_congr_left (fun j hj => by
    simp only [List.mem_range] at hj
    show W4.getD (Vw n e C (j + 1)) false = Vv n e C x (j + 1)
    exact (v4 (j + 1) (by omega)).2)]
  rw [cnt_range]


lemma Vv_le (C : Circuit) (hC : FanInTwo C) (hx : x.length = n) (he : 1 ≤ e) (c : ℕ) (hc : c ≤ n)
    (y : List Bool) (hy : y.length = n) (h : ∀ q < 2 * n + 2, inp n e x c q ≤ (xin y).getD q false) :
    Vv n e C x c ≤ C.eval y :=
  dr_le n C hC _ y (readIn_length _ _ _) hy (fun q hq => by rw [readIn_W3 hx he c hc q hq]; exact h q hq)

lemma Vv_ge (C : Circuit) (hC : FanInTwo C) (hx : x.length = n) (he : 1 ≤ e) (c : ℕ) (hc : c ≤ n)
    (y : List Bool) (hy : y.length = n) (h : ∀ q < 2 * n + 2, (xin y).getD q false ≤ inp n e x c q) :
    C.eval y ≤ Vv n e C x c :=
  dr_ge n C hC _ y (readIn_length _ _ _) hy (fun q hq => by rw [readIn_W3 hx he c hc q hq]; exact h q hq)

lemma gx_set (k a : ℕ) : gx (x.set k false) a = if a = k then false else gx x a := by
  unfold gx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : a = k
  · subst h; by_cases ha : a < x.length <;> simp [ha]
  · simp [Ne.symm h, h]

lemma bI_def (i : ℕ) : bI x i = if gx x i = true then 1 else 0 := rfl

/-- level `e + 1`, the copy `P` sees exactly `x` -/
lemma pt_P1 (hx : x.length = n) (he : 1 ≤ e) (hN : Nr n x = e + 1) (q : ℕ) (hq : q < 2 * n + 2) :
    inp n e x 0 q = (xin x).getD q false := by
  rw [xin_getD, hx]; unfold inp
  split_ifs <;> first | rfl | (rw [PZV_eq he _ (by omega), hN, bI_def]; unfold gx; split_ifs <;> simp_all) | omega

lemma pt_P2 (hx : x.length = n) (he : 1 ≤ e) (hN : Nr n x = e) (q : ℕ) (hq : q < 2 * n + 2) :
    inp n e x 0 q ≤ (xin x).getD q false := by
  rw [xin_getD, hx]; unfold inp
  split_ifs <;> first | exact le_rfl | (rw [PZV_eq he _ (by omega), hN, decide_eq_false (by omega)]; exact Bool.false_le _) | omega

lemma pt_V1 (hx : x.length = n) (he : 1 ≤ e) (hN : Nr n x = e) (j : ℕ) (hj : j < n) (gj : gx x j = false)
    (q : ℕ) (hq : q < 2 * n + 2) : inp n e x (j + 1) q = (xin x).getD q false := by
  rw [xin_getD, hx]; unfold inp
  simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h2; exact gj.symm
  · rfl
  · rw [TwV_eq _ (by omega), hN, bI_def]; unfold gx; rw [h4] at *; simp_all [gx]
  · rw [TwV_ne _ _ (by omega) hj h4, hN, bI_def, bI_def, gj]; unfold gx; split_ifs <;> simp_all
  · omega
  · rfl
  · rfl
  · omega

lemma pt_V2 (hx : x.length = n) (he : 1 ≤ e) (hN : Nr n x = e) (j : ℕ) (hj : j < n) (gj : gx x j = true)
    (q : ℕ) (hq : q < 2 * n + 2) : inp n e x (j + 1) q ≤ (xin x).getD q false := by
  rw [xin_getD, hx]; unfold inp
  simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Bool.false_le _
  · exact le_rfl
  · rw [TwV_eq _ (by omega), hN, bI_def, h4, gj, decide_eq_false (by simp)]; exact Bool.false_le _
  · rw [TwV_ne _ _ (by omega) hj h4, hN, bI_def, bI_def, gj]
    refine Bool.le_iff_imp.mpr (fun h => ?_)
    simp only [decide_eq_true_eq, ite_true] at h
    split_ifs at h <;> omega
  · omega
  · exact le_rfl
  · exact le_rfl
  · omega

lemma pt_V3 (hx : x.length = n) (he : 1 ≤ e) (hN : Nr n x = e + 1) (k : ℕ) (hk : k < n) (gk : gx x k = true)
    (q : ℕ) (hq : q < 2 * n + 2) : inp n e x (k + 1) q = (xin (x.set k false)).getD q false := by
  rw [xin_getD, List.length_set, hx]; unfold inp
  simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
  have gs : ∀ a, (x.set k false).getD a false = if a = k then false else gx x a := fun a => gx_set k a
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h2; rw [gs]; simp
  · rw [gs, if_neg h2]
  · rw [TwV_eq _ (by omega), hN, bI_def, h4, gk, gs]; simp
  · rw [TwV_ne _ _ (by omega) hk h4, hN, bI_def, bI_def, gk, gs, if_neg h4]; unfold gx; split_ifs <;> simp_all
  · omega
  · rfl
  · rfl
  · omega


lemma bfalse {a : Bool} (h : a ≤ false) : a = false := by cases a; rfl; exact absurd h (by decide)
lemma btrue {a : Bool} (h : true ≤ a) : a = true := by cases a; exact absurd h (by decide); rfl

lemma card_neg (hx : x.length = n) : ((Finset.range n).filter (fun a => ¬ gx x a = true)).card + Nr n x = n := by
  unfold Nr
  rw [Nat.add_comm, Finset.card_filter_add_card_filter_not]; simp

lemma correct_list (C : Circuit) (hC : FanInTwo C) (hx : x.length = n) (he : 1 ≤ e) (hen : e + 1 ≤ n)
    (hlev : Nr n x = e ∨ Nr n x = e + 1)
    (hmono : ∀ k < n, gx x k = true → Nr n x = e + 1 → C.eval (x.set k false) = true → C.eval x = true) :
    (build n e C).eval x = C.eval x := by
  rw [eval_build C hC hx he hen]
  have hcn := card_neg (n := n) (x := x) hx
  rcases hlev with hN | hN
  · have hP := Vv_le C hC hx he 0 (by omega) x hx (pt_P2 hx he hN)
    have hV : ∀ j < n, Vv n e C x (j + 1) ≤ C.eval x := by
      intro j hj
      cases gj : gx x j
      · exact le_of_eq (le_antisymm (Vv_le C hC hx he (j + 1) (by omega) x hx (fun q hq => le_of_eq (pt_V1 hx he hN j hj gj q hq)))
          (Vv_ge C hC hx he (j + 1) (by omega) x hx (fun q hq => le_of_eq (pt_V1 hx he hN j hj gj q hq).symm)))
      · exact Vv_le C hC hx he (j + 1) (by omega) x hx (pt_V2 hx he hN j hj gj)
    cases hE : C.eval x
    · rw [hE] at hP hV
      rw [bfalse hP]
      have : (Finset.range n).filter (fun j => Vv n e C x (j + 1) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j hj; simp only [Finset.mem_range] at hj; rw [bfalse (hV j hj)]; simp
      rw [this]; simp; omega
    · have hz : (Finset.range n).filter (fun a => ¬ gx x a = true) ⊆ (Finset.range n).filter (fun j => Vv n e C x (j + 1) = true) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true] at hj ⊢
        refine ⟨hj.1, btrue ?_⟩
        rw [← hE]
        exact Vv_ge C hC hx he (j + 1) (by omega) x hx (fun q hq => le_of_eq (pt_V1 hx he hN j hj.1 hj.2 q hq).symm)
      have := Finset.card_le_card hz
      rw [decide_eq_true (by omega)]; simp
  · have hP : Vv n e C x 0 = C.eval x := le_antisymm
      (Vv_le C hC hx he 0 (by omega) x hx (fun q hq => le_of_eq (pt_P1 hx he hN q hq)))
      (Vv_ge C hC hx he 0 (by omega) x hx (fun q hq => le_of_eq (pt_P1 hx he hN q hq).symm))
    rw [hP]
    cases hE : C.eval x
    · have hz : (Finset.range n).filter (fun j => Vv n e C x (j + 1) = true) ⊆ (Finset.range n).filter (fun a => ¬ gx x a = true) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨hk.1, fun gk => ?_⟩
        have hy : (x.set k false).length = n := by rw [List.length_set, hx]
        have h1 : Vv n e C x (k + 1) ≤ C.eval (x.set k false) :=
          Vv_le C hC hx he (k + 1) (by omega) _ hy (fun q hq => le_of_eq (pt_V3 hx he hN k hk.1 gk q hq))
        rw [hk.2] at h1
        have := hmono k hk.1 gk hN (btrue h1)
        rw [hE] at this; exact absurd this (by simp)
      have := Finset.card_le_card hz
      rw [decide_eq_false (by omega)]; rfl
    · rfl

end sem

/-! from `Fin n → Bool` to lists -/

lemma gx_ofFn {n : ℕ} (X : Fin n → Bool) (a : ℕ) (ha : a < n) : gx (List.ofFn X) a = X ⟨a, ha⟩ := by
  unfold gx; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [ha]

lemma gx_ofFn_ge {n : ℕ} (X : Fin n → Bool) (a : ℕ) (ha : n ≤ a) : gx (List.ofFn X) a = false := by
  unfold gx; rw [List.getD_eq_default _ _ (by simp; omega)]

lemma Nr_ofFn {n : ℕ} (X : Fin n → Bool) :
    Nr n (List.ofFn X) = (Finset.univ.filter (fun i : Fin n => X i = true)).card := by
  unfold Nr
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨⟨a, ha⟩, by rw [gx_ofFn X a ha] at h; exact h, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, by rw [gx_ofFn X i i.2]; exact hi⟩

lemma set_ofFn {n : ℕ} (X : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (List.ofFn X).set k false = List.ofFn (Function.update X ⟨k, hk⟩ false) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_ofFn]
  by_cases h : k = i
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne (by intro h'; apply h; rw [Fin.ext_iff] at h'; exact h'.symm)]


lemma Nr_set (n : ℕ) (x : List Bool) (k : ℕ) (hk : k < n) (gk : gx x k = true) : Nr n (x.set k false) + 1 = Nr n x := by
  unfold Nr
  have : (Finset.range n).filter (fun a => gx (x.set k false) a = true) =
      ((Finset.range n).filter (fun a => gx x a = true)).erase k := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, gx_set]
    by_cases h : a = k <;> simp [h]
  rw [this]
  have := card_erase' ((Finset.range n).filter (fun a => gx x a = true)) k
  simp only [Finset.mem_filter, Finset.mem_range, hk, gk, and_self, if_true] at this
  exact this

lemma card_zero_fun {n : ℕ} (X : Fin n → Bool) (h : (Finset.univ.filter (fun i : Fin n => X i = true)).card = 0) :
    X = fun _ => false := by
  funext i
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have := h (Finset.mem_univ i); simpa using this


def sel {n : ℕ} (f : (Fin n → Bool) → Bool) (a : ℕ) : Bool := if h : a < n then f (fun j => decide (j.val = a)) else false
def L0 {n : ℕ} (f : (Fin n → Bool) → Bool) : List ℕ := (List.range n).filter fun a => decide (sel f a = true)

lemma e0_case (n s : ℕ) (f : (Fin n → Bool) → Bool) (hn : 1 ≤ n)
    (hmono : ∀ x y : Fin n → Bool,
        0 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ 0 + 1 →
        0 ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card →
        (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ 0 + 1 →
        (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ 2 * (n + 1) * s + n ^ 2 * (n - 1) * 0 + 2 * n ^ 2 + 2 ∧
      ∀ x : Fin n → Bool, 0 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ 0 + 1 → M.eval (List.ofFn x) = f x := by
  by_cases h0 : f (fun _ => false) = true
  · refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, ?_, ?_⟩
    · intro g hg; simp at hg; subst hg; simp
    · show 1 ≤ _; omega
    · intro X _ h2
      have : (Circuit.mk [⟨GateOp.and, []⟩] n).eval (List.ofFn X) = true := by
        unfold Circuit.eval; rw [wires_eq]
        rw [show ([⟨GateOp.and, []⟩] : List Gate) = [] ++ [⟨GateOp.and, []⟩] from rfl, run_snoc, run_nil]
        show (List.ofFn X ++ [_]).getD n false = true
        rw [List.getD_append_right _ _ _ _ (by simp)]; simp [GateOp.eval]
      rw [this]
      exact (hmono (fun _ => false) X (by omega) (by simp) (by omega) h2 (by simp) h0).symm
  · have hF : (List.replicate (n + 2) false).getD n false = false := by simp [List.getD_eq_getElem?_getD]
    have hL : ∀ a ∈ L0 f, a < n := by intro a ha; simp [L0] at ha; exact ha.1
    refine ⟨⟨G0 ++ thGates (n + 2) 1 n (L0 f), thOut (n + 2) 1 n (L0 f)⟩, ?_, ?_, ?_⟩
    · have := (th_spec (List.replicate (n + 2) false) 1 n le_rfl (by simp) hF (L0 f)
        (fun a ha => by simp; have := hL a ha; omega)).2.2.2
      simp only [List.length_replicate] at this
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · simp [G0] at hg; rcases hg with rfl | rfl <;> simp
      · have := this g hg; rcases this.1 with h | h <;> simp [h, this.2]
    · have := (th_spec (List.replicate (n + 2) false) 1 n le_rfl (by simp) hF (L0 f)
        (fun a ha => by simp; have := hL a ha; omega)).1
      simp only [List.length_replicate] at this
      have hl : (L0 f).length ≤ n := by
        unfold L0; exact (List.length_filter_le _ _).trans (by simp)
      simp only [Circuit.size, List.length_append, this]
      have : G0.length = 2 := rfl
      rw [this]
      nlinarith
    · intro X _ h2
      have hx : (List.ofFn X).length = n := by simp
      have T := th_spec (W0 (List.ofFn X)) 1 n le_rfl (by rw [W0_len hx]; omega) (W0_F hx) (L0 f)
        (fun a ha => by rw [W0_len hx]; have := hL a ha; omega)
      rw [W0_len hx] at T
      have E : (Circuit.mk (G0 ++ thGates (n + 2) 1 n (L0 f)) (thOut (n + 2) 1 n (L0 f))).eval (List.ofFn X) =
          decide (1 ≤ cnt ((L0 f).map fun a => (W0 (List.ofFn X)).getD a false)) := by
        unfold Circuit.eval; rw [wires_eq]; simp only [run_append]; exact T.2.2.1
      rw [E]
      unfold L0
      rw [List.map_congr_left (fun a ha => by
        simp only [List.mem_filter, List.mem_range] at ha
        exact W0_lt hx a ha.1)]
      rw [cntF (fun a => sel f a = true) (gx (List.ofFn X)) n]
      rcases Nat.lt_or_ge (Finset.univ.filter (fun i : Fin n => X i = true)).card 1 with hc | hc
      · have hX := card_zero_fun X (by omega)
        subst hX
        rw [decide_eq_false]
        · simpa using h0
        · simp only [not_le, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range, not_and]
          intro a ha _; rw [gx_ofFn _ a ha]; simp
      · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ.filter (fun i : Fin n => X i = true)).card = 1)
        have hXk : ∀ i, X i = true ↔ i = k := by
          intro i; have := congrArg (i ∈ ·) hk; simpa using this
        have hX : X = fun j => decide (j.val = k.val) := by
          funext j; have := hXk j
          by_cases h : j = k
          · subst h; simpa using this
          · have : X j = false := by simpa [h] using this
            rw [this]; simp [Fin.ext_iff] at h ⊢; omega
        have hset : (Finset.range n).filter (fun a => sel f a = true ∧ gx (List.ofFn X) a = true) =
            if sel f k.val = true then {k.val} else ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨ha, hs, hg⟩
            rw [gx_ofFn X a ha, hXk] at hg
            subst hg; simp [hs]
          · intro h
            split_ifs at h with hs
            · simp at h; subst h; exact ⟨k.2, hs, by rw [gx_ofFn X k k.2, hXk]⟩
            · simp at h
        rw [hset]
        have hsk : sel f k.val = f X := by unfold sel; rw [dif_pos k.2, hX]
        split_ifs with hs
        · simp; rw [← hsk, hs]
        · simp; rw [← hsk]; simpa using hs

def M0 (n : ℕ) (f : (Fin n → Bool) → Bool) : Circuit :=
  if f (fun _ => false) = true then ⟨[⟨GateOp.and, []⟩], n⟩
  else ⟨G0 ++ thGates (n + 2) 1 n ((List.range n).filter fun a => if h : a < n then f (fun j => decide (j.val = a)) else false),
    thOut (n + 2) 1 n ((List.range n).filter fun a => if h : a < n then f (fun j => decide (j.val = a)) else false)⟩

lemma main :
    ∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
    1 ≤ n → e + 1 ≤ n →
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + 1 →
      e ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + 1 →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ 2 * (n + 1) * s + n ^ 2 * (n - 1) * e + 2 * n ^ 2 + 2 ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + 1 →
        M.eval (List.ofFn x) = f x := by
  intro n s e f hn hen hC hmono
  obtain ⟨C, hFC, hsz, hev⟩ := hC
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · subst he0
    exact e0_case n s f hn hmono
  · refine ⟨build n e C, ?_, size_build n e C hFC hepos hen s hsz, ?_⟩
    · intro g hg
      have := mono_build n e C hFC hepos hen g hg
      refine ⟨?_, this.2⟩
      rcases this.1 with h | h <;> simp [h]
    · intro X h1 h2
      have hx : (List.ofFn X).length = n := by simp
      rw [← Nr_ofFn] at h1 h2
      rw [correct_list C hFC hx hepos hen (by omega) ?_, hev]
      intro k hk gk hN hE
      rw [set_ofFn X k hk, hev] at hE
      rw [hev]
      have hs := Nr_set n (List.ofFn X) k hk gk
      rw [set_ofFn X k hk, Nr_ofFn, Nr_ofFn] at hs
      rw [Nr_ofFn] at hN
      refine hmono _ X (by omega) (by omega) (by omega) (by omega) ?_ hE
      intro i hi
      by_cases h : i = ⟨k, hk⟩
      · subst h; simp at hi
      · rwa [Function.update_of_ne h] at hi

end PEqualNP.Outside.L_clb_467_aux

theorem PEqualNP.Outside.L_clb_467 :
    ∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
    1 ≤ n → e + 1 ≤ n →
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + 1 →
      e ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + 1 →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ 2 * (n + 1) * s + n ^ 2 * (n - 1) * e + 2 * n ^ 2 + 2 ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + 1 →
        M.eval (List.ofFn x) = f x :=
  PEqualNP.Outside.L_clb_467_aux.main
