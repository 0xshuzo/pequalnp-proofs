import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_468_aux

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


lemma getD_lt_of (l : List ℕ) (B k : ℕ) (hB : 0 < B) (h : ∀ k < l.length, l.getD k 0 < B) : l.getD k 0 < B := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · exact h k hk
  · rw [List.getD_eq_default _ _ hk]; exact hB

lemma len_filter_range (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((List.range n).filter (fun a => decide (p a))).length = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n
    · simp [hp]
    · simp [hp]

lemma card_erase' (S : Finset ℕ) (i : ℕ) : (S.erase i).card + (if i ∈ S then 1 else 0) = S.card := by
  split_ifs with h
  · exact Finset.card_erase_add_one h
  · rw [Finset.erase_eq_of_notMem h]; simp

lemma bfalse {a : Bool} (h : a ≤ false) : a = false := by cases a; rfl; exact absurd h (by decide)
lemma btrue {a : Bool} (h : true ≤ a) : a = true := by cases a; exact absurd h (by decide); rfl


/-! semantics on functions `ℕ → Bool` -/

section sem
variable (n : ℕ) (C : Circuit)

def gl (g : ℕ → Bool) : List Bool := (List.range n).map g
def cd (g : ℕ → Bool) : ℕ := ((Finset.range n).filter (fun a => g a = true)).card
def zero (Z : List ℕ) (g : ℕ → Bool) : ℕ → Bool := fun a => if a ∈ Z then false else g a
def zl (ℓ : ℕ) (g : ℕ → Bool) (i : ℕ) : Bool := decide (ℓ ≤ ((Finset.range n).filter (fun a => a ≠ i ∧ g a = true)).card)
def uL (ℓ : ℕ) (g : ℕ → Bool) : List Bool := gl n g ++ (List.range n).map (zl n ℓ g) ++ [false, true]
def Qs (ℓ : ℕ) (g : ℕ → Bool) : Bool := (run (drCirc n C).gates (uL n ℓ g)).getD (drCirc n C).output false
def Ss (ℓ : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, g => Qs n C ℓ g
  | k + 1, g => decide (n - ℓ ≤ ((Finset.range n).filter (fun j => Ss ℓ k (zero [j] g) = true)).card)
def Ev (g : ℕ → Bool) : Bool := C.eval (gl n g)

variable {n C}

lemma gl_len (g : ℕ → Bool) : (gl n g).length = n := by simp [gl]
lemma gl_getD (g : ℕ → Bool) (a : ℕ) (ha : a < n) : (gl n g).getD a false = g a := by
  simp [gl, List.getD_eq_getElem?_getD, ha]

lemma uL_len (ℓ : ℕ) (g : ℕ → Bool) : (uL n ℓ g).length = 2 * n + 2 := by simp [uL, gl]; omega

lemma uL_getD (ℓ : ℕ) (g : ℕ → Bool) (q : ℕ) : (uL n ℓ g).getD q false =
    if q < n then g q else if q < 2 * n then zl n ℓ g (q - n) else if q = 2 * n + 1 then true else false := by
  unfold uL
  simp only [List.append_assoc]
  split_ifs with h1 h2 h3
  · rw [List.getD_append _ _ _ _ (by rw [gl_len]; exact h1), gl_getD g q h1]
  · rw [List.getD_append_right _ _ _ _ (by rw [gl_len]; omega), List.getD_append _ _ _ _ (by simp [gl_len]; omega)]
    simp [List.getD_eq_getElem?_getD, gl_len]; rw [List.getElem?_eq_getElem (by simp; omega)]; simp
  · subst h3
    rw [List.getD_append_right _ _ _ _ (by rw [gl_len]; omega), List.getD_append_right _ _ _ _ (by simp [gl_len]; omega)]
    simp [gl_len, show 2 * n + 1 - n - n = 1 by omega]
  · rw [List.getD_append_right _ _ _ _ (by rw [gl_len]; omega), List.getD_append_right _ _ _ _ (by simp [gl_len]; omega)]
    simp only [gl_len, List.length_map, List.length_range]
    rcases Nat.lt_or_ge (q - n - n) 2 with h | h
    · rw [show q - n - n = 0 by omega]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma xin_gl (h : ℕ → Bool) (q : ℕ) : (xin (gl n h)).getD q false =
    if q < n then h q else if q < 2 * n then !h (q - n) else if q = 2 * n + 1 then true else false := by
  rw [xin_getD, gl_len]
  split_ifs <;> first | rfl | rw [gl_getD _ _ (by omega)]

lemma card_ne (g : ℕ → Bool) (i : ℕ) (hi : i < n) :
    ((Finset.range n).filter (fun a => a ≠ i ∧ g a = true)).card + (if g i = true then 1 else 0) = cd n g := by
  unfold cd
  have : (Finset.range n).filter (fun a => a ≠ i ∧ g a = true) = ((Finset.range n).filter (fun a => g a = true)).erase i := by
    ext a; simp; tauto
  rw [this]
  have := card_erase' ((Finset.range n).filter (fun a => g a = true)) i
  simp only [Finset.mem_filter, Finset.mem_range, hi, true_and] at this
  exact this

lemma Q1 (hC : FanInTwo C) (ℓ : ℕ) (g : ℕ → Bool) (hg : cd n g = ℓ) : Qs n C ℓ g = Ev n C g := by
  have hpt : ∀ q < 2 * n + 2, (uL n ℓ g).getD q false = (xin (gl n g)).getD q false := by
    intro q hq
    rw [uL_getD, xin_gl]
    split_ifs with h1 h2 <;> try rfl
    have := card_ne (n := n) g (q - n) (by omega)
    unfold zl
    cases hgi : g (q - n) <;> simp only [hgi, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, decide_eq_false_iff_not, decide_eq_true_eq, not_le] at this ⊢ <;> omega
  unfold Qs Ev
  exact le_antisymm (dr_le n C hC _ _ (uL_len _ _) (gl_len _) (fun q hq => le_of_eq (hpt q hq)))
    (dr_ge n C hC _ _ (uL_len _ _) (gl_len _) (fun q hq => le_of_eq (hpt q hq).symm))

lemma Q2 (hC : FanInTwo C) (ℓ : ℕ) (g h : ℕ → Bool) (hg : cd n g < ℓ) (hgh : ∀ a < n, g a = true → h a = true) :
    Qs n C ℓ g ≤ Ev n C h := by
  unfold Qs Ev
  refine dr_le n C hC _ _ (uL_len _ _) (gl_len _) (fun q hq => ?_)
  rw [uL_getD, xin_gl]
  split_ifs with h1 h2
  · exact Bool.le_iff_imp.mpr (hgh q h1)
  · have := card_ne (n := n) g (q - n) (by omega)
    unfold zl
    rw [decide_eq_false (by split_ifs at this <;> omega)]; exact Bool.false_le _
  · exact le_rfl
  · exact le_rfl


def BM (n : ℕ) (C : Circuit) (e top : ℕ) : Prop := ∀ g h : ℕ → Bool, e ≤ cd n g → cd n g ≤ top → e ≤ cd n h → cd n h ≤ top →
  (∀ a < n, g a = true → h a = true) → Ev n C g = true → Ev n C h = true

lemma zero1_self (g : ℕ → Bool) (j : ℕ) : zero [j] g j = false := by simp [zero]
lemma zero1_ne (g : ℕ → Bool) (j a : ℕ) (h : a ≠ j) : zero [j] g a = g a := by simp [zero, h]
lemma zero1_le (g : ℕ → Bool) (j a : ℕ) (h : zero [j] g a = true) : g a = true := by
  by_cases hj : a = j
  · subst hj; rw [zero1_self] at h; exact absurd h (by simp)
  · rwa [zero1_ne g j a hj] at h
lemma zero1_of_false (g : ℕ → Bool) (j : ℕ) (h : g j = false) : zero [j] g = g := by
  funext a; by_cases hj : a = j
  · subst hj; rw [zero1_self, h]
  · rw [zero1_ne g j a hj]

lemma cd_zero1 (g : ℕ → Bool) (j : ℕ) (hj : j < n) : cd n (zero [j] g) + (if g j = true then 1 else 0) = cd n g := by
  have h1 := card_ne (n := n) g j hj
  have : (Finset.range n).filter (fun a => zero [j] g a = true) = (Finset.range n).filter (fun a => a ≠ j ∧ g a = true) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]
    by_cases ha : a = j
    · subst ha; simp [zero1_self]
    · simp [zero1_ne g j a ha, ha]
  unfold cd at h1 ⊢; rw [this]; exact h1

lemma cd_zero1_le (g : ℕ → Bool) (j : ℕ) (hj : j < n) : cd n (zero [j] g) ≤ cd n g := by
  have := cd_zero1 (n := n) g j hj; split_ifs at this <;> omega

lemma card_zeros (g : ℕ → Bool) : ((Finset.range n).filter (fun a => ¬ g a = true)).card + cd n g = n := by
  unfold cd; rw [Nat.add_comm, Finset.card_filter_add_card_filter_not]; simp

lemma Sb (hC : FanInTwo C) (ℓ : ℕ) : ∀ k, ℓ + k ≤ n → ∀ g h : ℕ → Bool, cd n g < ℓ → (∀ a < n, g a = true → h a = true) →
    Ss n C ℓ k g ≤ Ev n C h := by
  intro k
  induction k with
  | zero => intro _ g h hg hgh; exact Q2 hC ℓ g h hg hgh
  | succ k ih =>
    intro hk g h hg hgh
    refine Bool.le_iff_imp.mpr (fun hs => ?_)
    simp only [Ss, decide_eq_true_eq] at hs
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.range n).filter (fun j => Ss n C ℓ k (zero [j] g) = true)).card)
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact Bool.le_iff_imp.mp (ih (by omega) (zero [j] g) h (by have := cd_zero1_le (n := n) g j hj.1; omega)
      (fun a ha hz => hgh a ha (zero1_le g j a hz))) hj.2

lemma Sa (hC : FanInTwo C) (ℓ : ℕ) : ∀ k, ℓ + k ≤ n → ∀ g : ℕ → Bool, cd n g = ℓ → Ss n C ℓ k g = Ev n C g := by
  intro k
  induction k with
  | zero => intro _ g hg; exact Q1 hC ℓ g hg
  | succ k ih =>
    intro hk g hg
    simp only [Ss]
    cases hE : Ev n C g
    · rw [decide_eq_false]
      have : (Finset.range n).filter (fun j => Ss n C ℓ k (zero [j] g) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj; simp only [Finset.mem_range] at hj
        cases gj : g j
        · rw [zero1_of_false g j gj, ih (by omega) g hg, hE]; simp
        · have hz : cd n (zero [j] g) < ℓ := by
            have := cd_zero1 (n := n) g j hj; rw [gj, if_pos rfl] at this; omega
          have := Sb hC ℓ k (by omega) (zero [j] g) g hz
            (fun a _ hz => zero1_le g j a hz)
          rw [hE] at this; rw [bfalse this]; simp
      rw [this]; simp; omega
    · rw [decide_eq_true]
      have hsub : (Finset.range n).filter (fun a => ¬ g a = true) ⊆ (Finset.range n).filter (fun j => Ss n C ℓ k (zero [j] g) = true) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [zero1_of_false g j hj.2, ih (by omega) g hg, hE]
      have := Finset.card_le_card hsub
      have := card_zeros (n := n) g
      omega

lemma Sc (hC : FanInTwo C) (e top ℓ : ℕ) (hB : BM n C e top) (he : e ≤ ℓ) : ∀ k, ℓ + k ≤ n → ∀ g : ℕ → Bool,
    ℓ < cd n g → cd n g ≤ ℓ + k → cd n g ≤ top → Ss n C ℓ k g ≤ Ev n C g := by
  intro k
  induction k with
  | zero => intro _ g h1 h2; omega
  | succ k ih =>
    intro hk g h1 h2 h3
    cases hE : Ev n C g
    · simp only [Ss]
      apply le_of_eq
      apply decide_eq_false
      have hsub : (Finset.range n).filter (fun j => Ss n C ℓ k (zero [j] g) = true) ⊆ (Finset.range n).filter (fun a => ¬ g a = true) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨hj.1, fun gj => ?_⟩
        have hc := cd_zero1 (n := n) g j hj.1
        rw [gj] at hc; simp only [if_true] at hc
        have hev : Ev n C (zero [j] g) = false := by
          cases h' : Ev n C (zero [j] g)
          · rfl
          · have := hB (zero [j] g) g (by omega) (by omega) (by omega) h3 (fun a _ hz => zero1_le g j a hz) h'
            rw [hE] at this; exact absurd this (by simp)
        have hle : Ss n C ℓ k (zero [j] g) ≤ Ev n C (zero [j] g) := by
          rcases Nat.lt_or_ge ℓ (cd n (zero [j] g)) with h | h
          · exact ih (by omega) _ h (by omega) (by omega)
          · exact le_of_eq (Sa hC ℓ k (by omega) _ (by omega))
        rw [hev, hj.2] at hle; exact absurd hle (by decide)
      have := Finset.card_le_card hsub
      have := card_zeros (n := n) g
      omega
    · exact Bool.le_true _

def Mv (n : ℕ) (C : Circuit) (e W : ℕ) (g : ℕ → Bool) : Bool :=
  decide (1 ≤ ((Finset.range W).filter (fun K => Ss n C (e + W - 1 - K) K g = true)).card)

lemma Mv_eq (hC : FanInTwo C) (e W : ℕ) (hW : 1 ≤ W) (hn : e + W - 1 ≤ n) (hB : BM n C e (e + W - 1))
    (g : ℕ → Bool) (h1 : e ≤ cd n g) (h2 : cd n g ≤ e + W - 1) : Mv n C e W g = Ev n C g := by
  unfold Mv
  cases hE : Ev n C g
  · rw [decide_eq_false]
    simp only [not_le, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
    intro K hK hs
    rcases lt_trichotomy (e + W - 1 - K) (cd n g) with h | h | h
    · have := Sc hC e (e + W - 1) _ hB (by omega) K (by omega) g h (by omega) h2
      rw [hE, hs] at this; exact absurd this (by decide)
    · have := Sa hC _ K (by omega) g h.symm
      rw [hE, hs] at this; exact absurd this (by simp)
    · have := Sb hC _ K (by omega) g g h (fun a _ ha => ha)
      rw [hE, hs] at this; exact absurd this (by decide)
  · rw [decide_eq_true]
    apply Finset.card_pos.mpr
    refine ⟨e + W - 1 - cd n g, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Sa hC _ _ (by omega) g (by omega), hE]

end sem

/-! builders -/

def Gd (n : ℕ) (g : ℕ → Bool) (w : List Bool) : Prop :=
  n + 2 ≤ w.length ∧ (∀ a < n, w.getD a false = g a) ∧ w.getD n false = false ∧ w.getD (n + 1) false = true

lemma Gd_run {n : ℕ} {g : ℕ → Bool} {w : List Bool} (h : Gd n g w) (gs : List Gate) : Gd n g (run gs w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [length_run]; omega, fun a ha => by rw [run_getD_lt _ _ _ (by omega)]; exact h2 a ha,
    by rw [run_getD_lt _ _ _ (by omega)]; exact h3, by rw [run_getD_lt _ _ _ (by omega)]; exact h4⟩

lemma list_ext_getD (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (h : ∀ q < l1.length, l1.getD q false = l2.getD q false) : l1 = l2 := by
  apply List.ext_getElem hl
  intro q h1 h2
  have := h q h1
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this

lemma jobCost_le (jobs : List (ℕ × List ℕ)) (B : ℕ) (h : ∀ jb ∈ jobs, jb.2.length * (2 * jb.1 - 1) ≤ B) :
    jobCost jobs ≤ jobs.length * B := by
  unfold jobCost
  have := List.sum_le_card_nsmul (jobs.map fun jb => jb.2.length * (2 * jb.1 - 1)) B
    (fun x hx => by obtain ⟨jb, hjb, rfl⟩ := List.mem_map.mp hx; exact h jb hjb)
  simpa using this

def jobsZ (n ℓ : ℕ) (Z : List ℕ) : List (ℕ × List ℕ) :=
  if ℓ = 0 then [] else (List.range n).map fun i => (ℓ, (List.range n).filter fun a => decide (a ∉ Z ∧ a ≠ i))

def ιZ (n ℓ : ℕ) (Z : List ℕ) (zs : List ℕ) (q : ℕ) : ℕ :=
  if q < n then (if q ∈ Z then n else q) else if q < 2 * n then (if ℓ = 0 then n + 1 else zs.getD (q - n) 0)
  else if q = 2 * n then n else n + 1

def leaf (n : ℕ) (C : Circuit) (ℓ : ℕ) (Z : List ℕ) (b : ℕ) : List Gate × ℕ :=
  let R := thMany b n (jobsZ n ℓ Z)
  let b' := b + R.1.length
  (R.1 ++ (drCirc n C).gates.map (embGate (2 * n + 2) b' (ιZ n ℓ Z R.2)),
    embIdx (2 * n + 2) b' (ιZ n ℓ Z R.2) (drCirc n C).output)

lemma leaf_spec {n : ℕ} {C : Circuit} (hC : FanInTwo C) (ℓ : ℕ) (hℓ : ℓ ≤ n) (Z : List ℕ) (g : ℕ → Bool) (w : List Bool)
    (hw : Gd n g w) :
    (run (leaf n C ℓ Z w.length).1 w).getD (leaf n C ℓ Z w.length).2 false = Qs n C ℓ (zero Z g) ∧
    (leaf n C ℓ Z w.length).2 < w.length + (leaf n C ℓ Z w.length).1.length ∧
    Mono (leaf n C ℓ Z w.length).1 ∧
    (leaf n C ℓ Z w.length).1.length ≤ (drCirc n C).gates.length + 2 * n ^ 3 := by
  obtain ⟨hl, hg, hF, hT⟩ := hw
  have hj : ∀ jb ∈ jobsZ n ℓ Z, 1 ≤ jb.1 ∧ ∀ a ∈ jb.2, a < w.length := by
    intro jb hjb; unfold jobsZ at hjb; split_ifs at hjb with h0
    · simp at hjb
    · simp only [List.mem_map, List.mem_range] at hjb
      obtain ⟨i, _, rfl⟩ := hjb
      exact ⟨by omega, fun a ha => by simp at ha; omega⟩
  obtain ⟨l1, l2, v, m1⟩ := thMany_spec w n (by omega) hF (jobsZ n ℓ Z) hj
  set R := thMany w.length n (jobsZ n ℓ Z) with hR
  set W' := run R.1 w with hW'
  have LW : W'.length = w.length + R.1.length := by rw [hW', length_run]
  have keep : ∀ a < w.length, W'.getD a false = w.getD a false := fun a ha => run_getD_lt _ _ _ ha
  have hι : ∀ q < 2 * n + 2, ιZ n ℓ Z R.2 q < w.length + R.1.length := by
    intro q hq; unfold ιZ; split_ifs with h1 h2 h3 h4 h5
    all_goals first | omega | skip
    have hlen : (jobsZ n ℓ Z).length = n := by simp [jobsZ, h4]
    exact (v (q - n) (by omega)).1
  have hrd : readIn (2 * n + 2) (ιZ n ℓ Z R.2) W' = uL n ℓ (zero Z g) := by
    apply list_ext_getD _ _ (by rw [readIn_length, uL_len])
    intro q hq; rw [readIn_length] at hq
    rw [readIn_getD _ _ _ _ hq, uL_getD]
    unfold ιZ
    by_cases h1 : q < n
    · simp only [h1, if_true]
      by_cases h2 : q ∈ Z
      · simp only [h2, if_true]; rw [keep n (by omega), hF]; simp [zero, h2]
      · simp only [h2, if_false]; rw [keep q (by omega), hg q h1]; simp [zero, h2]
    simp only [h1, if_false]
    by_cases h2 : q < 2 * n
    swap
    · simp only [h2, if_false]
      by_cases h3 : q = 2 * n
      · simp only [h3, if_true]; rw [keep n (by omega), hF]; simp
      · simp only [h3, if_false]; rw [keep (n + 1) (by omega), hT]; simp [show q = 2 * n + 1 by omega]
    simp only [h2, if_true]
    by_cases h4 : ℓ = 0
    · simp only [h4, if_true]; rw [keep (n + 1) (by omega), hT]; unfold zl; simp
    simp only [h4, if_false]
    have hlen : (jobsZ n ℓ Z).length = n := by simp [jobsZ, h4]
    rw [(v (q - n) (by omega)).2]
    have hjob : (jobsZ n ℓ Z).getD (q - n) (0, []) = (ℓ, (List.range n).filter fun a => decide (a ∉ Z ∧ a ≠ q - n)) := by
      simp only [jobsZ, h4, if_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp
    rw [hjob]
    unfold zl
    congr 1
    rw [List.map_congr_left (fun a ha => by simp at ha; exact hg a ha.1)]
    rw [cntF (fun a => a ∉ Z ∧ a ≠ q - n) g n]
    rw [show (Finset.range n).filter (fun a => (a ∉ Z ∧ a ≠ q - n) ∧ g a = true) =
        (Finset.range n).filter (fun a => a ≠ q - n ∧ zero Z g a = true) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, zero]
      by_cases ha : a ∈ Z <;> simp [ha]]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [leaf]
    rw [← hR, run_append, ← hW', ← LW]
    rw [run_emb (2 * n + 2) W'.length (ιZ n ℓ Z R.2) W' rfl (fun q hq => by rw [LW]; exact hι q hq), hrd]
    rfl
  · simp only [leaf]
    rw [← hR]
    have := embIdx_lt (2 * n + 2) (w.length + R.1.length) (ιZ n ℓ Z R.2) hι (drCirc n C).gates.length _ (drCirc_out n C hC)
    simp only [List.length_append, List.length_map]; omega
  · simp only [leaf]
    rw [← hR]
    intro g' hg'
    rw [List.mem_append] at hg'
    rcases hg' with hg' | hg'
    · exact m1 g' hg'
    · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hg'
      have := drCirc_mono n C hC g'' hg''
      exact ⟨this.1, by simp [embGate, this.2]⟩
  · simp only [leaf]
    rw [← hR, List.length_append, List.length_map, l1]
    have hc : jobCost (jobsZ n ℓ Z) ≤ 2 * n ^ 3 := by
      unfold jobsZ; split_ifs with h0
      · simp [jobCost]
      · refine (jobCost_le _ (n * (2 * ℓ - 1)) ?_).trans ?_
        · intro jb hjb; simp only [List.mem_map, List.mem_range] at hjb
          obtain ⟨i, _, rfl⟩ := hjb
          exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))
        · simp only [List.length_map, List.length_range]
          have : 2 * ℓ - 1 ≤ 2 * n := by omega
          calc n * (n * (2 * ℓ - 1)) ≤ n * (n * (2 * n)) := by gcongr
            _ = 2 * n ^ 3 := by ring
    omega


def seqB (B : ℕ → ℕ → List Gate × ℕ) (m b : ℕ) : List Gate × List ℕ :=
  (List.range m).foldl (fun acc c => (acc.1 ++ (B c (b + acc.1.length)).1, acc.2 ++ [(B c (b + acc.1.length)).2])) ([], [])

lemma seqB_spec' {n : ℕ} {g : ℕ → Bool} (B : ℕ → ℕ → List Gate × ℕ) (val : ℕ → Bool) (cost : ℕ → ℕ) (m : ℕ)
    (hB : ∀ c < m, ∀ w', Gd n g w' → (run (B c w'.length).1 w').getD (B c w'.length).2 false = val c ∧
      (B c w'.length).2 < w'.length + (B c w'.length).1.length ∧ Mono (B c w'.length).1 ∧ (B c w'.length).1.length ≤ cost c)
    (w : List Bool) (hw : Gd n g w) :
    (seqB B m w.length).2.length = m ∧
    (∀ c < m, (seqB B m w.length).2.getD c 0 < w.length + (seqB B m w.length).1.length ∧
      (run (seqB B m w.length).1 w).getD ((seqB B m w.length).2.getD c 0) false = val c) ∧
    Mono (seqB B m w.length).1 ∧ (seqB B m w.length).1.length ≤ ((List.range m).map cost).sum := by
  induction m with
  | zero => simp [seqB, Mono]
  | succ m ih =>
    obtain ⟨l2, v, mo, sz⟩ := ih (fun c hc => hB c (by omega))
    have split : seqB B (m + 1) w.length = ((seqB B m w.length).1 ++ (B m (w.length + (seqB B m w.length).1.length)).1,
        (seqB B m w.length).2 ++ [(B m (w.length + (seqB B m w.length).1.length)).2]) := by
      simp [seqB, List.range_succ, List.foldl_append]
    set A := seqB B m w.length with hA
    set W' := run A.1 w with hW'
    have LW : W'.length = w.length + A.1.length := by rw [hW', length_run]
    obtain ⟨b1, b2, b3, b4⟩ := hB m (by omega) W' (Gd_run hw _)
    rw [LW] at b1 b2 b3 b4
    rw [split]
    refine ⟨by simp [l2], ?_, ?_, ?_⟩
    · intro c hc
      rw [run_append, ← hW']
      rcases Nat.lt_or_ge c m with h | h
      · rw [List.getD_append _ _ _ _ (by rw [l2]; exact h)]
        obtain ⟨v1, v2⟩ := v c h
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [run_getD_lt _ _ _ (by rw [LW]; exact v1), v2]
      · have hc' : c = m := by omega
        subst hc'
        rw [List.getD_append_right _ _ _ _ (by rw [l2]), l2, Nat.sub_self]
        simp only [List.getD_cons_zero]
        exact ⟨by simp; omega, b1⟩
    · intro g' hg'; rw [List.mem_append] at hg'
      rcases hg' with hg' | hg'
      · exact mo g' hg'
      · exact b3 g' hg'
    · rw [List.length_append, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega

def P (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + n * P n k

def bS (n : ℕ) (C : Circuit) (ℓ : ℕ) : ℕ → List ℕ → ℕ → List Gate × ℕ
  | 0, Z, b => leaf n C ℓ Z b
  | k + 1, Z, b =>
    let r := seqB (fun j b' => bS n C ℓ k (j :: Z) b') n b
    (r.1 ++ thGates (b + r.1.length) (n - ℓ) n r.2, thOut (b + r.1.length) (n - ℓ) n r.2)

lemma zero_cons (j : ℕ) (Z : List ℕ) (g : ℕ → Bool) : zero (j :: Z) g = zero [j] (zero Z g) := by
  funext a; simp only [zero, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  by_cases h1 : a = j <;> by_cases h2 : a ∈ Z <;> simp [h1, h2]

lemma cnt_range (g : ℕ → Bool) (n : ℕ) : cnt ((List.range n).map g) = ((Finset.range n).filter (fun a => g a = true)).card := by
  have := cntF (fun _ => True) g n
  simpa using this

lemma cnt_map_getD (l : List ℕ) (m : ℕ) (hl : l.length = m) (f : ℕ → Bool) :
    cnt (l.map f) = ((Finset.range m).filter (fun j => f (l.getD j 0) = true)).card := by
  have : l.map f = (List.range m).map (fun j => f (l.getD j 0)) := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [this, cnt_range]

lemma bS_spec {n : ℕ} {C : Circuit} (hC : FanInTwo C) (ℓ : ℕ) (g : ℕ → Bool) :
    ∀ k, ℓ + k ≤ n → ∀ Z w, Gd n g w →
    (run (bS n C ℓ k Z w.length).1 w).getD (bS n C ℓ k Z w.length).2 false = Ss n C ℓ k (zero Z g) ∧
    (bS n C ℓ k Z w.length).2 < w.length + (bS n C ℓ k Z w.length).1.length ∧
    Mono (bS n C ℓ k Z w.length).1 ∧
    (bS n C ℓ k Z w.length).1.length ≤ ((drCirc n C).gates.length + 2 * n ^ 3) * P n k := by
  intro k
  induction k with
  | zero =>
    intro hk Z w hw
    obtain ⟨a1, a2, a3, a4⟩ := leaf_spec hC ℓ (by omega) Z g w hw
    exact ⟨a1, a2, a3, by simp [bS, P]; exact a4⟩
  | succ k ih =>
    intro hk Z w hw
    obtain ⟨l2, v, mo, sz⟩ := seqB_spec' (n := n) (g := g) (fun j b' => bS n C ℓ k (j :: Z) b')
      (fun j => Ss n C ℓ k (zero (j :: Z) g)) (fun _ => ((drCirc n C).gates.length + 2 * n ^ 3) * P n k) n
      (fun c _ w' hw' => ih (by omega) (c :: Z) w' hw') w hw
    set r := seqB (fun j b' => bS n C ℓ k (j :: Z) b') n w.length with hr
    set W' := run r.1 w with hW'
    have LW : W'.length = w.length + r.1.length := by rw [hW', length_run]
    have hGd := Gd_run hw r.1
    obtain ⟨t1, t2, t3, t4⟩ := th_spec W' (n - ℓ) n (by omega) (by rw [LW]; have := hw.1; omega) hGd.2.2.1 r.2
      (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have := (v i (by omega)).1
        rw [List.getD_eq_getElem _ _ hi] at this; rw [LW]; exact this)
    rw [LW] at t1 t2 t3 t4
    have hb : bS n C ℓ (k + 1) Z w.length = (r.1 ++ thGates (w.length + r.1.length) (n - ℓ) n r.2,
        thOut (w.length + r.1.length) (n - ℓ) n r.2) := rfl
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only
      rw [run_append, ← hW', t3, cnt_map_getD r.2 n l2]
      simp only [Ss]
      have hfc : (Finset.range n).filter (fun j => W'.getD (r.2.getD j 0) false = true) =
          (Finset.range n).filter (fun j => Ss n C ℓ k (zero [j] (zero Z g)) = true) :=
        Finset.filter_congr (fun j hj => by rw [Finset.mem_range] at hj; rw [(v j hj).2, zero_cons])
      rw [hfc]
    · simp only [List.length_append]; omega
    · intro g' hg'; simp only at hg'; rw [List.mem_append] at hg'
      rcases hg' with hg' | hg'
      · exact mo g' hg'
      · exact t4 g' hg'
    · simp only [List.length_append, t1, List.length_map, List.map_const', List.length_range, List.sum_replicate,
        smul_eq_mul] at sz ⊢
      rw [l2]
      have h2 : n * (2 * (n - ℓ) - 1) ≤ 2 * n ^ 3 := by
        have a1 : 2 * (n - ℓ) - 1 ≤ 2 * n := by omega
        have a2 : n * (2 * (n - ℓ) - 1) ≤ n * (2 * n) := Nat.mul_le_mul_left _ a1
        have a3 : n ^ 2 ≤ n ^ 3 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp
          · exact Nat.pow_le_pow_right h (by norm_num)
        have a4 : n * (2 * n) = 2 * n ^ 2 := by ring
        omega
      simp only [P]
      set Bc := (drCirc n C).gates.length + 2 * n ^ 3
      rw [show Bc * (1 + n * P n k) = Bc + n * (Bc * P n k) by ring]
      have : 2 * n ^ 3 ≤ Bc := by simp [Bc]
      omega


def G0 : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]

def rootB (n : ℕ) (C : Circuit) (e W : ℕ) : List Gate × List ℕ :=
  seqB (fun K b => bS n C (e + W - 1 - K) K [] b) W (n + 2)

def build (n : ℕ) (C : Circuit) (e W : ℕ) : Circuit :=
  ⟨G0 ++ (rootB n C e W).1 ++ thGates (n + 2 + (rootB n C e W).1.length) 1 n (rootB n C e W).2,
   thOut (n + 2 + (rootB n C e W).1.length) 1 n (rootB n C e W).2⟩

lemma run_G0 (x : List Bool) : run G0 x = x ++ [false, true] := by
  simp [G0, run, stepW, GateOp.eval]

lemma Gd_base (n : ℕ) (x : List Bool) (hx : x.length = n) : Gd n (fun a => x.getD a false) (x ++ [false, true]) := by
  refine ⟨by simp [hx], fun a ha => List.getD_append _ _ _ _ (by omega), ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hx]
  · rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hx]

lemma zero_nil (g : ℕ → Bool) : zero [] g = g := by funext a; simp [zero]

lemma P_le (n : ℕ) : ∀ k, P n k ≤ (n + 1) ^ k := by
  intro k; induction k with
  | zero => simp [P]
  | succ k ih =>
    simp only [P]
    have : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc 1 + n * P n k ≤ 1 + n * (n + 1) ^ k := by gcongr
      _ ≤ (n + 1) ^ k + n * (n + 1) ^ k := by omega
      _ = (n + 1) ^ (k + 1) := by ring

lemma geom (n : ℕ) : ∀ W, n * ((List.range W).map fun K => (n + 1) ^ K).sum + 1 = (n + 1) ^ W := by
  intro W; induction W with
  | zero => simp
  | succ W ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_add,
      Nat.add_right_comm, ih]; ring

lemma bern (n : ℕ) (hn : 1 ≤ n) : ∀ W, W + 1 ≤ (n + 1) ^ W := by
  intro W; induction W with
  | zero => simp
  | succ W ih =>
    have h1 : 1 ≤ (n + 1) ^ W := Nat.one_le_pow _ _ (by omega)
    have : (n + 1) ^ (W + 1) = (n + 1) ^ W * n + (n + 1) ^ W := by ring
    have h2 : (n + 1) ^ W ≤ (n + 1) ^ W * n := Nat.le_mul_of_pos_right _ hn
    omega

lemma sum_le_mul (B : ℕ) (f h : ℕ → ℕ) (hf : ∀ K, f K ≤ B * h K) : ∀ W,
    ((List.range W).map f).sum ≤ B * ((List.range W).map h).sum := by
  intro W; induction W with
  | zero => simp
  | succ W ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, Nat.mul_add]
    simp only [List.map_singleton, List.sum_singleton]
    have := hf W; omega

lemma main_list (n : ℕ) (C : Circuit) (hC : FanInTwo C) (e W : ℕ) (hW : 1 ≤ W) (hn : e + W - 1 ≤ n) (x : List Bool) (hx : x.length = n) :
    (build n C e W).eval x = Mv n C e W (fun a => x.getD a false) ∧
    Mono (build n C e W).gates ∧
    (build n C e W).gates.length ≤ 2 + ((drCirc n C).gates.length + 2 * n ^ 3) * ((List.range W).map fun K => (n + 1) ^ K).sum + W := by
  set g := fun a => x.getD a false
  have hw := Gd_base n x hx
  have hlen : (x ++ [false, true]).length = n + 2 := by simp [hx]
  obtain ⟨l2, v, mo, sz⟩ := seqB_spec' (n := n) (g := g) (fun K b => bS n C (e + W - 1 - K) K [] b)
    (fun K => Ss n C (e + W - 1 - K) K (zero [] g)) (fun K => ((drCirc n C).gates.length + 2 * n ^ 3) * P n K) W
    (fun K hK w' hw' => bS_spec hC (e + W - 1 - K) g K (by omega) [] w' hw') (x ++ [false, true]) hw
  rw [hlen] at l2 v mo sz
  set R := rootB n C e W with hR
  have hR' : seqB (fun K b => bS n C (e + W - 1 - K) K [] b) W (n + 2) = R := rfl
  rw [hR'] at l2 v mo sz
  set W' := run R.1 (x ++ [false, true]) with hW'
  have LW : W'.length = n + 2 + R.1.length := by rw [hW', length_run, hlen]
  have hGd := Gd_run hw R.1
  obtain ⟨t1, t2, t3, t4⟩ := th_spec W' 1 n le_rfl (by rw [LW]; omega) hGd.2.2.1 R.2
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := (v i (by omega)).1
      rw [List.getD_eq_getElem _ _ hi] at this; rw [LW]; exact this)
  rw [LW] at t1 t2 t3 t4
  refine ⟨?_, ?_, ?_⟩
  · unfold Circuit.eval build
    rw [wires_eq]
    simp only [run_append, run_G0]
    rw [← hR, ← hW', t3, cnt_map_getD R.2 W l2]
    unfold Mv
    congr 2
    congr 1
    apply Finset.filter_congr
    intro K hK; rw [Finset.mem_range] at hK
    rw [(v K hK).2, zero_nil]
  · intro g' hg'
    simp only [build, List.mem_append] at hg'
    rcases hg' with (hg' | hg') | hg'
    · simp [G0] at hg'; rcases hg' with rfl | rfl <;> simp
    · exact mo g' hg'
    · exact t4 g' hg'
  · simp only [build, List.length_append]
    rw [← hR, t1, l2]
    have hG0 : G0.length = 2 := rfl
    rw [hG0]
    have := sum_le_mul ((drCirc n C).gates.length + 2 * n ^ 3) (fun K => ((drCirc n C).gates.length + 2 * n ^ 3) * P n K)
      (fun K => (n + 1) ^ K) (fun K => Nat.mul_le_mul_left _ (P_le n K)) W
    omega

lemma cd_ofFn {n : ℕ} (X : Fin n → Bool) :
    cd n (fun a => (List.ofFn X).getD a false) = (Finset.univ.filter (fun i : Fin n => X i = true)).card := by
  unfold cd
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h; simpa [ha] using h
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.2, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simpa [i.2] using hi

lemma gl_fn {n : ℕ} (g : ℕ → Bool) : gl n g = List.ofFn (fun i : Fin n => g i) := by
  apply List.ext_getElem (by simp [gl])
  intro i h1 h2; simp [gl]

lemma cd_fn {n : ℕ} (g : ℕ → Bool) : cd n g = (Finset.univ.filter (fun i : Fin n => g i = true)).card := by
  unfold cd
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨⟨a, ha⟩, h, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩

lemma main :
    ∀ (n s e W : ℕ) (f : (Fin n → Bool) → Bool),
    1 ≤ n → 1 ≤ W → e + W - 1 ≤ n →
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 →
      e ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + W - 1 →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ 2 * (s + (n + 1) ^ 2) * (n + 1) ^ W ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 →
        M.eval (List.ofFn x) = f x := by
  intro n s e W f hn hW hen hC hmono
  obtain ⟨C, hFC, hsz, hev⟩ := hC
  have hEv : ∀ g : ℕ → Bool, Ev n C g = f (fun i : Fin n => g i) := by
    intro g; unfold Ev; rw [gl_fn, hev]
  have hB : BM n C e (e + W - 1) := by
    intro g h h1 h2 h3 h4 hgh hg
    rw [hEv] at hg ⊢
    rw [cd_fn] at h1 h2 h3 h4
    exact hmono _ _ h1 h2 h3 h4 (fun i hi => hgh i i.2 hi) hg
  have ML := main_list n C hFC e W hW hen (List.replicate n false) (by simp)
  refine ⟨build n C e W, ?_, ?_, ?_⟩
  · intro g hg
    have := ML.2.1 g hg
    refine ⟨?_, this.2⟩
    rcases this.1 with h | h <;> simp [h]
  · have hl := ML.2.2
    have hD := drCirc_size n C hFC
    unfold Circuit.size at hsz hD ⊢
    set Bc := (drCirc n C).gates.length + 2 * n ^ 3
    set S := ((List.range W).map fun K => (n + 1) ^ K).sum
    set T := (n + 1) ^ W
    set len := (build n C e W).gates.length
    have hS : n * S + 1 = T := geom n W
    have hb : W + 1 ≤ T := bern n hn W
    have hBc : Bc ≤ 2 * s + 2 * n ^ 3 := by simp only [Bc]; omega
    have k1 : n * len ≤ 2 * n + Bc * T + n * W := by
      have : n * len ≤ n * (2 + Bc * S + W) := Nat.mul_le_mul_left _ hl
      have e1 : n * (2 + Bc * S + W) = 2 * n + Bc * (n * S) + n * W := by ring
      have : Bc * (n * S) ≤ Bc * T := Nat.mul_le_mul_left _ (by omega)
      omega
    have k2 : Bc * T ≤ 2 * s * T + 2 * n ^ 3 * T := by
      have := Nat.mul_le_mul_right T hBc; nlinarith
    have k3 : 2 * s * T ≤ 2 * n * s * T := by
      have : 2 * s * T * 1 ≤ 2 * s * T * n := Nat.mul_le_mul_left _ hn
      nlinarith
    have k4 : 2 * n + n * W ≤ 2 * n * T := by nlinarith
    have k5 : 2 * n * T ≤ (4 * n ^ 2 + 2 * n) * T := by
      apply Nat.mul_le_mul_right; nlinarith
    have k6 : n * (2 * (s + (n + 1) ^ 2) * T) = 2 * n * s * T + 2 * n ^ 3 * T + (4 * n ^ 2 + 2 * n) * T := by ring
    have : n * len ≤ n * (2 * (s + (n + 1) ^ 2) * T) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  · intro X h1 h2
    have hx : (List.ofFn X).length = n := by simp
    rw [(main_list n C hFC e W hW hen _ hx).1]
    rw [Mv_eq hFC e W hW hen hB _ (by rw [cd_ofFn]; exact h1) (by rw [cd_ofFn]; exact h2), hEv]
    congr 1; funext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

end PEqualNP.Outside.L_clb_468_aux

theorem PEqualNP.Outside.L_clb_468 :
    ∀ (n s e W : ℕ) (f : (Fin n → Bool) → Bool),
    1 ≤ n → 1 ≤ W → e + W - 1 ≤ n →
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 →
      e ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + W - 1 →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ 2 * (s + (n + 1) ^ 2) * (n + 1) ^ W ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 →
        M.eval (List.ofFn x) = f x :=
  PEqualNP.Outside.L_clb_468_aux.main
