import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.MetaComplexity

namespace Shannon

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end Shannon

namespace Shannon

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem shannon_count_le (n s : ℕ) (h : s + 4 ≤ 5 * 2 ^ n) : s ≤ (n + 2) * 2 ^ n := by
  have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by grind
  rcases small with rfl | rfl | rfl | h3
  · grind
  · grind
  · grind
  · have h5 : 5 * 2 ^ n ≤ (n + 2) * 2 ^ n := by simp [*]
    grind

theorem hasCircuitSize_all (n : ℕ) (f : (Fin n → Bool) → Bool) :
    HasCircuitSize n f ((n + 2) * 2 ^ n) := by
  obtain ⟨gs, out, ok, len, _, ev⟩ := shannon n f n le_rfl
  refine ⟨⟨gs, out⟩, ok, ?_, ?_⟩
  · have hs : gs.length ≤ (n + 2) * 2 ^ n := shannon_count_le n gs.length len
    exact hs
  · intro x
    have h := ev (List.ofFn x) (by simp)
    have hx : (fun i : Fin n => (List.ofFn x).getD (i : ℕ) false) = x := by simp
    rw [hx] at h
    exact h

end Shannon

namespace PendantUpper

namespace PendantGateBound

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

private def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

private def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

private def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

private lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

private lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

private lemma run_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, step, List.length_append,
      List.length_cons, List.length_nil]; omega

private lemma run_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

private def old (k o : ℕ) : ℕ := if o < k then o else o + 1

private lemma read_old (w : List Bool) (o : ℕ) (v : Bool) :
    (w ++ [v]).getD (old w.length o) false = w.getD o false := by
  unfold old
  split
  · exact List.getD_append _ _ _ _ (by assumption)
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private def tailGates (i j k o : ℕ) : List Gate :=
  [⟨GateOp.and, [i, j]⟩, ⟨GateOp.or, [old k o, k]⟩]

private lemma tail_eval (w : List Bool) (i j o : ℕ) :
    ((tailGates i j w.length o).foldl step w).getD (w.length + 1) false =
      (w.getD o false || (w.getD i false && w.getD j false)) := by
  let a := GateOp.and.eval ([i, j].map fun k => w.getD k false)
  let t := w ++ [a]
  have hlen : t.length = w.length + 1 := by simp [t]
  have hand : t.getD w.length false = a := getD_snoc_eq _ _ _
  have hout : t.getD (old w.length o) false = w.getD o false := read_old _ _ _
  change (t ++ [GateOp.or.eval ([old w.length o, w.length].map fun k => t.getD k false)]).getD
    (w.length + 1) false = _
  rw [← hlen, getD_snoc_eq]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    id_eq, Bool.or_false, hout, hand, a, List.all_cons, List.all_nil, Bool.and_true]

private lemma input_read {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (List.ofFn x).getD (i : ℕ) false = x i := by simp

end PendantGateBound

open PendantGateBound PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem bound : ∀ (n s : ℕ) (f : (Fin n → Bool) → Bool) (v : Fin n), PEqualNP.MetaComplexity.HasCircuitSize n f s → PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => f (fun i : Fin n => x i.castSucc) || (x v.castSucc && x (Fin.last n))) (s + 2) := by
  intro n s f v hs
  obtain ⟨C, hok, hsz, hev⟩ := relabel_size Fin.castSucc f s hs
  let k := n + 1 + C.gates.length
  refine ⟨⟨C.gates ++ tailGates v.val n k C.output, k + 1⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact hok g h
    · simp only [tailGates, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  · change (C.gates ++ tailGates v.val n k C.output).length ≤ s + 2
    have : C.gates.length ≤ s := hsz
    simp [tailGates]; omega
  · intro x
    let w := C.gates.foldl step (List.ofFn x)
    have hk : w.length = k := by simp [w, run_length, k]
    have hinput (i : Fin (n + 1)) : w.getD i.val false = x i := by
      rw [show w.getD i.val false = (List.ofFn x).getD i.val false from
        run_keep _ _ _ (by simpa using i.isLt)]
      exact input_read x i
    have hv : w.getD v.val false = x v.castSucc := hinput v.castSucc
    have hn : w.getD n false = x (Fin.last n) := hinput (Fin.last n)
    have hout : w.getD C.output false = f (fun i => x i.castSucc) := hev x
    change ((C.gates ++ tailGates v.val n k C.output).foldl step (List.ofFn x)).getD (k + 1) false = _
    rw [List.foldl_append]
    change ((tailGates v.val n k C.output).foldl step w).getD (k + 1) false = _
    rw [← hk, tail_eval, hout, hv, hn]

end PendantUpper

namespace PendantLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  induction gs₁ generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, wiresFrom_cons, ih]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

private lemma getD_snoc_lt {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_snoc_eq {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i = l.length) :
    (l ++ [x]).getD i d = x := by
  subst hi
  simp [List.getD]

private lemma getD_snoc_ne {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i ≠ l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  by_cases hlt : i < l.length
  · exact getD_snoc_lt l x d i hlt
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by simp; omega)]
    exact getD_snoc_lt _ _ _ _ hi

private def OkGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def NOkGate (g : Gate) : Prop :=
  OkGate g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

private lemma normGate_nok (g : Gate) (h : OkGate g) : NOkGate (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this
    exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this
    exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩
    · simp [normGate]
    · simp [normGate]

private lemma wiresFrom_norm (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, wiresFrom_cons, wiresFrom_cons, normGate_eval, ih]

private def statVal (w : List Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

private def statValid (m : ℕ) : Bool ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

private def simpNot (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

private def simpAnd (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simpOr (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simplifyGate (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    Option Gate × (Bool ⊕ ℕ) :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

private lemma simplifyGate_ok (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    ∀ g ∈ (simplifyGate op m ins).1, OkGate g := by
  intro g hg
  cases op <;> simp only [simplifyGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg
    subst hg; simp [OkGate]
  · simp at hg
  · simp at hg

private lemma simplifyGate_none_of_const (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplifyGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplifyGate, simpNot]

private lemma simplifyGate_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Bool ⊕ ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplifyGate op w.length ins).1.toList.length)
      (simplifyGate op w.length ins).2 ∧
    statVal (wiresFrom (simplifyGate op w.length ins).1.toList w)
      (simplifyGate op w.length ins).2 = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplifyGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

private def elimStep (m : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  let r := simplifyGate g.op (m + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

private def elimPass (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  gs.foldl (elimStep m) acc

private lemma elimPass_cons (m : ℕ) (g : Gate) (gs : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m (g :: gs) acc = elimPass m gs (elimStep m acc g) := rfl

private lemma toList_opt_len_le {α : Type*} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

private lemma elimPass_ok (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (h : ∀ g ∈ acc.2, OkGate g) : ∀ g ∈ (elimPass m gs acc).2, OkGate g := by
  induction gs generalizing acc with
  | nil => exact h
  | cons g gs ih =>
    rw [elimPass_cons]
    apply ih
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplifyGate_ok _ _ _ g' (by simpa using h1)

private lemma elimPass_len (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (elimPass m gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elimPass]
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    have h1 := ih (elimStep m acc g)
    have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    omega

private lemma elimPass_len_lt (m k : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, NOkGate g) (hk : k < acc.1.length)
    (hc : ∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c)
    (hex : ∃ g ∈ gs, k ∈ g.inputs) :
    (elimPass m gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => obtain ⟨g, hg, _⟩ := hex; simp at hg
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplifyGate_none_of_const
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep m acc g).2.length = acc.2.length := by
        simp only [elimStep, hnone, Option.toList_none, List.append_nil]
      have := elimPass_len m gs (elimStep m acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          exact ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩)
        hex'
      have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private def ElimInv (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) : Prop :=
  w_in.length = m ∧
  acc.1.length = w_old.length ∧
  ∀ i : ℕ,
    statValid (m + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 w_in) (acc.1.getD i (Sum.inl false)) = w_old.getD i false

private lemma elimInv_step (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) (hok : OkGate g)
    (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (w_old ++ [g.op.eval (g.inputs.map fun i => w_old.getD i false)])
      (elimStep m acc g) := by
  obtain ⟨hwin, hlen, hi⟩ := hinv
  set w_new := wiresFrom acc.2 w_in with hw_new
  have hw_len : w_new.length = m + acc.2.length := by
    rw [hw_new, wiresFrom_length, hwin]
  set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
  have hins_len : ins.length ≤ 2 := by simp [hins]; exact hok.2
  have hins_val : ∀ s ∈ ins, statValid w_new.length s := by
    intro s hs
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hs
    rw [hw_len]
    exact (hi idx).1
  have hsound := simplifyGate_sound g.op hok.1 w_new ins hins_len hins_val
  rw [hw_len] at hsound
  refine ⟨hwin, by simp [elimStep, hlen], ?_⟩
  intro i
  simp only [elimStep]
  by_cases hieq : i = acc.1.length
  · rw [getD_snoc_eq _ _ _ _ hieq, getD_snoc_eq _ _ _ _ (by omega)]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      exact hsound.1
    · rw [wiresFrom_append, ← hw_new, hsound.2]
      congr 1
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro idx _
      exact (hi idx).2
  · rw [getD_snoc_ne _ _ _ _ hieq, getD_snoc_ne _ _ _ _ (by omega)]
    have ⟨hv, hval⟩ := hi i
    refine ⟨?_, ?_⟩
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c => trivial
      | inr j =>
        rw [hst] at hv
        simp only [statValid, List.length_append] at hv ⊢
        omega
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c =>
        rw [hst] at hval
        exact hval
      | inr j =>
        rw [hst] at hv hval
        simp only [statValid] at hv
        simp only [statVal] at hval ⊢
        rw [wiresFrom_append, ← hw_new, wiresFrom_getD_lt _ _ _ (by omega)]
        exact hval

private lemma elimInv_pass (m : ℕ) (w_in : List Bool) (gs : List Gate)
    (w_old : List Bool) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, OkGate g) (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (wiresFrom gs w_old) (elimPass m gs acc) := by
  induction gs generalizing w_old acc with
  | nil => exact hinv
  | cons g gs ih =>
    rw [wiresFrom_cons, elimPass_cons]
    exact ih _ _ (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (elimInv_step m w_in w_old acc g (hok g List.mem_cons_self) hinv)

private lemma wiresFrom_agree (gs : List Gate) (B : Set ℕ) (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length) (hB : ∀ b ∈ B, b < w₁.length)
    (hagree : ∀ i ∉ B, w₁.getD i false = w₂.getD i false)
    (hread : ∀ g ∈ gs, ∀ i ∈ g.inputs, i ∉ B) :
    (wiresFrom gs w₁).length = (wiresFrom gs w₂).length ∧
    ∀ i ∉ B, (wiresFrom gs w₁).getD i false = (wiresFrom gs w₂).getD i false := by
  induction gs generalizing w₁ w₂ with
  | nil => exact ⟨hlen, hagree⟩
  | cons g gs ih =>
    rw [wiresFrom_cons, wiresFrom_cons]
    have hmap : (g.inputs.map fun i => w₁.getD i false) =
        (g.inputs.map fun i => w₂.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact hagree i (hread g List.mem_cons_self i hi)
    rw [hmap]
    apply ih
    · simp [hlen]
    · intro b hb; simp; have := hB b hb; omega
    · intro i hi
      by_cases hlt : i < w₁.length
      · rw [getD_snoc_lt _ _ _ _ hlt, getD_snoc_lt _ _ _ _ (by omega)]
        exact hagree i hi
      · by_cases heq : i = w₁.length
        · rw [getD_snoc_eq _ _ _ _ heq, getD_snoc_eq _ _ _ _ (by omega)]
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)]
    · intro g' hg'
      exact hread g' (List.mem_cons_of_mem _ hg')

private lemma ofFn_getD_lt {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_ofFn]

private def initVar (m : ℕ) (v : Fin m) (b : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn fun i : Fin m => if i = v then Sum.inl b else Sum.inr (i : ℕ)

private lemma elimInv_initVar (m : ℕ) (v : Fin m) (b : Bool) (x : Fin m → Bool) :
    ElimInv m (List.ofFn x) (List.ofFn (Function.update x v b)) (initVar m v b, []) := by
  refine ⟨by simp, by simp [initVar], ?_⟩
  intro i
  by_cases hi : i < m
  · have hget : (initVar m v b).getD i (Sum.inl false) =
        if (⟨i, hi⟩ : Fin m) = v then Sum.inl b else Sum.inr i := by
      rw [initVar, ofFn_getD_lt _ _ _ hi]
    rw [hget]
    by_cases heq : (⟨i, hi⟩ : Fin m) = v
    · simp only [heq, ↓reduceIte, statValid, statVal]
      rw [ofFn_getD_lt _ _ _ hi, heq, Function.update_self]
      exact ⟨trivial, rfl⟩
    · simp only [heq, ↓reduceIte, statValid, statVal, wiresFrom_nil]
      refine ⟨by omega, ?_⟩
      rw [ofFn_getD_lt _ _ _ hi, ofFn_getD_lt _ _ _ hi, Function.update_of_ne heq]
  · rw [List.getD_eq_default _ _ (by simp [initVar]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

private lemma elim_one_var {m s : ℕ} {F : (Fin m → Bool) → Bool} (v : Fin m) (b : Bool)
    (hC : HasCircuitSize m F s)
    (hdep : ∃ x : Fin m → Bool, F (Function.update x v false) ≠ F (Function.update x v true))
    (hnc : ∃ x x' : Fin m → Bool, F (Function.update x v b) ≠ F (Function.update x' v b)) :
    1 ≤ s ∧ HasCircuitSize m (fun x => F (Function.update x v b)) (s - 1) := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  have hout_ne : C.output ≠ (v : ℕ) := by
    intro heq
    obtain ⟨x, x', hne⟩ := hnc
    have h1 := hev (Function.update x v b)
    have h2 := hev (Function.update x' v b)
    have hw1 : (C.wires (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have hw2 : (C.wires (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have e1 : F (Function.update x v b) = b := by
      rw [← h1]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw1
    have e2 : F (Function.update x' v b) = b := by
      rw [← h2]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw2
    exact hne (e1.trans e2.symm)
  have hex : ∃ g ∈ gs, (v : ℕ) ∈ g.inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, (v : ℕ) ∉ g.inputs := fun g hg hv => hno ⟨g, hg, hv⟩
    obtain ⟨x, hne⟩ := hdep
    have hag := wiresFrom_agree gs {(v : ℕ)}
      (List.ofFn (Function.update x v false))
      (List.ofFn (Function.update x v true))
      (by simp)
      (by intro u hu; simp at hu; subst hu; simp)
      (by
        intro i hi
        simp at hi
        by_cases hlt : i < m
        · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
            intro h; apply hi; exact congrArg Fin.val h
          rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
              Function.update_of_ne hne', Function.update_of_ne hne']
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)])
      (by
        intro g hg i hi hmem
        simp at hmem
        subst hmem
        exact hno' g hg hi)
    have hco : C.output ∉ ({(v : ℕ)} : Set ℕ) := by simpa using hout_ne
    have hEq := hag.2 C.output hco
    rw [hgs, wiresFrom_norm, wiresFrom_norm] at hEq
    exact hne ((hev _).symm.trans (hEq.trans (hev _)))
  set acc := elimPass m gs (initVar m v b, []) with hacc
  have hlen : acc.2.length + 1 ≤ gs.length := by
    have := elimPass_len_lt m (v : ℕ) gs (initVar m v b, []) hnok
      (by simp [initVar])
      ⟨b, by rw [initVar, ofFn_getD_lt _ _ _ v.isLt]; simp⟩
      hex
    rw [← hacc] at this
    simpa using this
  have hgs_len : gs.length = C.gates.length := by simp [hgs]
  have hsz' : C.gates.length ≤ s := hsz
  have hval : ∀ x : Fin m → Bool,
      statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
        F (Function.update x v b) := by
    intro x
    have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v b, [])
      (fun g hg => (hnok g hg).1) (elimInv_initVar m v b x)
    rw [← hacc] at hinv
    rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
    exact hev (Function.update x v b)
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    obtain ⟨x, x', hne⟩ := hnc
    have hx := hval x; have hx' := hval x'
    rw [hst] at hx hx'
    exact absurd (hx.symm.trans hx') hne
  | inr j =>
    refine ⟨by omega, ⟨acc.2, j⟩, elimPass_ok m gs _ (by simp), ?_, ?_⟩
    · show acc.2.length ≤ s - 1
      omega
    · intro x
      have := hval x
      rw [hst] at this
      exact this

namespace DropLast543

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

private def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

private def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

private def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

private lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

private lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

private lemma drop_last {n s : ℕ} (v : Fin n) (f : (Fin n → Bool) → Bool)
    (hc : HasCircuitSize (n + 1) (fun y => f (fun i => y i.castSucc)) s) :
    HasCircuitSize n f s := by
  let π : Fin (n + 1) → Fin n := Fin.lastCases v id
  have hz := relabel_size π (fun y : Fin (n + 1) → Bool => f (fun i => y i.castSucc)) s hc
  simpa [π, Function.comp_def] using hz

end DropLast543

theorem bound : ∀ (n s : ℕ) (f : (Fin n → Bool) → Bool) (v : Fin n), (∃ y y' : Fin n → Bool, f y ≠ f y') → (∃ x : Fin n → Bool, x v = true ∧ f x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => f (fun i : Fin n => x i.castSucc) || (x v.castSucc && x (Fin.last n))) s → ∃ s' : ℕ, s' + 1 ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize n f s' := by
  intro n s f v hnonconstant hwitness hc
  let F := fun x : Fin (n + 1) → Bool =>
    f (fun i : Fin n => x i.castSucc) || (x v.castSucc && x (Fin.last n))
  have hfix (x : Fin (n + 1) → Bool) (b : Bool) :
      F (Function.update x (Fin.last n) b) =
        (f (fun i : Fin n => x i.castSucc) || (x v.castSucc && b)) := by
    have hp (i : Fin n) : Function.update x (Fin.last n) b i.castSucc = x i.castSucc := by
      rw [Function.update_of_ne (ne_of_lt i.castSucc_lt_last)]
    simp only [F, hp, Function.update_self]
  obtain ⟨x, hv, hf⟩ := hwitness
  have hdep : ∃ y : Fin (n + 1) → Bool,
      F (Function.update y (Fin.last n) false) ≠ F (Function.update y (Fin.last n) true) := by
    refine ⟨Fin.snoc x false, ?_⟩
    simp [hfix, Fin.snoc_castSucc, hv, hf]
  have hnc : ∃ y y' : Fin (n + 1) → Bool,
      F (Function.update y (Fin.last n) false) ≠ F (Function.update y' (Fin.last n) false) := by
    obtain ⟨a, b, hab⟩ := hnonconstant
    refine ⟨Fin.snoc a false, Fin.snoc b false, ?_⟩
    simpa [hfix, Fin.snoc_castSucc] using hab
  obtain ⟨hs, hsmall⟩ := elim_one_var (F := F) (Fin.last n) false hc hdep hnc
  refine ⟨s - 1, by omega, DropLast543.drop_last v f ?_⟩
  simpa only [hfix, Bool.and_false, Bool.or_false] using hsmall

end PendantLower

namespace ForestUpper

namespace Kernel

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end Kernel

namespace Kernel

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end Kernel

namespace Kernel

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool Nat

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, (@Sum.inl Bool Nat) true)
  | Sum.inl c :: _ => (none, (@Sum.inl Bool Nat) (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, (@Sum.inr Bool Nat) m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, (@Sum.inl Bool Nat) true)
  | [Sum.inl c] => (none, (@Sum.inl Bool Nat) c)
  | [Sum.inr j] => (none, (@Sum.inr Bool Nat) j)
  | [Sum.inl c, Sum.inl d] => (none, (@Sum.inl Bool Nat) (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then (@Sum.inr Bool Nat) j else (@Sum.inl Bool Nat) false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then (@Sum.inr Bool Nat) j else (@Sum.inl Bool Nat) false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, (@Sum.inr Bool Nat) m)
  | _ => (none, (@Sum.inl Bool Nat) false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, (@Sum.inl Bool Nat) false)
  | [Sum.inl c] => (none, (@Sum.inl Bool Nat) c)
  | [Sum.inr j] => (none, (@Sum.inr Bool Nat) j)
  | [Sum.inl c, Sum.inl d] => (none, (@Sum.inl Bool Nat) (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then (@Sum.inl Bool Nat) true else (@Sum.inr Bool Nat) j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then (@Sum.inl Bool Nat) true else (@Sum.inr Bool Nat) j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, (@Sum.inr Bool Nat) m)
  | _ => (none, (@Sum.inl Bool Nat) false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, (@Sum.inl Bool Nat) false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, (@Sum.inl Bool Nat) c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k ((@Sum.inl Bool Nat) false) = (@Sum.inl Bool Nat) c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i ((@Sum.inl Bool Nat) false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i ((@Sum.inl Bool Nat) false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i ((@Sum.inl Bool Nat) false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i ((@Sum.inl Bool Nat) false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i ((@Sum.inl Bool Nat) false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => (@Sum.inr Bool Nat) i) ++ [(@Sum.inl Bool Nat) b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (@Sum.inr Bool Nat) i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output ((@Sum.inl Bool Nat) false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output ((@Sum.inl Bool Nat) false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output ((@Sum.inl Bool Nat) false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n ((@Sum.inl Bool Nat) false) = (@Sum.inl Bool Nat) b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end Kernel

namespace Gap548Circuit

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

theorem plug {m r s : ℕ} (f : (Fin m → Bool) → Bool) (H : (Fin (m+1) → Bool) → Bool)
    (hf : HasCircuitSize m f r) (hh : HasCircuitSize (m+1) H s)
    (live : ∃ x, f x = true) :
    HasCircuitSize m (fun x => H (Fin.snoc x (f x))) (r+s) := by
  obtain ⟨D,okD,szD,evD⟩ := hf
  let M := m + D.gates.length
  have len (x : Fin m → Bool) : (D.wires (List.ofFn x)).length = M := by
    have aux (gs : List Gate) (W : List Bool) :
        (gs.foldl step W).length = W.length + gs.length := by
      induction gs generalizing W with
      | nil => simp
      | cons h t ih => simp [List.foldl,ih,step]; omega
    change (D.gates.foldl step _).length = _
    rw [aux]; simp [M]
  have valid : D.output < M := by
    obtain ⟨x,hx⟩ := live
    by_contra! hx'
    have h := evD x
    unfold Circuit.eval at h
    rw [List.getD_eq_default _ _ (by rw [len]; exact hx'), hx] at h
    contradiction
  let π : Fin (m+1) → Fin M := Fin.snoc (fun i : Fin m => (⟨i.val, by dsimp [M]; omega⟩ : Fin M)) ⟨D.output,valid⟩
  obtain ⟨C,okC,szC,evC⟩ := relabel_size π H s hh
  refine ⟨⟨D.gates ++ C.gates,C.output⟩,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact okD g h
    · exact okC g h
  · change (D.gates++C.gates).length ≤ _
    change D.gates.length ≤ _ at szD
    change C.gates.length ≤ _ at szC
    simp; omega
  · intro x
    let W := D.wires (List.ofFn x)
    let z : Fin M → Bool := fun i => W.getD i.val false
    have ofz : List.ofFn z = W := by
      apply List.ext_getElem <;> simp [z,W,len]
    have hz : z ∘ π = Fin.snoc x (f x) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [z,π,W,Circuit.eval] using evD x
      · have keep (gs : List Gate) (w : List Bool) (j : Nat) (hj : j < w.length) :
            (gs.foldl step w).getD j false = w.getD j false := by
          induction gs generalizing w with
          | nil => rfl
          | cons h t ih =>
            rw [List.foldl_cons,ih (step w h) (by simp [step]; omega)]
            exact List.getD_append _ _ _ _ hj
        simp only [Function.comp_apply,π,Fin.snoc_castSucc]
        change (D.gates.foldl step (List.ofFn x)).getD j.val false = x j
        rw [keep _ _ _ (by simp)]
        simp [List.getD_eq_getElem]
    have h : C.eval (List.ofFn z) = H (z ∘ π) := evC z
    rw [hz] at h
    change ((D.gates ++ C.gates).foldl step _).getD C.output false = _
    rw [List.foldl_append]
    change (C.gates.foldl step W).getD C.output false = _
    change (C.gates.foldl step (List.ofFn z)).getD C.output false = _ at h
    rw [ofz] at h
    exact h
end Gap548Circuit
namespace Gap548Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem weaken {m s t : ℕ} {f : (Fin m → Bool) → Bool}
    (h : HasCircuitSize m f s) (hle : s ≤ t) : HasCircuitSize m f t := by
  obtain ⟨C, ok, sz, ev⟩ := h
  exact ⟨C,ok,sz.trans hle,ev⟩
theorem input {m : ℕ} (i : Fin m) : HasCircuitSize m (fun x => x i) 0 := by
  refine ⟨⟨[],i.val⟩,by simp [FanInTwo],by simp [Circuit.size],?_⟩
  intro x; simp [Circuit.eval,Circuit.wires,List.getD_eq_getElem]
theorem addWire {m : ℕ} (a b : Fin m) (op : GateOp) (ho : op = .and ∨ op = .or) :
    HasCircuitSize m (fun x => op.eval [x a,x b]) 1 := by
  refine ⟨⟨[⟨op,[a,b]⟩],m⟩,?_,by simp [Circuit.size],?_⟩
  · intro g hg; simp at hg; subst g
    obtain rfl|rfl := ho <;> simp
  · intro x
    simp [Circuit.eval,Circuit.wires,List.getD_eq_getElem]
theorem binary {m s t : ℕ} {f g : (Fin m → Bool) → Bool}
    (hf : HasCircuitSize m f s) (hg : HasCircuitSize m g t)
    (lf : ∃ x, f x = true) (lg : ∃ x, g x = true)
    (op : GateOp) (ho : op = .and ∨ op = .or) :
    HasCircuitSize m (fun x => op.eval [f x,g x]) (s+t+1) := by
  let G : (Fin (m+1) → Bool) → Bool := fun z => g (fun i => z i.castSucc)
  have hG : HasCircuitSize (m+1) G t := relabel_size Fin.castSucc g t hg
  have lG : ∃ x, G x = true := by
    obtain ⟨x,hx⟩ := lg
    exact ⟨Fin.snoc x false, by simpa [G] using hx⟩
  have h1 := addWire (Fin.last m).castSucc (Fin.last (m+1)) op ho
  have h2 := plug G _ hG h1 lG
  have h3 := plug f _ hf h2 lf
  simpa [G,Nat.add_assoc] using h3
end Gap548Circuit
namespace Gap548Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem orSize {m s t : ℕ} {f g : (Fin m → Bool) → Bool}
    (hf : HasCircuitSize m f s) (hg : HasCircuitSize m g t) :
    HasCircuitSize m (fun x => f x || g x) (s+t+1) := by
  by_cases lf : ∃ x, f x = true
  · by_cases lg : ∃ x, g x = true
    · simpa [GateOp.eval] using binary hf hg lf lg .or (Or.inr rfl)
    · have h x : g x = false := by cases he : g x <;> simp_all
      simpa [h] using weaken hf (show s ≤ s+t+1 by omega)
  · have h x : f x = false := by cases he : f x <;> simp_all
    simpa [h] using weaken hg (show t ≤ s+t+1 by omega)
theorem andLive {m s t : ℕ} {f g : (Fin m → Bool) → Bool}
    (hf : HasCircuitSize m f s) (hg : HasCircuitSize m g t)
    (lf : ∃ x, f x = true) (lg : ∃ x, g x = true) :
    HasCircuitSize m (fun x => f x && g x) (s+t+1) := by
  simpa [GateOp.eval] using binary hf hg lf lg .and (Or.inl rfl)
end Gap548Circuit

namespace Gap548
theorem orient {k : ℕ} (K : SimpleGraph (Fin (k+1))) [DecidableRel K.Adj]
    (S : Finset (Fin (k+1))) (cov : ∀ v w, K.Adj v w → v ∈ S ∨ w ∈ S) :
    ∃ owner leaf : (↥K.edgeFinset) → Fin (k+1),
      (∀ e, owner e ∈ S) ∧ ∀ e, s(owner e,leaf e) = e.val := by
  classical
  have h (e : ↥K.edgeFinset) : ∃ u w, u ∈ S ∧ s(u,w) = e.val := by
    obtain ⟨v,hv⟩ := (show ∃ p : Fin (k+1) × Fin (k+1), s(p.1,p.2) = e.val from
      ⟨e.val.out,Sym2.mk_fst_out_snd_out _⟩)
    have hadj : K.Adj v.1 v.2 := by
      apply (K.mem_edgeSet).mp
      rw [hv]; exact K.mem_edgeFinset.mp e.property
    rcases cov _ _ hadj with h|h
    · exact ⟨_,_,h,hv⟩
    · exact ⟨_,_,h,(Sym2.eq_swap ..).trans hv⟩
  choose u w hs he using h
  exact ⟨u,w,hs,he⟩
theorem oriented_edges {k : ℕ} (K : SimpleGraph (Fin (k+1))) [DecidableRel K.Adj]
    (S : Finset (Fin (k+1))) (u w : (↥K.edgeFinset) → Fin (k+1))
    (hs : ∀ e, u e ∈ S) (he : ∀ e, s(u e,w e) = e.val) (b : Fin (k+1) → Bool) :
    (∃ v z, K.Adj v z ∧ b v = true ∧ b z = true) ↔
      ∃ v ∈ S, b v = true ∧ ∃ e, u e = v ∧ b (w e) = true := by
  constructor
  · rintro ⟨v,z,h,hv,hz⟩
    let e : ↥K.edgeFinset := ⟨s(v,z),K.mem_edgeFinset.mpr (K.mem_edgeSet.mpr h)⟩
    have hh : s(u e,w e) = s(v,z) := he e
    obtain ⟨h1,h2⟩|⟨h1,h2⟩ := Sym2.eq_iff.mp hh
    · exact ⟨_,hs e,h1 ▸ hv,e,rfl,h2 ▸ hz⟩
    · exact ⟨_,hs e,h1 ▸ hz,e,rfl,h2 ▸ hv⟩
  · rintro ⟨v,_,hv,e,rfl,hw⟩
    refine ⟨u e,w e,?_,hv,hw⟩
    apply K.mem_edgeSet.mp
    rw [he]; exact K.mem_edgeFinset.mp e.property
end Gap548

namespace Gap548
open PEqualNP.MetaComplexity
def extG {n : ℕ} (g : (Fin n → Bool) → Bool → Bool) (z : Fin (n+1+1) → Bool) :=
  g (fun i => z i.castSucc.castSucc) (z (Fin.last n).castSucc) ||
    (z (Fin.last n).castSucc && z (Fin.last (n+1)))
def baseG {n : ℕ} (g : (Fin n → Bool) → Bool → Bool) (y : Fin (n+1) → Bool) :=
  g (fun i => y i.castSucc) (y (Fin.last n))
theorem specialize {n q : ℕ} {g : (Fin n → Bool) → Bool → Bool}
    (hn : ∃ y y' b b', g y b ≠ g y' b')
    (hz : ∃ y, g y true = false)
    (hc : HasCircuitSize (n+1+1) (extG g) (q+1)) :
    HasCircuitSize (n+1) (baseG g) q := by
  obtain ⟨y0,h0⟩ := hz
  obtain ⟨y1,y2,b1,b2,hn⟩ := hn
  have he (y : Fin (n+1) → Bool) : extG g (Fin.snoc y false) = baseG g y := by
    simp [extG,baseG]
  have H := Kernel.gate_elim (n+1) (extG g) false q
  have dep : ∃ x : Fin (n+1+1) → Bool,
      extG g (Function.update x (Fin.last (n+1)) (!x (Fin.last (n+1)))) ≠ extG g x := by
    refine ⟨Fin.snoc (Fin.snoc y0 true) false, ?_⟩
    simpa [extG, Function.update_of_ne, Fin.castSucc_ne_last, h0]
  have nonconst : ∃ y y' : Fin (n+1) → Bool,
      extG g (Fin.snoc y false) ≠ extG g (Fin.snoc y' false) := by
    refine ⟨Fin.snoc y1 b1,Fin.snoc y2 b2,?_⟩
    simpa [he, baseG] using hn
  simpa only [he] using H dep nonconst hc
end Gap548
namespace Gap548
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
theorem positive {n q : ℕ} {g : (Fin n → Bool) → Bool → Bool}
    (hn : ∃ y y' b b', g y b ≠ g y' b') (hz : ∃ y, g y true = false)
    (hc : HasCircuitSize (n+1+1) (extG g) q) : 0 < q := by
  by_contra! h
  obtain ⟨⟨gs,o⟩,_,hs,he⟩ := hc
  change gs.length ≤ q at hs
  have eg : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  have val (x : Fin (n+1+1) → Bool) :
      (List.ofFn x).getD o false = extG g x := he x
  obtain ⟨y,hy⟩ := hz
  by_cases ho : o = n+1
  · obtain ⟨a,b,i,j,hne⟩ := hn
    have H (z : Fin n → Bool) (v : Bool) := val (Fin.snoc (Fin.snoc z v) false)
    have H' (z : Fin n → Bool) (v : Bool) : false = g z v := by
      have hv := H z v
      rw [ho,List.getD_eq_getElem _ _ (by simp)] at hv
      simp only [List.getElem_ofFn] at hv
      let xx : Fin (n+1+1) → Bool := Fin.snoc (Fin.snoc z v) false
      change xx (Fin.last (n+1)) = _ at hv
      have hx : xx (Fin.last (n+1)) = false := by simp [xx]
      rw [hx] at hv
      simpa only [Fin.snoc_last,extG,Fin.snoc_castSucc,
        Bool.and_false,Bool.or_false] using hv
    exact hne ((H' a i).symm.trans (H' b j))
  · have h1 := val (Fin.snoc (Fin.snoc y true) false)
    have h2 := val (Fin.snoc (Fin.snoc y true) true)
    have ne : o ≠ (List.ofFn (Fin.snoc y true)).length := by simpa only [List.length_ofFn] using ho
    rw [Kernel.ofFn_snoc, Kernel.getD_snoc_ne _ _ _ _ ne] at h1 h2
    simp only [extG,Fin.snoc_last,Fin.snoc_castSucc,hy,Bool.false_or,Bool.true_and] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
end Gap548

namespace Gap548Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def row {A : Type} {m : ℕ} (T : Finset A) (l : A → Fin m) (x : Fin m → Bool) : Bool :=
  @decide (∃ i ∈ T, x (l i) = true) (Classical.propDecidable _)
theorem row_nonempty {A : Type} {m : ℕ} (T : Finset A) (l : A → Fin m) (hne : T.Nonempty) :
    HasCircuitSize m (row T l) (T.card-1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at hne
  | @insert i t hi ih =>
    by_cases ht : t.Nonempty
    · have h := orSize (input (l i)) (ih ht)
      have hc := Finset.card_pos.mpr ht
      have eq : row (insert i t) l = (fun x => x (l i) || row t l x) := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [row]
      rw [eq,Finset.card_insert_of_notMem hi]
      exact weaken h (by omega)
    · have et := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      have he : row {i} l = (fun x => x (l i)) := by funext x; apply Bool.eq_iff_iff.mpr; simp [row]
      simpa [he] using input (l i)
noncomputable def joined {A : Type} {m : ℕ} (base : (Fin m → Bool) → Bool)
    (I : Finset A) (term : A → (Fin m → Bool) → Bool) (x : Fin m → Bool) :=
  base x || @decide (∃ i ∈ I, term i x = true) (Classical.propDecidable _)
theorem accumulate {A : Type} {m c : ℕ} (I : Finset A) (cost : A → ℕ)
    (term : A → (Fin m → Bool) → Bool)
    (hterm : ∀ i ∈ I, (∀ x, term i x = false) ∨
      ∃ d, HasCircuitSize m (term i) d ∧ d+1 ≤ cost i)
    (base : (Fin m → Bool) → Bool) (hb : HasCircuitSize m base c) :
    HasCircuitSize m (joined base I term) (c+∑ i ∈ I, cost i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : joined base ∅ term = base := by funext x; simp [joined]
    simpa [he] using hb
  | @insert i t hi ih =>
    have h := ih (fun j hj => hterm j (Finset.mem_insert_of_mem hj))
    have eq : joined base (insert i t) term = (fun x => joined base t term x || term i x) := by
      funext x; apply Bool.eq_iff_iff.mpr; simp [joined, or_assoc, or_comm, or_left_comm]
    rw [eq, Finset.sum_insert hi]
    rcases hterm i (Finset.mem_insert_self ..) with he|⟨d,hd,hc⟩
    · simpa [he] using weaken h (show c+∑ j ∈ t, cost j ≤ c+(cost i+∑ j ∈ t,cost j) by omega)
    · exact weaken (orSize h hd) (by omega)
end Gap548Circuit

namespace Gap548Circuit
open PEqualNP.MetaComplexity
noncomputable def star {A V : Type} {m : ℕ} (T : V → Finset A) (vwire : V → Fin m)
    (l : A → Fin m) (v : V) (x : Fin m → Bool) := x (vwire v) && row (T v) l x
theorem attachStars {A V : Type} {m c : ℕ} (I : Finset V) (T : V → Finset A)
    (vwire : V → Fin m) (l : A → Fin m) {base : (Fin m → Bool) → Bool}
    (hb : HasCircuitSize m base c) :
    HasCircuitSize m (joined base I (star T vwire l))
      (c + (∑ i ∈ I, (T i).card) + I.card) := by
  classical
  have h := accumulate I (fun i => (T i).card+1) (star T vwire l) (base := base) (hb := hb)
  have hh : ∀ i ∈ I, (∀ x, star T vwire l i x = false) ∨
      ∃ d, HasCircuitSize m (star T vwire l i) d ∧ d+1 ≤ (T i).card+1 := by
    intro i _
    by_cases ht : (T i).Nonempty
    · right
      obtain ⟨a,ha⟩ := ht
      have hl : ∃ x, row (T i) l x = true := ⟨fun _ => true, by simp only [row,decide_eq_true_eq]; exact ⟨a,ha,by trivial⟩⟩
      have H := andLive (input (vwire i)) (row_nonempty _ l ⟨a,ha⟩) ⟨fun _ => true,rfl⟩ hl
      have pos := Finset.card_pos.mpr (show (T i).Nonempty from ⟨a,ha⟩)
      exact ⟨_, H, by omega⟩
    · left
      have h0 := Finset.not_nonempty_iff_eq_empty.mp ht
      intro x; simp [star,row,h0]
  simpa [Finset.sum_add_distrib,Nat.add_assoc] using h hh
theorem finish {a m c : ℕ} (l : Fin a → Fin m) {base : (Fin m → Bool) → Bool}
    (hb : HasCircuitSize m base c) :
    HasCircuitSize m (fun x => base x || decide (∃ i, x (l i) = true)) (c+a) := by
  classical
  have H := accumulate (Finset.univ : Finset (Fin a)) (fun _ => 1) (fun i x => x (l i))
    (fun i _ => Or.inr ⟨0,input (l i),by decide⟩) base hb
  have eq : joined base Finset.univ (fun i x => x (l i)) = (fun x => base x || decide (∃ i, x (l i) = true)) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp [joined]
  simpa [eq] using H
end Gap548Circuit

open Gap548Circuit Gap548 PEqualNP.MetaComplexity
theorem bound : ∀ (n k a : ℕ) (K : SimpleGraph (Fin (k + 1))) [DecidableRel K.Adj] (g : (Fin n → Bool) → Bool → Bool) (S : Finset (Fin (k + 1))) (c q : ℕ), (∃ (y y' : Fin n → Bool) (b b' : Bool), g y b ≠ g y' b') → (∃ y : Fin n → Bool, g y false = false) → (∃ y : Fin n → Bool, g y true = false) → (∀ u w : Fin (k + 1), K.Adj u w → u ∈ S ∨ w ∈ S) → (((0 : Fin (k + 1)) ∉ S → PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun z : Fin (n + 1) → Bool => g (fun i : Fin n => z i.castSucc) (z (Fin.last n))) c → PEqualNP.MetaComplexity.HasCircuitSize (n + ((k + 1) + a)) (fun x : Fin (n + ((k + 1) + a)) → Bool => g (fun i : Fin n => x (Fin.castAdd ((k + 1) + a) i)) (x (Fin.natAdd n (Fin.castAdd a (0 : Fin (k + 1))))) || decide (∃ u w : Fin (k + 1), K.Adj u w ∧ x (Fin.natAdd n (Fin.castAdd a u)) = true ∧ x (Fin.natAdd n (Fin.castAdd a w)) = true) || decide (∃ i : Fin a, x (Fin.natAdd n (Fin.natAdd (k + 1) i)) = true)) (a + K.edgeFinset.card + c + S.card)) ∧ ((0 : Fin (k + 1)) ∈ S → PEqualNP.MetaComplexity.HasCircuitSize (n + 1 + 1) (fun z : Fin (n + 1 + 1) → Bool => g (fun i : Fin n => z i.castSucc.castSucc) (z (Fin.last n).castSucc) || (z (Fin.last n).castSucc && z (Fin.last (n + 1)))) q → ∀ s : ℕ, s + 2 = a + K.edgeFinset.card + q + S.card → PEqualNP.MetaComplexity.HasCircuitSize (n + ((k + 1) + a)) (fun x : Fin (n + ((k + 1) + a)) → Bool => g (fun i : Fin n => x (Fin.castAdd ((k + 1) + a) i)) (x (Fin.natAdd n (Fin.castAdd a (0 : Fin (k + 1))))) || decide (∃ u w : Fin (k + 1), K.Adj u w ∧ x (Fin.natAdd n (Fin.castAdd a u)) = true ∧ x (Fin.natAdd n (Fin.castAdd a w)) = true) || decide (∃ i : Fin a, x (Fin.natAdd n (Fin.natAdd (k + 1) i)) = true)) s)) := by
  classical
  intro n k a K _ g S c q hn _hz0 hz1 cov
  obtain ⟨u,w,hs,he⟩ := orient K S cov
  let m := n+((k+1)+a)
  let Y (i : Fin n) : Fin m := Fin.castAdd _ i
  let V (i : Fin (k+1)) : Fin m := Fin.natAdd n (Fin.castAdd a i)
  let X (i : Fin a) : Fin m := Fin.natAdd n (Fin.natAdd (k+1) i)
  let B (x : Fin m → Bool) := g (fun i => x (Y i)) (x (V 0))
  let T (v : Fin (k+1)) : Finset (↥K.edgeFinset) := Finset.univ.filter (fun e => u e = v)
  let l (e : ↥K.edgeFinset) := V (w e)
  let t := Gap548Circuit.star T V l
  have hsum : K.edgeFinset.card = ∑ v ∈ S, (T v).card := by
    have h : (↑(Finset.univ : Finset (↥K.edgeFinset)) : Set _).MapsTo u S := fun e _ => hs e
    simpa [T] using Finset.card_eq_sum_card_fiberwise h
  have eq (x : Fin m → Bool) : (∃ i j, K.Adj i j ∧ x (V i) = true ∧ x (V j) = true) ↔ ∃ v ∈ S, t v x = true := by
    simpa [t,Gap548Circuit.star,row,T,l] using oriented_edges K S u w hs he (fun i => x (V i))
  let Z := fun x : Fin m → Bool => B x || decide (∃ i j, K.Adj i j ∧ x (V i) = true ∧ x (V j) = true) || decide (∃ i, x (X i) = true)
  have finalEq : Z = (fun x => joined B S t x || decide (∃ i, x (X i) = true)) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp [Z,joined,eq]
  change (_ → _ → HasCircuitSize m Z _) ∧ (_ → _ → ∀ s, _ → HasCircuitSize m Z s)
  constructor
  · intro _ hc
    let π : Fin (n+1) → Fin m := Fin.snoc Y (V 0)
    have hb : HasCircuitSize m B c := by
      have h := relabel_size π (baseG g) c hc
      have e : (fun x => baseG g (x ∘ π)) = B := by funext x; simp [baseG,B,π]
      rwa [e] at h
    have h := finish X (attachStars S T V l hb)
    rw [finalEq]
    exact weaken h (by omega)
  · intro hS hq s hbound
    let I := S.erase 0
    have hi : I.card + 1 = S.card := Finset.card_erase_add_one hS
    have hed : (∑ v ∈ I, (T v).card) + (T 0).card = K.edgeFinset.card :=
      (Finset.sum_erase_add _ _ hS).trans hsum.symm
    let f (x : Fin m → Bool) := B x || t 0 x
    have joinEq : joined f I t = joined B S t := by
      funext x; apply Bool.eq_iff_iff.mpr
      have es : S = insert 0 I := (Finset.insert_erase hS).symm
      simp [joined,f,es,or_assoc]
    suffices H : ∃ d, HasCircuitSize m f d ∧ d+2 ≤ q+(T 0).card+1 by
      obtain ⟨d,hd,hcost⟩ := H
      have h := finish X (attachStars I T V l hd)
      change HasCircuitSize m (fun x => joined f I t x || decide (∃ i, x (X i) = true)) _ at h
      rw [joinEq,← finalEq] at h
      exact weaken h (by omega)
    by_cases h0 : (T 0).Nonempty
    · let π : Fin (n+1+1) → Fin (m+1) := Fin.snoc
          (Fin.snoc (fun i : Fin n => (Y i).castSucc) (V 0).castSucc) (Fin.last m)
      let A (z : Fin (m+1) → Bool) := extG g (z ∘ π)
      have ha : HasCircuitSize (m+1) A q := relabel_size π (extG g) q hq
      have hl : ∃ x, row (T 0) l x = true := ⟨fun _ => true,by simp only [row,decide_eq_true_eq]; obtain ⟨e,he⟩ := h0; exact ⟨e,he,by trivial⟩⟩
      have h := plug (row (T 0) l) A (row_nonempty (T 0) l h0) ha hl
      have e : (fun x => A (Fin.snoc x (row (T 0) l x))) = f := by
        funext x; simp [A,extG,π,f,B,t,Gap548Circuit.star]
      rw [e] at h
      have pos := Finset.card_pos.mpr h0
      exact ⟨_,h,by omega⟩
    · have pos := positive hn hz1 hq
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      subst q
      have hh := specialize hn hz1 hq
      let π : Fin (n+1) → Fin m := Fin.snoc Y (V 0)
      have h := relabel_size π (baseG g) r hh
      have em : T 0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      have e : (fun x => baseG g (x ∘ π)) = f := by
        funext x; simp [f,B,t,Gap548Circuit.star,row,em,π,baseG]
      rw [e] at h
      exact ⟨_,h,by omega⟩

end ForestUpper

namespace ForestLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  induction gs₁ generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, wiresFrom_cons, ih]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

private lemma getD_snoc_lt {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_snoc_eq {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i = l.length) :
    (l ++ [x]).getD i d = x := by
  subst hi
  simp [List.getD]

private lemma getD_snoc_ne {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i ≠ l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  by_cases hlt : i < l.length
  · exact getD_snoc_lt l x d i hlt
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by simp; omega)]
    exact getD_snoc_lt _ _ _ _ hi

private def OkGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def NOkGate (g : Gate) : Prop :=
  OkGate g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

private lemma normGate_nok (g : Gate) (h : OkGate g) : NOkGate (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this
    exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this
    exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩
    · simp [normGate]
    · simp [normGate]

private lemma wiresFrom_norm (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, wiresFrom_cons, wiresFrom_cons, normGate_eval, ih]

private def statVal (w : List Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

private def statValid (m : ℕ) : Bool ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

private def simpNot (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

private def simpAnd (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simpOr (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simplifyGate (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    Option Gate × (Bool ⊕ ℕ) :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

private lemma simplifyGate_ok (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    ∀ g ∈ (simplifyGate op m ins).1, OkGate g := by
  intro g hg
  cases op <;> simp only [simplifyGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg
    subst hg; simp [OkGate]
  · simp at hg
  · simp at hg

private lemma simplifyGate_none_of_const (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplifyGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplifyGate, simpNot]

private lemma simplifyGate_and_false (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hlen : ins.length ≤ 2) (hf : Sum.inl false ∈ ins) :
    simplifyGate GateOp.and m ins = (none, Sum.inl false) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at hf
  · cases a <;> simp_all [simplifyGate, simpAnd]
  · cases a with
    | inl c =>
      cases b with
      | inl d => cases c <;> cases d <;> simp_all [simplifyGate, simpAnd]
      | inr j => cases c <;> simp_all [simplifyGate, simpAnd]
    | inr i =>
      cases b with
      | inl d => cases d <;> simp_all [simplifyGate, simpAnd]
      | inr j => simp at hf
  · simp at hlen

private lemma simplifyGate_or_true (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hlen : ins.length ≤ 2) (ht : Sum.inl true ∈ ins) :
    simplifyGate GateOp.or m ins = (none, Sum.inl true) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at ht
  · cases a <;> simp_all [simplifyGate, simpOr]
  · cases a with
    | inl c =>
      cases b with
      | inl d => cases c <;> cases d <;> simp_all [simplifyGate, simpOr]
      | inr j => cases c <;> simp_all [simplifyGate, simpOr]
    | inr i =>
      cases b with
      | inl d => cases d <;> simp_all [simplifyGate, simpOr]
      | inr j => simp at ht
  · simp at hlen

private lemma simplifyGate_not_const (m : ℕ) (c : Bool) :
    simplifyGate GateOp.not m [Sum.inl c] = (none, Sum.inl (!c)) := rfl

private lemma simplifyGate_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Bool ⊕ ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplifyGate op w.length ins).1.toList.length)
      (simplifyGate op w.length ins).2 ∧
    statVal (wiresFrom (simplifyGate op w.length ins).1.toList w)
      (simplifyGate op w.length ins).2 = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplifyGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

private def elimStep (m : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  let r := simplifyGate g.op (m + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

private def elimPass (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  gs.foldl (elimStep m) acc

private lemma elimPass_nil (m : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m [] acc = acc := rfl

private lemma elimPass_cons (m : ℕ) (g : Gate) (gs : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m (g :: gs) acc = elimPass m gs (elimStep m acc g) := rfl

private lemma elimPass_append (m : ℕ) (gs₁ gs₂ : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m (gs₁ ++ gs₂) acc = elimPass m gs₂ (elimPass m gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, elimPass_cons, ih]

private lemma elimPass_fst_len (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (elimPass m gs acc).1.length = acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elimPass]
  | cons g gs ih =>
    rw [elimPass_cons, ih]
    simp [elimStep]
    omega

private lemma elimPass_getD_lt (m k : ℕ) (d : Bool ⊕ ℕ) (gs : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) (hk : k < acc.1.length) :
    (elimPass m gs acc).1.getD k d = acc.1.getD k d := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    rw [elimPass_cons, ih _ (by simp [elimStep]; omega)]
    exact getD_snoc_lt _ _ _ _ hk

private lemma toList_opt_len_le {α : Type*} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

private lemma elimPass_ok (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (h : ∀ g ∈ acc.2, OkGate g) : ∀ g ∈ (elimPass m gs acc).2, OkGate g := by
  induction gs generalizing acc with
  | nil => exact h
  | cons g gs ih =>
    rw [elimPass_cons]
    apply ih
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplifyGate_ok _ _ _ g' (by simpa using h1)

private lemma elimPass_len (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (elimPass m gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elimPass]
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    have h1 := ih (elimStep m acc g)
    have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    omega

private lemma elimPass_len_lt (m k : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, NOkGate g) (hk : k < acc.1.length)
    (hc : ∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c)
    (hex : ∃ g ∈ gs, k ∈ g.inputs) :
    (elimPass m gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => obtain ⟨g, hg, _⟩ := hex; simp at hg
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplifyGate_none_of_const
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep m acc g).2.length = acc.2.length := by
        simp only [elimStep, hnone, Option.toList_none, List.append_nil]
      have := elimPass_len m gs (elimStep m acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          exact ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩)
        hex'
      have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private lemma elimPass_len_two (m k : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, NOkGate g) (hk : k < acc.1.length)
    (hc : ∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c)
    (htwo : 2 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length) :
    (elimPass m gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp at htwo
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplifyGate_none_of_const
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep m acc g).2.length = acc.2.length := by
        simp only [elimStep, hnone, Option.toList_none, List.append_nil]
      have hfilt : 1 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length := by
        simp [hkg] at htwo
        omega
      have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        have hne : gs.filter (fun g => decide (k ∈ g.inputs)) ≠ [] := by
          intro hnil; rw [hnil] at hfilt; simp at hfilt
        obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter] at hg'
        exact ⟨g', hg'.1, of_decide_eq_true hg'.2⟩
      have h1 := elimPass_len_lt m k gs (elimStep m acc g)
        (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩
        hex'
      omega
    · have htwo' : 2 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length := by
        simpa [hkg] using htwo
      have h1 := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          exact ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩)
        htwo'
      have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private def ElimInv (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) : Prop :=
  w_in.length = m ∧
  acc.1.length = w_old.length ∧
  ∀ i : ℕ,
    statValid (m + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 w_in) (acc.1.getD i (Sum.inl false)) = w_old.getD i false

private lemma elimInv_step (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) (hok : OkGate g)
    (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (w_old ++ [g.op.eval (g.inputs.map fun i => w_old.getD i false)])
      (elimStep m acc g) := by
  obtain ⟨hwin, hlen, hi⟩ := hinv
  set w_new := wiresFrom acc.2 w_in with hw_new
  have hw_len : w_new.length = m + acc.2.length := by
    rw [hw_new, wiresFrom_length, hwin]
  set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
  have hins_len : ins.length ≤ 2 := by simp [hins]; exact hok.2
  have hins_val : ∀ s ∈ ins, statValid w_new.length s := by
    intro s hs
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hs
    rw [hw_len]
    exact (hi idx).1
  have hsound := simplifyGate_sound g.op hok.1 w_new ins hins_len hins_val
  rw [hw_len] at hsound
  refine ⟨hwin, by simp [elimStep, hlen], ?_⟩
  intro i
  simp only [elimStep]
  by_cases hieq : i = acc.1.length
  · rw [getD_snoc_eq _ _ _ _ hieq, getD_snoc_eq _ _ _ _ (by omega)]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      exact hsound.1
    · rw [wiresFrom_append, ← hw_new, hsound.2]
      congr 1
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro idx _
      exact (hi idx).2
  · rw [getD_snoc_ne _ _ _ _ hieq, getD_snoc_ne _ _ _ _ (by omega)]
    have ⟨hv, hval⟩ := hi i
    refine ⟨?_, ?_⟩
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c => trivial
      | inr j =>
        rw [hst] at hv
        simp only [statValid, List.length_append] at hv ⊢
        omega
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c =>
        rw [hst] at hval
        exact hval
      | inr j =>
        rw [hst] at hv hval
        simp only [statValid] at hv
        simp only [statVal] at hval ⊢
        rw [wiresFrom_append, ← hw_new, wiresFrom_getD_lt _ _ _ (by omega)]
        exact hval

private lemma elimInv_pass (m : ℕ) (w_in : List Bool) (gs : List Gate)
    (w_old : List Bool) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, OkGate g) (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (wiresFrom gs w_old) (elimPass m gs acc) := by
  induction gs generalizing w_old acc with
  | nil => exact hinv
  | cons g gs ih =>
    rw [wiresFrom_cons, elimPass_cons]
    exact ih _ _ (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (elimInv_step m w_in w_old acc g (hok g List.mem_cons_self) hinv)

private lemma wiresFrom_agree (gs : List Gate) (B : Set ℕ) (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length) (hB : ∀ b ∈ B, b < w₁.length)
    (hagree : ∀ i ∉ B, w₁.getD i false = w₂.getD i false)
    (hread : ∀ g ∈ gs, ∀ i ∈ g.inputs, i ∉ B) :
    (wiresFrom gs w₁).length = (wiresFrom gs w₂).length ∧
    ∀ i ∉ B, (wiresFrom gs w₁).getD i false = (wiresFrom gs w₂).getD i false := by
  induction gs generalizing w₁ w₂ with
  | nil => exact ⟨hlen, hagree⟩
  | cons g gs ih =>
    rw [wiresFrom_cons, wiresFrom_cons]
    have hmap : (g.inputs.map fun i => w₁.getD i false) =
        (g.inputs.map fun i => w₂.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact hagree i (hread g List.mem_cons_self i hi)
    rw [hmap]
    apply ih
    · simp [hlen]
    · intro b hb; simp; have := hB b hb; omega
    · intro i hi
      by_cases hlt : i < w₁.length
      · rw [getD_snoc_lt _ _ _ _ hlt, getD_snoc_lt _ _ _ _ (by omega)]
        exact hagree i hi
      · by_cases heq : i = w₁.length
        · rw [getD_snoc_eq _ _ _ _ heq, getD_snoc_eq _ _ _ _ (by omega)]
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)]
    · intro g' hg'
      exact hread g' (List.mem_cons_of_mem _ hg')

private lemma ofFn_getD_lt {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_ofFn]

private def initVar (m : ℕ) (v : Fin m) (b : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn fun i : Fin m => if i = v then Sum.inl b else Sum.inr (i : ℕ)

private lemma elimInv_initVar (m : ℕ) (v : Fin m) (b : Bool) (x : Fin m → Bool) :
    ElimInv m (List.ofFn x) (List.ofFn (Function.update x v b)) (initVar m v b, []) := by
  refine ⟨by simp, by simp [initVar], ?_⟩
  intro i
  by_cases hi : i < m
  · have hget : (initVar m v b).getD i (Sum.inl false) =
        if (⟨i, hi⟩ : Fin m) = v then Sum.inl b else Sum.inr i := by
      rw [initVar, ofFn_getD_lt _ _ _ hi]
    rw [hget]
    by_cases heq : (⟨i, hi⟩ : Fin m) = v
    · simp only [heq, ↓reduceIte, statValid, statVal]
      rw [ofFn_getD_lt _ _ _ hi, heq, Function.update_self]
      exact ⟨trivial, rfl⟩
    · simp only [heq, ↓reduceIte, statValid, statVal, wiresFrom_nil]
      refine ⟨by omega, ?_⟩
      rw [ofFn_getD_lt _ _ _ hi, ofFn_getD_lt _ _ _ hi, Function.update_of_ne heq]
  · rw [List.getD_eq_default _ _ (by simp [initVar]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

private lemma elim_one_var {m s : ℕ} {F : (Fin m → Bool) → Bool} (v : Fin m) (b : Bool)
    (hC : HasCircuitSize m F s)
    (hdep : ∃ x : Fin m → Bool, F (Function.update x v false) ≠ F (Function.update x v true))
    (hnc : ∃ x x' : Fin m → Bool, F (Function.update x v b) ≠ F (Function.update x' v b)) :
    1 ≤ s ∧ HasCircuitSize m (fun x => F (Function.update x v b)) (s - 1) := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  have hout_ne : C.output ≠ (v : ℕ) := by
    intro heq
    obtain ⟨x, x', hne⟩ := hnc
    have h1 := hev (Function.update x v b)
    have h2 := hev (Function.update x' v b)
    have hw1 : (C.wires (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have hw2 : (C.wires (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have e1 : F (Function.update x v b) = b := by
      rw [← h1]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw1
    have e2 : F (Function.update x' v b) = b := by
      rw [← h2]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw2
    exact hne (e1.trans e2.symm)
  have hex : ∃ g ∈ gs, (v : ℕ) ∈ g.inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, (v : ℕ) ∉ g.inputs := fun g hg hv => hno ⟨g, hg, hv⟩
    obtain ⟨x, hne⟩ := hdep
    have hag := wiresFrom_agree gs {(v : ℕ)}
      (List.ofFn (Function.update x v false))
      (List.ofFn (Function.update x v true))
      (by simp)
      (by intro u hu; simp at hu; subst hu; simp)
      (by
        intro i hi
        simp at hi
        by_cases hlt : i < m
        · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
            intro h; apply hi; exact congrArg Fin.val h
          rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
              Function.update_of_ne hne', Function.update_of_ne hne']
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)])
      (by
        intro g hg i hi hmem
        simp at hmem
        subst hmem
        exact hno' g hg hi)
    have hco : C.output ∉ ({(v : ℕ)} : Set ℕ) := by simpa using hout_ne
    have hEq := hag.2 C.output hco
    rw [hgs, wiresFrom_norm, wiresFrom_norm] at hEq
    exact hne ((hev _).symm.trans (hEq.trans (hev _)))
  set acc := elimPass m gs (initVar m v b, []) with hacc
  have hlen : acc.2.length + 1 ≤ gs.length := by
    have := elimPass_len_lt m (v : ℕ) gs (initVar m v b, []) hnok
      (by simp [initVar])
      ⟨b, by rw [initVar, ofFn_getD_lt _ _ _ v.isLt]; simp⟩
      hex
    rw [← hacc] at this
    simpa using this
  have hgs_len : gs.length = C.gates.length := by simp [hgs]
  have hsz' : C.gates.length ≤ s := hsz
  have hval : ∀ x : Fin m → Bool,
      statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
        F (Function.update x v b) := by
    intro x
    have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v b, [])
      (fun g hg => (hnok g hg).1) (elimInv_initVar m v b x)
    rw [← hacc] at hinv
    rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
    exact hev (Function.update x v b)
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    obtain ⟨x, x', hne⟩ := hnc
    have hx := hval x; have hx' := hval x'
    rw [hst] at hx hx'
    exact absurd (hx.symm.trans hx') hne
  | inr j =>
    refine ⟨by omega, ⟨acc.2, j⟩, elimPass_ok m gs _ (by simp), ?_, ?_⟩
    · show acc.2.length ≤ s - 1
      omega
    · intro x
      have := hval x
      rw [hst] at this
      exact this

private lemma list_split_unique_filter {α : Type*} (p : α → Bool) (l : List α)
    (h : (l.filter p).length = 1) :
    ∃ l₁ a l₂, l = l₁ ++ [a] ++ l₂ ∧ p a = true ∧
      (∀ x ∈ l₁, p x = false) ∧ (∀ x ∈ l₂, p x = false) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      have h0 : (xs.filter p).length = 0 := by
        simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons] at h
        omega
      have hnil : xs.filter p = [] := List.eq_nil_of_length_eq_zero h0
      refine ⟨[], x, xs, rfl, hpx, by simp, ?_⟩
      intro y hy
      by_contra hpy
      have hpyt : p y = true := by cases hp : p y <;> simp_all
      have : y ∈ xs.filter p := List.mem_filter.2 ⟨hy, hpyt⟩
      rw [hnil] at this
      simp at this
    | false =>
      have h1 : (xs.filter p).length = 1 := by
        simpa [hpx] using h
      obtain ⟨l₁, a, l₂, rfl, hpa, hl₁, hl₂⟩ := ih h1
      refine ⟨x :: l₁, a, l₂, by simp, hpa, ?_, hl₂⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hpx
      · exact hl₁ y hy'

private lemma elim_two_var {m s : ℕ} {F : (Fin m → Bool) → Bool} (v : Fin m)
    (hC : HasCircuitSize m F s)
    (hdep : ∃ x : Fin m → Bool, F (Function.update x v false) ≠ F (Function.update x v true))
    (hnc0 : ∃ x x' : Fin m → Bool,
      F (Function.update x v false) ≠ F (Function.update x' v false))
    (hnc1 : ∃ x x' : Fin m → Bool,
      F (Function.update x v true) ≠ F (Function.update x' v true)) :
    2 ≤ s ∧ (HasCircuitSize m (fun x => F (Function.update x v false)) (s - 2) ∨
      HasCircuitSize m (fun x => F (Function.update x v true)) (s - 2)) := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  have hgs_len : gs.length = C.gates.length := by simp [hgs]
  have hsz' : C.gates.length ≤ s := hsz
  have hout_ne : C.output ≠ (v : ℕ) := by
    intro heq
    obtain ⟨x, x', hne⟩ := hnc0
    have h1 := hev (Function.update x v false)
    have h2 := hev (Function.update x' v false)
    have hw1 : (C.wires (List.ofFn (Function.update x v false))).getD (v : ℕ) false = false := by
      show (wiresFrom C.gates (List.ofFn (Function.update x v false))).getD (v : ℕ) false = false
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have hw2 : (C.wires (List.ofFn (Function.update x' v false))).getD (v : ℕ) false = false := by
      show (wiresFrom C.gates (List.ofFn (Function.update x' v false))).getD (v : ℕ) false = false
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have e1 : F (Function.update x v false) = false := by
      rw [← h1]; show (C.wires _).getD C.output false = false; rw [heq]; exact hw1
    have e2 : F (Function.update x' v false) = false := by
      rw [← h2]; show (C.wires _).getD C.output false = false; rw [heq]; exact hw2
    exact hne (e1.trans e2.symm)
  set cnt := (gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs))).length with hcnt
  by_cases hge2 : 2 ≤ cnt
  · set acc := elimPass m gs (initVar m v false, []) with hacc
    have hlen : acc.2.length + 2 ≤ gs.length := by
      have := elimPass_len_two m (v : ℕ) gs (initVar m v false, []) hnok
        (by simp [initVar])
        ⟨false, by rw [initVar, ofFn_getD_lt _ _ _ v.isLt]; simp⟩
        (by rw [← hcnt]; exact hge2)
      rw [← hacc] at this
      simpa using this
    have hval : ∀ x : Fin m → Bool,
        statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
          F (Function.update x v false) := by
      intro x
      have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v false, [])
        (fun g hg => (hnok g hg).1) (elimInv_initVar m v false x)
      rw [← hacc] at hinv
      rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
      exact hev (Function.update x v false)
    cases hst : acc.1.getD C.output (Sum.inl false) with
    | inl c =>
      obtain ⟨x, x', hne⟩ := hnc0
      have hx := hval x; have hx' := hval x'
      rw [hst] at hx hx'
      exact absurd (hx.symm.trans hx') hne
    | inr j =>
      refine ⟨by omega, Or.inl ⟨⟨acc.2, j⟩, elimPass_ok m gs _ (by simp), ?_, ?_⟩⟩
      · show acc.2.length ≤ s - 2; omega
      · intro x; have := hval x; rw [hst] at this; exact this
  · by_cases hzero : cnt = 0
    · exfalso
      have hnil : gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hcnt]; exact hzero)
      obtain ⟨x, hne⟩ := hdep
      have hag := wiresFrom_agree gs {(v : ℕ)}
        (List.ofFn (Function.update x v false))
        (List.ofFn (Function.update x v true))
        (by simp)
        (by intro u hu; simp at hu; subst hu; simp)
        (by
          intro i hi; simp at hi
          by_cases hlt : i < m
          · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
              intro h; apply hi; exact congrArg Fin.val h
            rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
                Function.update_of_ne hne', Function.update_of_ne hne']
          · rw [List.getD_eq_default _ _ (by simp; omega),
                List.getD_eq_default _ _ (by simp; omega)])
        (by
          intro g hg i hi hmem
          simp at hmem; subst hmem
          have : g ∈ gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs)) :=
            List.mem_filter.2 ⟨hg, decide_eq_true hi⟩
          rw [hnil] at this; simp at this)
      have hEq := hag.2 C.output (by simpa using hout_ne)
      rw [hgs, wiresFrom_norm, wiresFrom_norm] at hEq
      exact hne ((hev _).symm.trans (hEq.trans (hev _)))
    · have hone : (gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs))).length = 1 := by
        rw [← hcnt]; omega
      have hsp := list_split_unique_filter (fun g => decide ((v : ℕ) ∈ g.inputs)) gs hone
      rcases hsp with ⟨gs₁, g₁, gs₂, hsplit, hg₁in, hgs₁no, hgs₂no⟩
      have hv_in : (v : ℕ) ∈ g₁.inputs := of_decide_eq_true hg₁in
      have hnok₁ : NOkGate g₁ := hnok g₁ (by rw [hsplit]; simp)
      set b : Bool := match g₁.op with | GateOp.or => true | _ => false with hb
      have hncb : ∃ x x' : Fin m → Bool,
          F (Function.update x v b) ≠ F (Function.update x' v b) := by
        cases hbc : b with
        | false => exact hnc0
        | true => exact hnc1
      set acc₁ := elimPass m gs₁ (initVar m v b, []) with hacc₁
      set accM := elimStep m acc₁ g₁ with haccM
      set acc := elimPass m gs₂ accM with hacc
      have hacc_eq : acc = elimPass m gs (initVar m v b, []) := by
        rw [hsplit, elimPass_append, elimPass_append, ← hacc₁, elimPass_cons, elimPass_nil, ← haccM]
      have hacc₁_len : acc₁.1.length = m + gs₁.length := by
        rw [hacc₁, elimPass_fst_len]; simp [initVar]
      have hacc₁_v : acc₁.1.getD (v : ℕ) (Sum.inl false) = Sum.inl b := by
        rw [hacc₁, elimPass_getD_lt _ _ _ _ _ (by simp [initVar])]
        rw [initVar, ofFn_getD_lt _ _ _ v.isLt]
        simp
      have hmid_props : accM.2.length = acc₁.2.length ∧
          ∃ c : Bool, accM.1.getD (m + gs₁.length) (Sum.inl false) = Sum.inl c := by
        have hmem : Sum.inl b ∈ (g₁.inputs.map fun i => acc₁.1.getD i (Sum.inl false)) :=
          List.mem_map.2 ⟨(v : ℕ), hv_in, hacc₁_v⟩
        have hres : ∃ c : Bool,
            simplifyGate g₁.op (m + acc₁.2.length)
              (g₁.inputs.map fun i => acc₁.1.getD i (Sum.inl false)) = (none, Sum.inl c) := by
          rcases hnok₁.1.1 with hop | hop | hop
          · have : g₁.op = GateOp.and := hop
            have hbf : b = false := by simp [hb, this]
            rw [this]
            rw [hbf] at hmem
            exact ⟨false, simplifyGate_and_false _ _ (by simp; exact hnok₁.1.2) hmem⟩
          · have : g₁.op = GateOp.or := hop
            have hbt : b = true := by simp [hb, this]
            rw [this]
            rw [hbt] at hmem
            exact ⟨true, simplifyGate_or_true _ _ (by simp; exact hnok₁.1.2) hmem⟩
          · have : g₁.op = GateOp.not := hop
            have hbf : b = false := by simp [hb, this]
            have hlen1 : g₁.inputs.length ≤ 1 := hnok₁.2 this
            have hsing : g₁.inputs = [(v : ℕ)] := by
              rcases hgi : g₁.inputs with _ | ⟨a, _ | ⟨d, l⟩⟩
              · rw [hgi] at hv_in; simp at hv_in
              · rw [hgi] at hv_in; simp at hv_in; subst hv_in; rfl
              · rw [hgi] at hlen1; simp at hlen1
            rw [this, hsing, List.map_singleton, hacc₁_v, hbf]
            exact ⟨true, simplifyGate_not_const _ false⟩
        obtain ⟨c, hc⟩ := hres
        refine ⟨by simp only [haccM, elimStep, hc, Option.toList_none, List.append_nil], c, ?_⟩
        simp only [haccM, elimStep, hc]
        exact getD_snoc_eq _ _ _ _ hacc₁_len.symm
      have hval : ∀ x : Fin m → Bool,
          statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
            F (Function.update x v b) := by
        intro x
        have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v b, [])
          (fun g hg => (hnok g hg).1) (elimInv_initVar m v b x)
        rw [← hacc_eq] at hinv
        rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
        exact hev (Function.update x v b)
      have hout_ne_w1 : C.output ≠ m + gs₁.length := by
        intro heq
        obtain ⟨c, hc⟩ := hmid_props.2
        have hacc_w1 : acc.1.getD C.output (Sum.inl false) = Sum.inl c := by
          rw [heq, hacc, elimPass_getD_lt _ _ _ _ _ (by simp [haccM, elimStep, hacc₁_len])]
          exact hc
        obtain ⟨x, x', hne⟩ := hncb
        have hx := hval x; have hx' := hval x'
        rw [hacc_w1] at hx hx'
        exact hne (hx.symm.trans hx')
      have hex₂ : ∃ g ∈ gs₂, m + gs₁.length ∈ g.inputs := by
        by_contra hno
        have hno' : ∀ g ∈ gs₂, m + gs₁.length ∉ g.inputs := fun g hg hw => hno ⟨g, hg, hw⟩
        obtain ⟨x, hne⟩ := hdep
        have hag₁ := wiresFrom_agree gs₁ {(v : ℕ)}
          (List.ofFn (Function.update x v false))
          (List.ofFn (Function.update x v true))
          (by simp)
          (by intro u hu; simp at hu; subst hu; simp)
          (by
            intro i hi; simp at hi
            by_cases hlt : i < m
            · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
                intro h; apply hi; exact congrArg Fin.val h
              rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
                  Function.update_of_ne hne', Function.update_of_ne hne']
            · rw [List.getD_eq_default _ _ (by simp; omega),
                  List.getD_eq_default _ _ (by simp; omega)])
          (by
            intro g hg i hi hmem
            simp at hmem; subst hmem
            have := hgs₁no g hg
            simp [hi] at this)
        set w0 := wiresFrom gs₁ (List.ofFn (Function.update x v false))
        set w1 := wiresFrom gs₁ (List.ofFn (Function.update x v true))
        have hw0_len : w0.length = m + gs₁.length := by simp [w0, wiresFrom_length]
        have hw1_len : w1.length = m + gs₁.length := by simp [w1, wiresFrom_length]
        have hag₂ := wiresFrom_agree gs₂ {(v : ℕ), m + gs₁.length}
          (wiresFrom [g₁] w0) (wiresFrom [g₁] w1)
          (by simp [wiresFrom_length, hw0_len, hw1_len])
          (by
            intro u hu
            rcases hu with rfl | rfl
            · simp [wiresFrom_length, hw0_len]; omega
            · simp [wiresFrom_length, hw0_len])
          (by
            intro i hi
            have hiv : i ≠ (v : ℕ) := fun h => hi (Or.inl h)
            have hiw : i ≠ m + gs₁.length := fun h => hi (Or.inr h)
            simp only [wiresFrom_cons, wiresFrom_nil]
            rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
            exact hag₁.2 i (by simpa using hiv))
          (by
            intro g hg i hi hmem
            rcases hmem with rfl | rfl
            · have := hgs₂no g hg; simp [hi] at this
            · exact hno' g hg hi)
        have hco : C.output ∉ ({(v : ℕ), m + gs₁.length} : Set ℕ) := by
          intro h; rcases h with h | h
          · exact hout_ne h
          · exact hout_ne_w1 h
        have hEq := hag₂.2 C.output hco
        have hrew0 : wiresFrom gs₂ (wiresFrom [g₁] w0) =
            wiresFrom gs (List.ofFn (Function.update x v false)) := by
          rw [hsplit, wiresFrom_append, wiresFrom_append]
        have hrew1 : wiresFrom gs₂ (wiresFrom [g₁] w1) =
            wiresFrom gs (List.ofFn (Function.update x v true)) := by
          rw [hsplit, wiresFrom_append, wiresFrom_append]
        rw [hrew0, hrew1, hgs, wiresFrom_norm, wiresFrom_norm] at hEq
        exact hne ((hev _).symm.trans (hEq.trans (hev _)))
      have hlen₂ := elimPass_len_lt m (m + gs₁.length) gs₂ accM
        (fun g hg => hnok g (by rw [hsplit]; simp [hg]))
        (by simp [haccM, elimStep, hacc₁_len])
        hmid_props.2
        hex₂
      rw [← hacc] at hlen₂
      have hlen₁ : acc₁.2.length ≤ gs₁.length := by
        have := elimPass_len m gs₁ (initVar m v b, [])
        rw [← hacc₁] at this; simpa using this
      have hsplit_len : gs.length = gs₁.length + 1 + gs₂.length := by
        rw [hsplit]; simp; omega
      have htot : acc.2.length + 2 ≤ gs.length := by omega
      cases hst : acc.1.getD C.output (Sum.inl false) with
      | inl c =>
        obtain ⟨x, x', hne⟩ := hncb
        have hx := hval x; have hx' := hval x'
        rw [hst] at hx hx'
        exact absurd (hx.symm.trans hx') hne
      | inr j =>
        have hres : HasCircuitSize m (fun x => F (Function.update x v b)) (s - 2) := by
          refine ⟨⟨acc.2, j⟩, ?_, ?_, ?_⟩
          · rw [hacc_eq]; exact elimPass_ok m gs _ (by simp)
          · show acc.2.length ≤ s - 2; omega
          · intro x; have := hval x; rw [hst] at this; exact this
        refine ⟨by omega, ?_⟩
        cases hbc : b with
        | false => rw [hbc] at hres; exact Or.inl hres
        | true => rw [hbc] at hres; exact Or.inr hres

private def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

private def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

private def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def WireRel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : WireRel n m π W W') : WireRel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq] <;> rfl
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, WireRel n m π W W' →
      WireRel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

private theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    WireRel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

private theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

private lemma rooted_leaf_cases {n : ℕ} (G : SimpleGraph (Fin n)) (hAcyc : G.IsAcyclic)
    (r : Fin n) (hEdge : ∃ u v : Fin n, G.Adj u v ∧ u ≠ r ∧ v ≠ r) :
    ∃ ℓ p : Fin n, ℓ ≠ r ∧ p ≠ r ∧ G.Adj ℓ p ∧ (∀ w, G.Adj ℓ w → w = p) ∧
      ((∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ ℓ' ≠ r ∧ G.Adj ℓ' p ∧ ∀ w, G.Adj ℓ' w → w = p) ∨
       (∀ w, G.Adj p w → w = ℓ) ∨
       (∃ q : Fin n, q ≠ ℓ ∧ G.Adj p q ∧ ∀ w, G.Adj p w → w = ℓ ∨ w = q)) := by
  classical
  have hlen_lt : ∀ {u v : Fin n} (P : G.Walk u v), P.IsPath → P.length < n := by
    intro u v P hP
    have h1 : P.support.length ≤ Fintype.card (Fin n) := hP.support_nodup.length_le_card
    rw [P.length_support, Fintype.card_fin] at h1
    omega
  obtain ⟨u, v, huv, hur, hvr⟩ := hEdge
  have seed : ∃ z u₀ : Fin n, ∃ P : G.Walk u₀ z, P.IsPath ∧
      1 ≤ P.length ∧ (z = r → 2 ≤ P.length) ∧ (z ≠ r → ¬ G.Reachable r z) := by
    by_cases hreach : G.Reachable u r
    · obtain ⟨R, hR⟩ := hreach.exists_isPath
      by_cases hlong : 2 ≤ R.length
      · exact ⟨r, u, R, hR, by omega, fun _ => hlong, by simp⟩
      · cases R with
        | nil => exact False.elim (hur rfl)
        | cons h R =>
          cases R with
          | nil =>
            refine ⟨_, v, .cons huv.symm (.cons h .nil), ?_, by simp, by simp, by simp⟩
            exact SimpleGraph.Walk.IsPath.cons hR (by simp [huv.ne.symm, hvr])
          | cons h' R' => simp at hlong
    · exact ⟨u, v, .cons huv.symm .nil,
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne.symm]),
        by simp, fun he => False.elim (hur he), fun _ hr => hreach hr.symm⟩
  obtain ⟨z, u₀, R, hR, hRpos, hRroot, hRaway⟩ := seed
  set S : Finset ℕ := (Finset.range n).filter
    (fun k => ∃ u : Fin n, ∃ P : G.Walk u z, P.IsPath ∧ P.length = k)
  have hmem : ∀ {u : Fin n} (P : G.Walk u z), P.IsPath → P.length ∈ S := by
    intro u P hP
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlen_lt P hP), u, P, hP, rfl⟩
  have hS_ne : S.Nonempty := ⟨_, hmem R hR⟩
  set m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_max : ∀ {u : Fin n} (P : G.Walk u z), P.IsPath → P.length ≤ m :=
    fun P hP => Finset.le_max' S _ (hmem P hP)
  have hRm := hm_max R hR
  obtain ⟨_, ℓ, P, hP, hPlen⟩ := Finset.mem_filter.1 hm_mem
  cases P with
  | nil => simp at hPlen; omega
  | @cons _ p _ hlp Q =>
    have hQ : Q.IsPath := hP.of_cons
    have hℓ_not_Q : ℓ ∉ Q.support := by
      have hnd := hP.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hℓ_leaf : ∀ w, G.Adj ℓ w → w = p := by
      intro w hlw
      by_cases hw : w ∈ (SimpleGraph.Walk.cons hlp Q).support
      · simpa using hAcyc.eq_snd_of_adj_start hP hlw hw
      · exfalso
        have hP' : (SimpleGraph.Walk.cons hlw.symm (SimpleGraph.Walk.cons hlp Q)).IsPath :=
          SimpleGraph.Walk.IsPath.cons hP hw
        have hle := hm_max _ hP'
        simp only [SimpleGraph.Walk.length_cons] at hPlen hle
        omega
    have hnotQ_leaf : ∀ w, G.Adj p w → w ∉ Q.support → ∀ u, G.Adj w u → u = p := by
      intro w hpw hwQ u hwu
      by_contra hup
      by_cases huQ : u ∈ Q.support
      · set Q' := Q.takeUntil u huQ
        have hQ' : Q'.IsPath := hQ.takeUntil huQ
        have hR : (SimpleGraph.Walk.cons hpw (SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil)).IsPath := by
          refine SimpleGraph.Walk.IsPath.cons
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hwu.ne])) ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hpw.ne, Ne.symm hup⟩
        have heq := (hAcyc.subsingleton_path p u).elim ⟨Q', hQ'⟩ ⟨_, hR⟩
        have hw_in_R : w ∈ (SimpleGraph.Walk.cons hpw (SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil)).support := by
          simp
        have hw_in_Q' : w ∈ Q'.support := by
          rw [Subtype.mk.inj heq]; exact hw_in_R
        exact hwQ (SimpleGraph.Walk.support_takeUntil_subset_support Q huQ hw_in_Q')
      · have hP1 : (SimpleGraph.Walk.cons hpw.symm Q).IsPath :=
          SimpleGraph.Walk.IsPath.cons hQ hwQ
        have hu_not : u ∉ (SimpleGraph.Walk.cons hpw.symm Q).support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
          exact ⟨hwu.ne.symm, huQ⟩
        have hP2 : (SimpleGraph.Walk.cons hwu.symm (SimpleGraph.Walk.cons hpw.symm Q)).IsPath :=
          SimpleGraph.Walk.IsPath.cons hP1 hu_not
        have hle := hm_max _ hP2
        simp only [SimpleGraph.Walk.length_cons] at hPlen hle
        omega
    have away {w : Fin n} (hw : G.Reachable w z) (hn : w ∉ Q.support) : w ≠ r := by
      intro he
      by_cases hz : z = r
      · exact hn (by simpa [he, hz] using Q.end_mem_support)
      · exact hRaway hz (he ▸ hw)
    have hpr : p ≠ r := by
      intro he
      by_cases hz : z = r
      · have h2 := hRroot hz
        have hn : Q.Nil := hQ.nil_iff_eq.2 (he.trans hz.symm)
        have h0 : Q.length = 0 := by cases hn; rfl
        simp [h0] at hPlen
        omega
      · exact hRaway hz (he ▸ Q.reachable)
    refine ⟨ℓ, p, away (hlp.reachable.trans Q.reachable) hℓ_not_Q, hpr, hlp, hℓ_leaf, ?_⟩
    cases Q with
    | nil =>
      by_cases hother : ∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ G.Adj z ℓ'
      · obtain ⟨ℓ', hne, hadj⟩ := hother
        have hnot : ℓ' ∉ (SimpleGraph.Walk.nil : G.Walk z z).support := by
          simp [hadj.ne.symm]
        exact Or.inl ⟨ℓ', hne, away hadj.symm.reachable hnot, hadj.symm, hnotQ_leaf ℓ' hadj hnot⟩
      · refine Or.inr (Or.inl ?_)
        intro w hpw
        by_contra hwne
        exact hother ⟨w, hwne, hpw⟩
    | @cons _ q _ hpq Q' =>
      have hq_ne_ℓ : q ≠ ℓ := by
        intro hq
        apply hℓ_not_Q
        rw [← hq]
        simp
      by_cases hother : ∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ ℓ' ≠ q ∧ G.Adj p ℓ'
      · obtain ⟨ℓ', hne1, hne2, hadj⟩ := hother
        have hnot : ℓ' ∉ (SimpleGraph.Walk.cons hpq Q').support := by
          intro hmem
          exact hne2 (by simpa using hAcyc.eq_snd_of_adj_start hQ hadj hmem)
        exact Or.inl ⟨ℓ', hne1, away (hadj.symm.reachable.trans (SimpleGraph.Walk.cons hpq Q').reachable) hnot, hadj.symm, hnotQ_leaf ℓ' hadj hnot⟩
      · refine Or.inr (Or.inr ⟨q, hq_ne_ℓ, hpq, ?_⟩)
        intro w hpw
        by_contra hnot
        exact hother ⟨w, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h), hpw⟩

private def IsVC {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S

private def deleteVertexEdges {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ p ∧ v ≠ p
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private lemma deleteVertexEdges_le {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    deleteVertexEdges G p ≤ G :=
  fun _ _ h => h.1

private lemma edgeFinset_card_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℓ p : Fin n) (hlp : G.Adj ℓ p) [DecidableRel (G.deleteEdges {s(ℓ, p)}).Adj] :
    (G.deleteEdges {s(ℓ, p)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (G.deleteEdges {s(ℓ, p)}).edgeFinset = G.edgeFinset.erase s(ℓ, p) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  rw [heq]
  have hmem : s(ℓ, p) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hpos : 1 ≤ G.edgeFinset.card := Finset.one_le_card.2 ⟨s(ℓ, p), hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

private lemma edgeFinset_card_deleteVertex_deg1 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ p : Fin n) (hlp : G.Adj ℓ p)
    (hpdeg : ∀ w, G.Adj p w → w = ℓ) [DecidableRel (deleteVertexEdges G p).Adj] :
    (deleteVertexEdges G p).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (deleteVertexEdges G p).edgeFinset = G.edgeFinset.erase s(ℓ, p) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      dsimp only [deleteVertexEdges]
      constructor
      · rintro ⟨huv, hup, hvp⟩
        refine ⟨?_, huv⟩
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvp h2
        · exact hup h1
      · rintro ⟨hne, huv⟩
        refine ⟨huv, ?_, ?_⟩
        · intro hup; subst hup
          exact hne (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, hpdeg v huv⟩)
        · intro hvp; subst hvp
          exact hne (by rw [Sym2.eq_iff]; exact Or.inl ⟨hpdeg u huv.symm, rfl⟩)
  rw [heq]
  have hmem : s(ℓ, p) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hpos : 1 ≤ G.edgeFinset.card := Finset.one_le_card.2 ⟨s(ℓ, p), hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

private lemma edgeFinset_card_deleteVertex_deg2 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ p q : Fin n) (hlp : G.Adj ℓ p) (hpq : G.Adj p q)
    (hqne : q ≠ ℓ) (hpdeg : ∀ w, G.Adj p w → w = ℓ ∨ w = q)
    [DecidableRel (deleteVertexEdges G p).Adj] :
    (deleteVertexEdges G p).edgeFinset.card + 2 = G.edgeFinset.card := by
  have heq : (deleteVertexEdges G p).edgeFinset =
      (G.edgeFinset.erase s(ℓ, p)).erase s(p, q) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, Finset.mem_erase,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      dsimp only [deleteVertexEdges]
      constructor
      · rintro ⟨huv, hup, hvp⟩
        refine ⟨?_, ?_, huv⟩
        · intro he; rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hup h1
          · exact hvp h2
        · intro he; rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hvp h2
          · exact hup h1
      · rintro ⟨hne2, hne1, huv⟩
        refine ⟨huv, ?_, ?_⟩
        · intro hup; subst hup
          rcases hpdeg v huv with rfl | rfl
          · exact hne1 (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩)
          · exact hne2 (by rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩)
        · intro hvp; subst hvp
          rcases hpdeg u huv.symm with rfl | rfl
          · exact hne1 (by rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩)
          · exact hne2 (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩)
  rw [heq]
  have hmem1 : s(ℓ, p) ∈ G.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hne_edges : s(p, q) ≠ s(ℓ, p) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hlp.ne h1.symm
    · exact hqne h2
  have hmem2 : s(p, q) ∈ G.edgeFinset.erase s(ℓ, p) :=
    Finset.mem_erase.2 ⟨hne_edges, by rw [SimpleGraph.mem_edgeFinset]; exact hpq⟩
  have hpos2 : 1 ≤ (G.edgeFinset.erase s(ℓ, p)).card := Finset.one_le_card.2 ⟨s(p, q), hmem2⟩
  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]
  rw [Finset.card_erase_of_mem hmem1] at hpos2
  omega

private lemma cover_edge {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ p : Fin n)
    (S₁ : Finset (Fin n)) (hS₁ : IsVC (G.deleteEdges {s(ℓ,p)}) S₁) :
    IsVC G (insert p S₁) := by
  intro u v huv
  by_cases hmem : s(u, v) = s(ℓ, p)
  · rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
    · exact Or.inr (hvp ▸ Finset.mem_insert_self p S₁)
    · exact Or.inl (hup ▸ Finset.mem_insert_self p S₁)
  · have hadj : (G.deleteEdges {s(ℓ, p)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩
    rcases hS₁ u v hadj with hu | hv
    · exact Or.inl (Finset.mem_insert_of_mem hu)
    · exact Or.inr (Finset.mem_insert_of_mem hv)

private lemma cover_parent {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n)
    (S : Finset (Fin n)) (hc : IsVC (deleteVertexEdges G p) S) : IsVC G (insert p S) := by
  intro u v huv
  by_cases hu : u = p
  · simp [hu]
  by_cases hv : v = p
  · simp [hv]
  exact (hc u v ⟨huv, hu,hv⟩).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem

private lemma cover_sibling {n : ℕ} (G : SimpleGraph (Fin n)) (r ℓ ℓ' p : Fin n)
    (hℓ'ne : ℓ' ≠ ℓ) (hℓ'p : G.Adj ℓ' p) (hℓ'leaf : ∀ w, G.Adj ℓ' w → w = p)
    (hpr : p ≠ r) (hℓ'r : ℓ' ≠ r)
    (S₁ : Finset (Fin n)) (hS₁ : IsVC (G.deleteEdges {s(ℓ,p)}) S₁) :
    ∃ S, IsVC G S ∧ (r ∈ S ↔ r ∈ S₁) ∧ S.card = S₁.card := by
  by_cases hp : p ∈ S₁
  · have hcov : IsVC G S₁ := by
      intro u v huv
      by_cases hmem : s(u, v) = s(ℓ, p)
      · rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
        · exact Or.inr (hvp ▸ hp)
        · exact Or.inl (hup ▸ hp)
      · exact hS₁ u v (SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩)
    exact ⟨S₁, hcov, Iff.rfl, rfl⟩
  · have hℓ'in : ℓ' ∈ S₁ := by
      have hne_edge : s(ℓ', p) ≠ s(ℓ, p) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hℓ'ne h1
        · exact hℓ'p.ne h1
      have hadj : (G.deleteEdges {s(ℓ, p)}).Adj ℓ' p :=
        SimpleGraph.deleteEdges_adj.2 ⟨hℓ'p, by simpa using hne_edge⟩
      rcases hS₁ ℓ' p hadj with h | h
      · exact h
      · exact absurd h hp
    set S' := insert p (S₁.erase ℓ')
    have hcov : IsVC G S' := by
      intro u v huv
      by_cases hmem : s(u, v) = s(ℓ, p)
      · rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
        · exact Or.inr (hvp ▸ Finset.mem_insert_self p _)
        · exact Or.inl (hup ▸ Finset.mem_insert_self p _)
      · rcases hS₁ u v (SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩) with hu | hv
        · by_cases huℓ : u = ℓ'
          · subst huℓ
            have hv_eq : v = p := hℓ'leaf v huv
            exact Or.inr (hv_eq ▸ Finset.mem_insert_self p _)
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huℓ, hu⟩))
        · by_cases hvℓ : v = ℓ'
          · subst hvℓ
            have hu_eq : u = p := hℓ'leaf u huv.symm
            exact Or.inl (hu_eq ▸ Finset.mem_insert_self p _)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvℓ, hv⟩))
    have hcard : S'.card = S₁.card := by
      have hp_not : p ∉ S₁.erase ℓ' := fun h => hp (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hp_not, Finset.card_erase_of_mem hℓ'in]
      have hpos : 1 ≤ S₁.card := Finset.one_le_card.2 ⟨ℓ', hℓ'in⟩
      omega
    exact ⟨S', hcov, by simp [S', Ne.symm hpr, Ne.symm hℓ'r], hcard⟩

private noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact G.edgeFinset.card

private def budget {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (B : Bool → ℕ → Prop)
    (s : ℕ) : Prop :=
  ∃ S : Finset (Fin n), IsVC G S ∧ ∃ b : ℕ,
    B (decide (r ∈ S)) b ∧ edges G + S.card + b ≤ s + 2

private lemma budget_lift {n : ℕ} {G H : SimpleGraph (Fin n)} {r : Fin n}
    {B : Bool → ℕ → Prop} {s t k : ℕ} (ih : budget H r B t)
    (cover : ∀ S, IsVC H S → ∃ T, IsVC G T ∧ (r ∈ T ↔ r ∈ S) ∧ T.card ≤ S.card + k)
    (hs : edges G + k + t ≤ edges H + s) : budget G r B s := by
  obtain ⟨S, hS, b, hb, hle⟩ := ih
  obtain ⟨T, hT, hr, hc⟩ := cover S hS
  exact ⟨T, hT, b, by simpa only [propext hr] using hb, by omega⟩

private lemma rooted_induction {n : ℕ} (r : Fin n)
    (C : SimpleGraph (Fin n) → ℕ → Prop) (B : Bool → ℕ → Prop)
    (star : ∀ G t, C G t → (∀ u v, G.Adj u v → u = r ∨ v = r) → budget G r B t)
    (cut : ∀ G t ℓ p, C G t → ℓ ≠ r → p ≠ r → G.Adj ℓ p →
      (∀ w, G.Adj ℓ w → w = p) →
      (1 ≤ t ∧ C (G.deleteEdges {s(ℓ,p)}) (t-1)) ∧
      (2 ≤ t ∧ C (deleteVertexEdges G p) (t-2)) ∧
      ((2 ≤ t ∧ C (G.deleteEdges {s(ℓ,p)}) (t-2)) ∨
       (3 ≤ t ∧ C (deleteVertexEdges G p) (t-3)))) :
    ∀ t G, G.IsAcyclic → C G t → budget G r B t := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro G hG hc
    by_cases ho : ∃ u v, G.Adj u v ∧ u ≠ r ∧ v ≠ r
    · obtain ⟨ℓ,p,hlr,hpr,hlp,hl,hsib | hone | htwo⟩ := rooted_leaf_cases G hG r ho
      all_goals
        have cuts := cut G t ℓ p hc hlr hpr hlp hl
        have e0 : edges (G.deleteEdges {s(ℓ,p)}) + 1 = edges G := by
          unfold edges
          convert! edgeFinset_card_deleteEdge G ℓ p hlp using 1 <;> congr!
        have a0 := hG.anti (SimpleGraph.deleteEdges_le _ : G.deleteEdges {s(ℓ,p)} ≤ G)
        have a1 := hG.anti (deleteVertexEdges_le G p)
      · obtain ⟨ℓ', hne, hr', ha, hleaf⟩ := hsib
        obtain ⟨ht, hcut⟩ := cuts.1
        apply budget_lift (k := 0) (ih (t-1) (by omega) _ a0 hcut) _ (by omega)
        intro S hS
        obtain ⟨T,hT,hmem,hcard⟩ := cover_sibling G r ℓ ℓ' p hne ha hleaf hpr hr' S hS
        exact ⟨T,hT,hmem,by omega⟩
      · obtain ⟨ht, hcut⟩ := cuts.2.1
        have e1 : edges (deleteVertexEdges G p) + 1 = edges G := by
          unfold edges
          convert! edgeFinset_card_deleteVertex_deg1 G ℓ p hlp hone using 1 <;> congr!
        apply budget_lift (k := 1) (ih (t-2) (by omega) _ a1 hcut) _ (by omega)
        intro S hS
        exact ⟨insert p S, cover_parent G p S hS, by simp [Ne.symm hpr], Finset.card_insert_le p S⟩
      · obtain ⟨z,hz,hpz,hd⟩ := htwo
        rcases cuts.2.2 with ⟨ht,hcut⟩ | ⟨ht,hcut⟩
        · apply budget_lift (k := 1) (ih (t-2) (by omega) _ a0 hcut) _ (by omega)
          intro S hS
          exact ⟨insert p S, cover_edge G ℓ p S hS, by simp [Ne.symm hpr], Finset.card_insert_le p S⟩
        · have e1 : edges (deleteVertexEdges G p) + 2 = edges G := by
            unfold edges
            convert! edgeFinset_card_deleteVertex_deg2 G ℓ p z hlp hpz hz hd using 1 <;> congr!
          apply budget_lift (k := 1) (ih (t-3) (by omega) _ a1 hcut) _ (by omega)
          intro S hS
          exact ⟨insert p S, cover_parent G p S hS, by simp [Ne.symm hpr], Finset.card_insert_le p S⟩
    · apply star G t hc
      intro u v huv
      by_contra! h
      exact ho ⟨u,v,huv,h⟩

private noncomputable def active {d m : ℕ} (G : SimpleGraph (Fin d))
    (e : Fin d ↪ Fin m) (H : (Fin m → Bool) → Bool) (x : Fin m → Bool) : Bool := by
  classical exact H x || decide (∃ u v, G.Adj u v ∧ x (e u) = true ∧ x (e v) = true)

private lemma active_leaf_false {d m : ℕ} (G : SimpleGraph (Fin d))
    (e : Fin d ↪ Fin m) (H : (Fin m → Bool) → Bool) (ℓ p : Fin d)
     (hleaf : ∀ w, G.Adj ℓ w → w = p)
    (hH : ∀ x, H (Function.update x (e ℓ) false) = H x) (x : Fin m → Bool) :
    active G e H (Function.update x (e ℓ) false) = active (G.deleteEdges {s(ℓ,p)}) e H x := by
  classical
  rw [active, active, hH]
  congr 1
  apply decide_eq_decide.2
  constructor
  · rintro ⟨u, v, huv, hux, hvx⟩
    have huℓ : u ≠ ℓ := by intro h; subst h; simp at hux
    have hvℓ : v ≠ ℓ := by intro h; subst h; simp at hvx
    have hne1 : e u ≠ e ℓ := fun h => huℓ (e.injective h)
    have hne2 : e v ≠ e ℓ := fun h => hvℓ (e.injective h)
    rw [Function.update_of_ne hne1] at hux
    rw [Function.update_of_ne hne2] at hvx
    refine ⟨u, v, SimpleGraph.deleteEdges_adj.2 ⟨huv, ?_⟩, hux, hvx⟩
    intro heq
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huℓ rfl
    · exact hvℓ rfl
  · rintro ⟨u, v, hadj, hux, hvx⟩
    obtain ⟨huv, hne⟩ := SimpleGraph.deleteEdges_adj.1 hadj
    simp only [Set.mem_singleton_iff] at hne
    have huℓ : u ≠ ℓ := by
      intro h; subst h
      have hv_eq : v = p := hleaf v huv
      subst hv_eq
      exact hne rfl
    have hvℓ : v ≠ ℓ := by
      intro h; subst h
      have hu_eq : u = p := hleaf u huv.symm
      subst hu_eq
      exact hne Sym2.eq_swap
    have hne1 : e u ≠ e ℓ := fun h => huℓ (e.injective h)
    have hne2 : e v ≠ e ℓ := fun h => hvℓ (e.injective h)
    exact ⟨u, v, huv, by rw [Function.update_of_ne hne1]; exact hux,
      by rw [Function.update_of_ne hne2]; exact hvx⟩

private lemma active_leaf_true {d m : ℕ} (G : SimpleGraph (Fin d))
    (e : Fin d ↪ Fin m) (H : (Fin m → Bool) → Bool) (ℓ p : Fin d)
    (hlp : G.Adj ℓ p) (hleaf : ∀ w, G.Adj ℓ w → w = p)
    (hH : ∀ x, H (Function.update x (e ℓ) true) = H x) (x : Fin m → Bool) :
    active G e H (Function.update x (e ℓ) true) = (active (deleteVertexEdges G p) e H x || x (e p)) := by
  classical
  rw [active, active, hH, Bool.or_assoc, Bool.or_comm (decide _) (x (e p))]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hpneℓ : e p ≠ e ℓ :=
    fun h => hlp.ne.symm (e.injective h)
  constructor
  · rintro ⟨u, v, huv, hux, hvx⟩
    by_cases hup : u = p
    · subst hup
      rw [Function.update_of_ne hpneℓ] at hux
      exact Or.inl hux
    · by_cases hvp : v = p
      · subst hvp
        rw [Function.update_of_ne hpneℓ] at hvx
        exact Or.inl hvx
      · right
        have huℓ : u ≠ ℓ := fun h => hvp (hleaf v (h ▸ huv))
        have hvℓ : v ≠ ℓ := fun h => hup (hleaf u (h ▸ huv.symm))
        have hne1 : e u ≠ e ℓ := fun h => huℓ (e.injective h)
        have hne2 : e v ≠ e ℓ := fun h => hvℓ (e.injective h)
        rw [Function.update_of_ne hne1] at hux
        rw [Function.update_of_ne hne2] at hvx
        exact ⟨u, v, ⟨huv, hup, hvp⟩, hux, hvx⟩
  · rintro (hpx | ⟨u, v, ⟨huv, hup, hvp⟩, hux, hvx⟩)
    · exact ⟨ℓ, p, hlp, by simp, by rw [Function.update_of_ne hpneℓ]; exact hpx⟩
    · have huℓ : u ≠ ℓ := fun h => hvp (hleaf v (h ▸ huv))
      have hvℓ : v ≠ ℓ := fun h => hup (hleaf u (h ▸ huv.symm))
      have hne1 : e u ≠ e ℓ := fun h => huℓ (e.injective h)
      have hne2 : e v ≠ e ℓ := fun h => hvℓ (e.injective h)
      exact ⟨u, v, huv, by rw [Function.update_of_ne hne1]; exact hux,
        by rw [Function.update_of_ne hne2]; exact hvx⟩

private lemma active_of_single {d m : ℕ} (G : SimpleGraph (Fin d)) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool) (x : Fin m → Bool) (p : Fin d)
    (h : ∀ i, x (e i) = true → i = p) : active G e H x = H x := by
  classical
  have hno : ¬ ∃ u v, G.Adj u v ∧ x (e u) = true ∧ x (e v) = true := by
    rintro ⟨u,v, huv, hu, hv⟩
    exact huv.ne ((h u hu).trans (h v hv).symm)
  simp [active,hno]

private lemma active_dep {d m : ℕ} (G : SimpleGraph (Fin d)) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool) (ℓ p : Fin d) (ha : G.Adj ℓ p)
    (hfalse : ∀ z : Fin d → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false)
    (hH : ∀ x b, H (Function.update x (e ℓ) b) = H x) :
    ∃ x, active G e H (Function.update x (e ℓ) false) ≠
         active G e H (Function.update x (e ℓ) true) := by
  obtain ⟨x,hx,hf⟩ := hfalse (fun i => decide (i=p))
  have h0 : ∀ i, Function.update x (e ℓ) false (e i) = true → i = p := by
    intro i ht
    by_cases hi : i = ℓ
    · subst i; simp at ht
    · simpa [Function.update_of_ne (e.injective.ne hi), hx] using ht
  have h1 : ∃ u v, G.Adj u v ∧ Function.update x (e ℓ) true (e u) = true ∧
      Function.update x (e ℓ) true (e v) = true :=
    ⟨ℓ,p,ha,by simp,by simp [Function.update_of_ne (e.injective.ne ha.ne.symm),hx]⟩
  refine ⟨x, ?_⟩
  rw [active_of_single G e H _ p h0, hH, hf]
  simp [active,h1]

private lemma active_nc {d m : ℕ} (G : SimpleGraph (Fin d)) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool) (r : Fin d)
    (hfalse : ∀ z : Fin d → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false)
    (htrue : ∃ x, H x = true) :
    ∃ x y, active G e H x = false ∧ active G e H y = true ∧ ∀ i, x (e i) = false := by
  obtain ⟨x,hx,hf⟩ := hfalse (fun _ => false)
  obtain ⟨y,hy⟩ := htrue
  refine ⟨x,y,?_,by simp [active,hy],hx⟩
  rw [active_of_single G e H _ r (by simp [hx]),hf]

private lemma active_isolated {d m : ℕ} (G : SimpleGraph (Fin d)) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool) (p : Fin d) (hH : ∀ x b, H (Function.update x (e p) b) = H x)
    (x : Fin m → Bool) (b : Bool) :
    active (deleteVertexEdges G p) e H (Function.update x (e p) b) =
      active (deleteVertexEdges G p) e H x := by
  classical
  rw [active,active,hH]
  congr 1
  apply decide_eq_decide.2
  constructor <;> rintro ⟨u,v,ha,hu,hv⟩
  · exact ⟨u,v,ha,by simpa [Function.update_of_ne (e.injective.ne ha.2.1)] using hu,
      by simpa [Function.update_of_ne (e.injective.ne ha.2.2)] using hv⟩
  · exact ⟨u,v,ha,by simpa [Function.update_of_ne (e.injective.ne ha.2.1)] using hu,
      by simpa [Function.update_of_ne (e.injective.ne ha.2.2)] using hv⟩

private lemma active_cuts {d m : ℕ} (r : Fin d) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool)
    (hfalse : ∀ z : Fin d → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false)
    (htrue : ∃ x, H x = true)
    (hi : ∀ i, i ≠ r → ∀ x b, H (Function.update x (e i) b) = H x)
    (G : SimpleGraph (Fin d)) (t : ℕ) (ℓ p : Fin d)
    (hc : HasCircuitSize m (active G e H) t) (hlr : ℓ ≠ r) (hpr : p ≠ r)
    (ha : G.Adj ℓ p) (hl : ∀ w, G.Adj ℓ w → w = p) :
      (1 ≤ t ∧ HasCircuitSize m (active (G.deleteEdges {s(ℓ,p)}) e H) (t-1)) ∧
      (2 ≤ t ∧ HasCircuitSize m (active (deleteVertexEdges G p) e H) (t-2)) ∧
      ((2 ≤ t ∧ HasCircuitSize m (active (G.deleteEdges {s(ℓ,p)}) e H) (t-2)) ∨
       (3 ≤ t ∧ HasCircuitSize m (active (deleteVertexEdges G p) e H) (t-3))) := by
  classical
  let F := active G e H
  let F₀ := active (G.deleteEdges {s(ℓ,p)}) e H
  let D := active (deleteVertexEdges G p) e H
  let F₁ := fun x => D x || x (e p)
  have eq0 : (fun x => F (Function.update x (e ℓ) false)) = F₀ :=
    funext (active_leaf_false G e H ℓ p hl (fun x => hi ℓ hlr x false))
  have eq1 : (fun x => F (Function.update x (e ℓ) true)) = F₁ :=
    funext (active_leaf_true G e H ℓ p ha hl (fun x => hi ℓ hlr x true))
  obtain ⟨x₀,y₀,hx₀,hy₀,_⟩ := active_nc (G.deleteEdges {s(ℓ,p)}) e H r hfalse htrue
  obtain ⟨x,y,hx,hy,hzeros⟩ := active_nc (deleteVertexEdges G p) e H r hfalse htrue
  have nc0 : ∃ x y, F (Function.update x (e ℓ) false) ≠ F (Function.update y (e ℓ) false) :=
    ⟨x₀,y₀,by rw [congrFun eq0 x₀,congrFun eq0 y₀]; simpa [F₀,hx₀,hy₀]⟩
  have nc1 : ∃ x y, F (Function.update x (e ℓ) true) ≠ F (Function.update y (e ℓ) true) :=
    ⟨x,y,by rw [congrFun eq1 x,congrFun eq1 y]; simp [F₁,D,hx,hy,hzeros]⟩
  have peq : (fun x => F₁ (Function.update x (e p) false)) = D := by
    funext u; simp [F₁,D,active_isolated G e H p (hi p hpr)]
  have pd : ∃ u, F₁ (Function.update u (e p) false) ≠ F₁ (Function.update u (e p) true) :=
    ⟨x,by rw [congrFun peq x]; simp [F₁,D,hx]⟩
  have pnc : ∃ u v, F₁ (Function.update u (e p) false) ≠ F₁ (Function.update v (e p) false) :=
    ⟨x,y,by rw [congrFun peq x,congrFun peq y]; simp [D,hx,hy]⟩
  have cutp : ∀ j, HasCircuitSize m F₁ j → 1 ≤ j ∧ HasCircuitSize m D (j-1) := by
    intro j hj
    simpa only [peq] using elim_one_var (e p) false hj pd pnc
  have dep := active_dep G e H ℓ p ha hfalse (hi ℓ hlr)
  obtain ⟨ht,hf⟩ := elim_one_var (e ℓ) false hc dep nc0
  obtain ⟨_,hg⟩ := elim_one_var (e ℓ) true hc dep nc1
  change HasCircuitSize m (fun x => F (Function.update x (e ℓ) false)) _ at hf
  change HasCircuitSize m (fun x => F (Function.update x (e ℓ) true)) _ at hg
  rw [eq0] at hf
  rw [eq1] at hg
  obtain ⟨hp,hd⟩ := cutp _ hg
  refine ⟨⟨ht,hf⟩,⟨by omega,hd⟩,?_⟩
  obtain ⟨ht2,h2 | h2⟩ := elim_two_var (e ℓ) hc dep nc0 nc1
  · exact Or.inl ⟨ht2, by change HasCircuitSize m F₀ _; rw [←eq0]; exact h2⟩
  · have hsize : HasCircuitSize m F₁ (t-2) := by simpa only [←eq1] using h2
    obtain ⟨hx',hh⟩ := cutp _ hsize
    exact Or.inr ⟨by omega, hh⟩

private lemma star_reduce {d m : ℕ} (r a : Fin d) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool)
    (hfalse : ∀ z : Fin d → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false)
    (htrue : ∃ x, H x = true)
    (hi : ∀ i, i ≠ r → ∀ x b, H (Function.update x (e i) b) = H x) :
    ∀ t (G : SimpleGraph (Fin d)), G.Adj r a →
    (∀ u v, G.Adj u v → u = r ∨ v = r) → HasCircuitSize m (active G e H) t →
    ∃ q, HasCircuitSize m (fun x => H x || (x (e r) && x (e a))) q ∧ edges G + q ≤ t+1 := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro G hra star hc
    by_cases ho : ∃ l, G.Adj r l ∧ l ≠ a
    · obtain ⟨l,hrl,hla⟩ := ho
      have hlr := hrl.ne.symm
      have hl : ∀ w, G.Adj l w → w = r := fun w h => (star l w h).resolve_left hlr
      let D := G.deleteEdges {s(l,r)}
      have hD : D.Adj r a := by
        refine SimpleGraph.deleteEdges_adj.2 ⟨hra, ?_⟩
        simp [Sym2.eq_iff, Ne.symm hla,hrl.ne]
      have eq0 : (fun x => active G e H (Function.update x (e l) false)) = active D e H :=
        funext (active_leaf_false G e H l r hl (fun x => hi l hlr x false))
      obtain ⟨x,y,hx,hy,_⟩ := active_nc D e H r hfalse htrue
      have nc : ∃ x y, active G e H (Function.update x (e l) false) ≠
          active G e H (Function.update y (e l) false) :=
        ⟨x,y,by rw [congrFun eq0 x,congrFun eq0 y,hx,hy]; decide⟩
      obtain ⟨ht,hcut⟩ := elim_one_var (e l) false hc
        (active_dep G e H l r hrl.symm hfalse (hi l hlr)) nc
      rw [eq0] at hcut
      obtain ⟨q,hq,hcost⟩ := ih (t-1) (by omega) D hD (fun u v h => star u v h.1) hcut
      have he : edges D + 1 = edges G := by
        unfold D edges
        convert! edgeFinset_card_deleteEdge G l r hrl.symm using 1 <;> congr!
      exact ⟨q,hq,by omega⟩
    · have onlyA : ∀ v, G.Adj r v → v = a := by
        intro v hv
        by_contra hn
        exact ho ⟨v,hv,hn⟩
      have onlyEdge : ∀ u v, G.Adj u v → (u=r ∧ v=a) ∨ (u=a ∧ v=r) := by
        intro u v h
        rcases star u v h with rfl | rfl
        · exact Or.inl ⟨rfl,onlyA v h⟩
        · exact Or.inr ⟨onlyA u h.symm,rfl⟩
      have he : G.edgeFinset = {s(r,a)} := by
        ext z
        induction z using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_singleton,Sym2.eq_iff]
          exact ⟨onlyEdge u v, fun h => by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact hra; exact hra.symm⟩
      have hcount : edges G = 1 := by
        unfold edges
        convert! congrArg Finset.card he using 1 <;> simp
      have hfun : active G e H = (fun x => H x || (x (e r) && x (e a))) := by
        funext x
        unfold active
        congr 1
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · rintro ⟨u,v,huv,hu,hv⟩
          rcases onlyEdge u v huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hu,hv⟩
          · exact ⟨hv,hu⟩
        · rintro ⟨hr,ha⟩
          exact ⟨r,a,hra,hr,ha⟩
      exact ⟨t,hfun ▸ hc,by omega⟩

private def baseCost {d m : ℕ} (r : Fin d) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool) : Bool → ℕ → Prop
  | false,b => ∃ c, HasCircuitSize m H c ∧ b = c+2
  | true,b => ∃ l : Fin d, l ≠ r ∧ HasCircuitSize m (fun x => H x || (x (e r) && x (e l))) b

private lemma shared_lower {d m : ℕ} (r : Fin d) (e : Fin d ↪ Fin m)
    (H : (Fin m → Bool) → Bool)
    (hfalse : ∀ z : Fin d → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false)
    (htrue : ∃ x, H x = true)
    (hi : ∀ i, i ≠ r → ∀ x b, H (Function.update x (e i) b) = H x) (t : ℕ)
    (G : SimpleGraph (Fin d)) (ha : G.IsAcyclic) (hc : HasCircuitSize m (active G e H) t) :
    budget G r (baseCost r e H) t := by
  classical
  apply rooted_induction r (fun G t => HasCircuitSize m (active G e H) t) _ _
    (active_cuts r e H hfalse htrue hi) t G ha hc
  intro D j hcir star
  by_cases had : ∃ l, D.Adj r l
  · obtain ⟨l,hl⟩ := had
    obtain ⟨q,hq,hcost⟩ := star_reduce r l e H hfalse htrue hi j D hl star hcir
    refine ⟨{r},fun u v h => ?_,q,?_,by simp; omega⟩
    · simpa using star u v h
    · simpa [baseCost] using (show ∃ l : Fin d, l ≠ r ∧
        HasCircuitSize m (fun x => H x || (x (e r) && x (e l))) q from ⟨l,hl.ne.symm,hq⟩)
  · have none : ∀ u v, ¬ D.Adj u v := by
      intro u v h
      rcases star u v h with rfl | rfl
      · exact had ⟨v,h⟩
      · exact had ⟨u,h.symm⟩
    have eqf : active D e H = H := by funext x; simp [active,none]
    have he : edges D = 0 := by
      unfold edges
      apply Finset.card_eq_zero.2
      ext z
      induction z using Sym2.ind with
      | _ u v => simp [SimpleGraph.mem_edgeFinset, none]
    exact ⟨∅,fun u v h => (none u v h).elim,j+2,by simpa [baseCost] using
      (show ∃ c, HasCircuitSize m H c ∧ j+2 = c+2 from ⟨j,eqf ▸ hcir,rfl⟩),by simp [he]⟩

private def withOr {a m : ℕ} (j : Fin a ↪ Fin m) (F : (Fin m → Bool) → Bool)
    (A : Finset (Fin a)) (x : Fin m → Bool) : Bool :=
  F x || decide (∃ i ∈ A, x (j i) = true)

private lemma strip_or {a m : ℕ} (j : Fin a ↪ Fin m) (F : (Fin m → Bool) → Bool)
    (hi : ∀ i x b, F (Function.update x (j i) b) = F x)
    (hzero : ∃ x, F x = false ∧ ∀ i, x (j i) = false) (hone : ∃ x, F x = true)
    (A : Finset (Fin a)) :
    ∀ s, HasCircuitSize m (withOr j F A) s → ∃ t, HasCircuitSize m F t ∧ t+A.card ≤ s := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro s hc
    have hf : withOr j F ∅ = F := by funext x; simp [withOr]
    exact ⟨s,hf ▸ hc,by simp⟩
  | @insert i A hiA ih =>
    intro s hc
    obtain ⟨x,hx,hz⟩ := hzero
    obtain ⟨y,hy⟩ := hone
    have cut : (fun u => withOr j F (insert i A) (Function.update u (j i) false)) = withOr j F A := by
      funext u
      simp only [withOr,hi]
      congr 1
      apply decide_eq_decide.2
      constructor
      · rintro ⟨v,hv,hvv⟩
        rcases Finset.mem_insert.1 hv with rfl | hA
        · simp at hvv
        · have hvn : v ≠ i := fun h => hiA (h ▸ hA)
          exact ⟨v,hA,by simpa [Function.update_of_ne (j.injective.ne hvn)] using hvv⟩
      · rintro ⟨v,hv,hvv⟩
        have hvn : v ≠ i := fun h => hiA (h ▸ hv)
        exact ⟨v,Finset.mem_insert_of_mem hv,by simpa [Function.update_of_ne (j.injective.ne hvn)] using hvv⟩
    have eqx : withOr j F A x = false := by simp [withOr,hx,hz]
    have eqy : withOr j F A y = true := by simp [withOr,hy]
    have eq1 : withOr j F (insert i A) (Function.update x (j i) true) = true := by
      have he : ∃ v ∈ insert i A, Function.update x (j i) true (j v) = true :=
        ⟨i,Finset.mem_insert_self _ _,by simp⟩
      simp [withOr,he]
    obtain ⟨hs,hc'⟩ := elim_one_var (j i) false hc
      ⟨x,by rw [congrFun cut x,eqx,eq1]; decide⟩
      ⟨x,y,by rw [congrFun cut x,congrFun cut y,eqx,eqy]; decide⟩
    rw [cut] at hc'
    obtain ⟨t,ht,hle⟩ := ih _ hc'
    exact ⟨t,ht,by rw [Finset.card_insert_of_notMem hiA]; omega⟩

theorem bound :
    ∀ (n k a : ℕ) (K : SimpleGraph (Fin (k + 1))) [DecidableRel K.Adj] (g : (Fin n → Bool) → Bool → Bool), K.IsAcyclic → (∃ (y y' : Fin n → Bool) (b b' : Bool), g y b ≠ g y' b') → (∃ y : Fin n → Bool, g y false = false) → (∃ y : Fin n → Bool, g y true = false) → ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (n + ((k + 1) + a)) (fun x : Fin (n + ((k + 1) + a)) → Bool => g (fun i : Fin n => x (Fin.castAdd ((k + 1) + a) i)) (x (Fin.natAdd n (Fin.castAdd a (0 : Fin (k + 1))))) || decide (∃ u w : Fin (k + 1), K.Adj u w ∧ x (Fin.natAdd n (Fin.castAdd a u)) = true ∧ x (Fin.natAdd n (Fin.castAdd a w)) = true) || decide (∃ i : Fin a, x (Fin.natAdd n (Fin.natAdd (k + 1) i)) = true)) s → (∃ (S : Finset (Fin (k + 1))) (c : ℕ), (∀ u w : Fin (k + 1), K.Adj u w → u ∈ S ∨ w ∈ S) ∧ (0 : Fin (k + 1)) ∉ S ∧ PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun z : Fin (n + 1) → Bool => g (fun i : Fin n => z i.castSucc) (z (Fin.last n))) c ∧ a + K.edgeFinset.card + c + S.card ≤ s) ∨ (∃ (S : Finset (Fin (k + 1))) (q : ℕ), (∀ u w : Fin (k + 1), K.Adj u w → u ∈ S ∨ w ∈ S) ∧ (0 : Fin (k + 1)) ∈ S ∧ PEqualNP.MetaComplexity.HasCircuitSize (n + 1 + 1) (fun z : Fin (n + 1 + 1) → Bool => g (fun i : Fin n => z i.castSucc.castSucc) (z (Fin.last n).castSucc) || (z (Fin.last n).castSucc && z (Fin.last (n + 1)))) q ∧ a + K.edgeFinset.card + q + S.card ≤ s + 2) := by
  classical
  intro n k a K inst g hacy hnon hf0 hf1 s hc
  let m := n + ((k+1)+a)
  let e : Fin (k+1) ↪ Fin m :=
    ⟨fun i => Fin.natAdd n (Fin.castAdd a i),
      fun _ _ h => Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩
  let j : Fin a ↪ Fin m :=
    ⟨fun i => Fin.natAdd n (Fin.natAdd (k+1) i),
      fun _ _ h => Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩
  let Y : Fin n → Fin m := Fin.castAdd ((k+1)+a)
  have eA (v : Fin (k+1)) : e v = Fin.natAdd n (Fin.castAdd a v) := rfl
  have jA (v : Fin a) : j v = Fin.natAdd n (Fin.natAdd (k+1) v) := rfl
  let H := fun x : Fin m → Bool => g (fun i => x (Y i)) (x (e 0))
  have hYe : ∀ i v, Y i ≠ e v := by
    intro i v h
    have := congrArg Fin.val h
    simp [Y,e,Fin.castAdd,Fin.natAdd] at this
    omega
  have hYj : ∀ i b, Y i ≠ j b := by
    intro i b h
    have := congrArg Fin.val h
    simp [Y,j,Fin.castAdd,Fin.natAdd] at this
    omega
  have hej : ∀ v b, e v ≠ j b := by
    intro v b h
    have := congrArg Fin.val h
    simp [e,j,Fin.castAdd,Fin.natAdd] at this
    omega
  have hfalse : ∀ z : Fin (k+1) → Bool, ∃ x, (∀ i, x (e i) = z i) ∧ H x = false := by
    intro z
    have hex : ∃ y, g y (z 0) = false := by cases z 0 <;> assumption
    obtain ⟨y,hy⟩ := hex
    refine ⟨Fin.append y (Fin.append z (fun _ => false)), ?_, ?_⟩
    · intro i; simp [eA]
    · simpa [H,eA,Y] using hy
  obtain ⟨y₀,y₁,b₀,b₁,hne⟩ := hnon
  have hval : ∃ y b, g y b = true := by
    cases h0 : g y₀ b₀
    · exact ⟨y₁,b₁,by cases h1 : g y₁ b₁ <;> simp_all⟩
    · exact ⟨y₀,b₀,h0⟩
  have htrue : ∃ x, H x = true := by
    obtain ⟨y,b,hy⟩ := hval
    exact ⟨Fin.append y (fun _ => b), by simpa [H,eA,Y] using hy⟩
  have hi : ∀ i : Fin (k+1), i ≠ 0 → ∀ x b, H (Function.update x (e i) b) = H x := by
    intro i h x b
    simp [H,Function.update_of_ne (e.injective.ne h.symm),Function.update_of_ne (hYe _ i)]
  let F := active K e H
  have Fi : ∀ i x b, F (Function.update x (j i) b) = F x := by
    intro i x b
    simp [F,active,H,Function.update_of_ne (hYj _ i),Function.update_of_ne (hej _ i)] <;> congr!
  have fzero : ∃ x, F x = false ∧ ∀ i, x (j i) = false := by
    obtain ⟨y,hy⟩ := hf0
    let x : Fin m → Bool := Fin.append y (fun _ => false)
    refine ⟨x,?_,by simp [x,jA]⟩
    simp [F,active,H,x,eA,Y,hy]
  have fone : ∃ x, F x = true := by
    obtain ⟨x,hx⟩ := htrue
    exact ⟨x,by simp [F,active,hx]⟩
  have hfull : HasCircuitSize m (withOr j F Finset.univ) s := by
    convert hc using 1
    funext x
    simp [withOr,F,active,H,Y,eA,jA] <;> congr!
  obtain ⟨t,ht,hcost⟩ := strip_or j F Fi fzero fone Finset.univ s hfull
  simp only [Finset.card_univ,Fintype.card_fin] at hcost
  obtain ⟨S,hS,b,hb,hle⟩ := shared_lower 0 e H hfalse htrue hi t K hacy ht
  have heq : edges K = K.edgeFinset.card := by unfold edges; congr!
  rw [heq] at hle
  by_cases hroot : (0 : Fin (k+1)) ∈ S
  · simp only [hroot,decide_true,baseCost] at hb
    obtain ⟨l,hl, hcc⟩ := hb
    let π : Fin m → Fin (n+1+1) := Fin.addCases (fun i => i.castSucc.castSucc)
      (Fin.addCases (fun v : Fin (k+1) => if v = 0 then (Fin.last n).castSucc else Fin.last (n+1))
        (fun _ => Fin.last (n+1)))
    refine Or.inr ⟨S,b,hS,hroot,?_,by omega⟩
    have hrel := relabel_size π _ b hcc
    simpa [π,H,Y,eA,Function.comp_def,hl] using hrel
  · simp only [hroot,decide_false,baseCost] at hb
    obtain ⟨c,hcc,rfl⟩ := hb
    let π : Fin m → Fin (n+1) := Fin.addCases (fun i => i.castSucc) (fun _ => Fin.last n)
    refine Or.inl ⟨S,c,hS,hroot,?_,by omega⟩
    simpa [π,H,Y,eA,Function.comp_def] using relabel_size π _ c hcc

end ForestLower

namespace Independent

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  induction gs₁ generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, wiresFrom_cons, ih]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

private lemma getD_snoc_lt {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_snoc_eq {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i = l.length) :
    (l ++ [x]).getD i d = x := by
  subst hi
  simp [List.getD]

private lemma getD_snoc_ne {α : Type*} (l : List α) (x d : α) (i : ℕ) (hi : i ≠ l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  by_cases hlt : i < l.length
  · exact getD_snoc_lt l x d i hlt
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by simp; omega)]
    exact getD_snoc_lt _ _ _ _ hi

private def OkGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def NOkGate (g : Gate) : Prop :=
  OkGate g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

private lemma normGate_nok (g : Gate) (h : OkGate g) : NOkGate (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this
    exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this
    exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩
    · simp [normGate]
    · simp [normGate]

private lemma wiresFrom_norm (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, wiresFrom_cons, wiresFrom_cons, normGate_eval, ih]

private def statVal (w : List Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

private def statValid (m : ℕ) : Bool ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

private def simpNot (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

private def simpAnd (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simpOr (m : ℕ) : List (Bool ⊕ ℕ) → Option Gate × (Bool ⊕ ℕ)
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

private def simplifyGate (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    Option Gate × (Bool ⊕ ℕ) :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

private lemma simplifyGate_ok (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ)) :
    ∀ g ∈ (simplifyGate op m ins).1, OkGate g := by
  intro g hg
  cases op <;> simp only [simplifyGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg; simp [OkGate]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg
    subst hg; simp [OkGate]
  · simp at hg
  · simp at hg

private lemma simplifyGate_none_of_const (op : GateOp) (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplifyGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplifyGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplifyGate, simpNot]

private lemma simplifyGate_and_false (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hlen : ins.length ≤ 2) (hf : Sum.inl false ∈ ins) :
    simplifyGate GateOp.and m ins = (none, Sum.inl false) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at hf
  · cases a <;> simp_all [simplifyGate, simpAnd]
  · cases a with
    | inl c =>
      cases b with
      | inl d => cases c <;> cases d <;> simp_all [simplifyGate, simpAnd]
      | inr j => cases c <;> simp_all [simplifyGate, simpAnd]
    | inr i =>
      cases b with
      | inl d => cases d <;> simp_all [simplifyGate, simpAnd]
      | inr j => simp at hf
  · simp at hlen

private lemma simplifyGate_or_true (m : ℕ) (ins : List (Bool ⊕ ℕ))
    (hlen : ins.length ≤ 2) (ht : Sum.inl true ∈ ins) :
    simplifyGate GateOp.or m ins = (none, Sum.inl true) := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at ht
  · cases a <;> simp_all [simplifyGate, simpOr]
  · cases a with
    | inl c =>
      cases b with
      | inl d => cases c <;> cases d <;> simp_all [simplifyGate, simpOr]
      | inr j => cases c <;> simp_all [simplifyGate, simpOr]
    | inr i =>
      cases b with
      | inl d => cases d <;> simp_all [simplifyGate, simpOr]
      | inr j => simp at ht
  · simp at hlen

private lemma simplifyGate_not_const (m : ℕ) (c : Bool) :
    simplifyGate GateOp.not m [Sum.inl c] = (none, Sum.inl (!c)) := rfl

private lemma simplifyGate_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Bool ⊕ ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplifyGate op w.length ins).1.toList.length)
      (simplifyGate op w.length ins).2 ∧
    statVal (wiresFrom (simplifyGate op w.length ins).1.toList w)
      (simplifyGate op w.length ins).2 = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a with
      | inl c =>
        cases b with
        | inl d => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval]
        | inr j => cases c <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      | inr i =>
        cases b with
        | inl d => cases d <;> simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        | inr j => simp_all [simplifyGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplifyGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplifyGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

private def elimStep (m : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  let r := simplifyGate g.op (m + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

private def elimPass (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    List (Bool ⊕ ℕ) × List Gate :=
  gs.foldl (elimStep m) acc

private lemma elimPass_nil (m : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m [] acc = acc := rfl

private lemma elimPass_cons (m : ℕ) (g : Gate) (gs : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m (g :: gs) acc = elimPass m gs (elimStep m acc g) := rfl

private lemma elimPass_append (m : ℕ) (gs₁ gs₂ : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) :
    elimPass m (gs₁ ++ gs₂) acc = elimPass m gs₂ (elimPass m gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, elimPass_cons, ih]

private lemma elimPass_fst_len (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (elimPass m gs acc).1.length = acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elimPass]
  | cons g gs ih =>
    rw [elimPass_cons, ih]
    simp [elimStep]
    omega

private lemma elimPass_getD_lt (m k : ℕ) (d : Bool ⊕ ℕ) (gs : List Gate)
    (acc : List (Bool ⊕ ℕ) × List Gate) (hk : k < acc.1.length) :
    (elimPass m gs acc).1.getD k d = acc.1.getD k d := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    rw [elimPass_cons, ih _ (by simp [elimStep]; omega)]
    exact getD_snoc_lt _ _ _ _ hk

private lemma toList_opt_len_le {α : Type*} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

private lemma elimPass_ok (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (h : ∀ g ∈ acc.2, OkGate g) : ∀ g ∈ (elimPass m gs acc).2, OkGate g := by
  induction gs generalizing acc with
  | nil => exact h
  | cons g gs ih =>
    rw [elimPass_cons]
    apply ih
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplifyGate_ok _ _ _ g' (by simpa using h1)

private lemma elimPass_len (m : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (elimPass m gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elimPass]
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    have h1 := ih (elimStep m acc g)
    have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    omega

private lemma elimPass_len_lt (m k : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, NOkGate g) (hk : k < acc.1.length)
    (hc : ∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c)
    (hex : ∃ g ∈ gs, k ∈ g.inputs) :
    (elimPass m gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => obtain ⟨g, hg, _⟩ := hex; simp at hg
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplifyGate_none_of_const
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep m acc g).2.length = acc.2.length := by
        simp only [elimStep, hnone, Option.toList_none, List.append_nil]
      have := elimPass_len m gs (elimStep m acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          exact ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩)
        hex'
      have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private lemma elimPass_len_two (m k : ℕ) (gs : List Gate) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, NOkGate g) (hk : k < acc.1.length)
    (hc : ∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c)
    (htwo : 2 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length) :
    (elimPass m gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp at htwo
  | cons g gs ih =>
    rw [elimPass_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplifyGate_none_of_const
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep m acc g).2.length = acc.2.length := by
        simp only [elimStep, hnone, Option.toList_none, List.append_nil]
      have hfilt : 1 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length := by
        simp [hkg] at htwo
        omega
      have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        have hne : gs.filter (fun g => decide (k ∈ g.inputs)) ≠ [] := by
          intro hnil; rw [hnil] at hfilt; simp at hfilt
        obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter] at hg'
        exact ⟨g', hg'.1, of_decide_eq_true hg'.2⟩
      have h1 := elimPass_len_lt m k gs (elimStep m acc g)
        (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩
        hex'
      omega
    · have htwo' : 2 ≤ (gs.filter (fun g => decide (k ∈ g.inputs))).length := by
        simpa [hkg] using htwo
      have h1 := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          exact ⟨c, by simp only [elimStep]; rw [getD_snoc_lt _ _ _ _ hk]; exact hc⟩)
        htwo'
      have h2 : (elimStep m acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_opt_len_le (simplifyGate g.op (m + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private def ElimInv (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) : Prop :=
  w_in.length = m ∧
  acc.1.length = w_old.length ∧
  ∀ i : ℕ,
    statValid (m + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 w_in) (acc.1.getD i (Sum.inl false)) = w_old.getD i false

private lemma elimInv_step (m : ℕ) (w_in w_old : List Bool)
    (acc : List (Bool ⊕ ℕ) × List Gate) (g : Gate) (hok : OkGate g)
    (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (w_old ++ [g.op.eval (g.inputs.map fun i => w_old.getD i false)])
      (elimStep m acc g) := by
  obtain ⟨hwin, hlen, hi⟩ := hinv
  set w_new := wiresFrom acc.2 w_in with hw_new
  have hw_len : w_new.length = m + acc.2.length := by
    rw [hw_new, wiresFrom_length, hwin]
  set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
  have hins_len : ins.length ≤ 2 := by simp [hins]; exact hok.2
  have hins_val : ∀ s ∈ ins, statValid w_new.length s := by
    intro s hs
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hs
    rw [hw_len]
    exact (hi idx).1
  have hsound := simplifyGate_sound g.op hok.1 w_new ins hins_len hins_val
  rw [hw_len] at hsound
  refine ⟨hwin, by simp [elimStep, hlen], ?_⟩
  intro i
  simp only [elimStep]
  by_cases hieq : i = acc.1.length
  · rw [getD_snoc_eq _ _ _ _ hieq, getD_snoc_eq _ _ _ _ (by omega)]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      exact hsound.1
    · rw [wiresFrom_append, ← hw_new, hsound.2]
      congr 1
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro idx _
      exact (hi idx).2
  · rw [getD_snoc_ne _ _ _ _ hieq, getD_snoc_ne _ _ _ _ (by omega)]
    have ⟨hv, hval⟩ := hi i
    refine ⟨?_, ?_⟩
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c => trivial
      | inr j =>
        rw [hst] at hv
        simp only [statValid, List.length_append] at hv ⊢
        omega
    · cases hst : acc.1.getD i (Sum.inl false) with
      | inl c =>
        rw [hst] at hval
        exact hval
      | inr j =>
        rw [hst] at hv hval
        simp only [statValid] at hv
        simp only [statVal] at hval ⊢
        rw [wiresFrom_append, ← hw_new, wiresFrom_getD_lt _ _ _ (by omega)]
        exact hval

private lemma elimInv_pass (m : ℕ) (w_in : List Bool) (gs : List Gate)
    (w_old : List Bool) (acc : List (Bool ⊕ ℕ) × List Gate)
    (hok : ∀ g ∈ gs, OkGate g) (hinv : ElimInv m w_in w_old acc) :
    ElimInv m w_in (wiresFrom gs w_old) (elimPass m gs acc) := by
  induction gs generalizing w_old acc with
  | nil => exact hinv
  | cons g gs ih =>
    rw [wiresFrom_cons, elimPass_cons]
    exact ih _ _ (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (elimInv_step m w_in w_old acc g (hok g List.mem_cons_self) hinv)

private lemma wiresFrom_agree (gs : List Gate) (B : Set ℕ) (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length) (hB : ∀ b ∈ B, b < w₁.length)
    (hagree : ∀ i ∉ B, w₁.getD i false = w₂.getD i false)
    (hread : ∀ g ∈ gs, ∀ i ∈ g.inputs, i ∉ B) :
    (wiresFrom gs w₁).length = (wiresFrom gs w₂).length ∧
    ∀ i ∉ B, (wiresFrom gs w₁).getD i false = (wiresFrom gs w₂).getD i false := by
  induction gs generalizing w₁ w₂ with
  | nil => exact ⟨hlen, hagree⟩
  | cons g gs ih =>
    rw [wiresFrom_cons, wiresFrom_cons]
    have hmap : (g.inputs.map fun i => w₁.getD i false) =
        (g.inputs.map fun i => w₂.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact hagree i (hread g List.mem_cons_self i hi)
    rw [hmap]
    apply ih
    · simp [hlen]
    · intro b hb; simp; have := hB b hb; omega
    · intro i hi
      by_cases hlt : i < w₁.length
      · rw [getD_snoc_lt _ _ _ _ hlt, getD_snoc_lt _ _ _ _ (by omega)]
        exact hagree i hi
      · by_cases heq : i = w₁.length
        · rw [getD_snoc_eq _ _ _ _ heq, getD_snoc_eq _ _ _ _ (by omega)]
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)]
    · intro g' hg'
      exact hread g' (List.mem_cons_of_mem _ hg')

private lemma ofFn_getD_lt {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_ofFn]

private lemma hardwire_prefix_nonconst {n k s : ℕ}
    {F : (Fin (n + k) → Bool) → Bool} {g : (Fin k → Bool) → Bool}
    (hC : HasCircuitSize (n + k) F s)
    (hFg : ∀ x : Fin (n + k) → Bool, F x = g (fun j : Fin k => x (Fin.natAdd n j)))
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y') :
    HasCircuitSize k g s := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  set init : List (Bool ⊕ ℕ) :=
    List.replicate n (Sum.inl false) ++ List.ofFn (fun j : Fin k => Sum.inr (j : ℕ)) with hinit
  set acc := elimPass k gs (init, []) with hacc
  have hinv : ∀ y : Fin k → Bool,
      ElimInv k (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.append (fun _ : Fin n => false) y : Fin (n + k) → Bool)))
        acc := by
    intro y
    apply elimInv_pass k (List.ofFn y) gs _ (init, []) (fun g hg => (hnok g hg).1)
    refine ⟨by simp, by simp [hinit], ?_⟩
    intro i
    by_cases h1 : i < n
    · have hi' : i < n + k := by omega
      have hget : init.getD i (Sum.inl false) = Sum.inl false := by
        rw [hinit, List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left (by simp; exact h1)]
        simp
      rw [hget]
      refine ⟨trivial, ?_⟩
      simp only [statVal]
      rw [ofFn_getD_lt _ _ _ hi']
      have hcast : (⟨i, hi'⟩ : Fin (n + k)) = Fin.castAdd k ⟨i, h1⟩ := rfl
      rw [hcast, Fin.append_left]
    · by_cases h2 : i < n + k
      · have hsub : i - n < k := by omega
        have hget : init.getD i (Sum.inl false) = Sum.inr (i - n) := by
          rw [hinit, List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp [List.getElem_ofFn]
        rw [hget]
        refine ⟨by simp [statValid]; exact hsub, ?_⟩
        simp only [statVal, wiresFrom_nil]
        rw [ofFn_getD_lt _ _ _ hsub, ofFn_getD_lt _ _ _ h2]
        have hnat : (⟨i, h2⟩ : Fin (n + k)) = Fin.natAdd n ⟨i - n, hsub⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hnat, Fin.append_right]
      · rw [List.getD_eq_default _ _ (by simp [hinit]; omega),
            List.getD_eq_default _ _ (by simp; omega)]
        exact ⟨trivial, rfl⟩
  have hval : ∀ y : Fin k → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = g y := by
    intro y
    rw [((hinv y).2.2 C.output).2, hgs, wiresFrom_norm]
    have h1 := hev (Fin.append (fun _ : Fin n => false) y)
    have h2 := hFg (Fin.append (fun _ : Fin n => false) y)
    have heq : (fun j : Fin k => (Fin.append (fun _ : Fin n => false) y : Fin (n + k) → Bool)
        (Fin.natAdd n j)) = y := by
      funext j; exact Fin.append_right _ _ j
    rw [heq] at h2
    exact h1.trans h2
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    obtain ⟨y, y', hne⟩ := hg_nc
    have hy := hval y; have hy' := hval y'
    rw [hst] at hy hy'
    exact absurd (hy.symm.trans hy') hne
  | inr j =>
    refine ⟨⟨acc.2, j⟩, elimPass_ok k gs _ (by simp), ?_, ?_⟩
    · show acc.2.length ≤ s
      have := elimPass_len k gs (init, [])
      rw [← hacc] at this
      have hlen : gs.length = C.gates.length := by simp [hgs]
      have hsz' : C.gates.length ≤ s := hsz
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

private def initVar (m : ℕ) (v : Fin m) (b : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn fun i : Fin m => if i = v then Sum.inl b else Sum.inr (i : ℕ)

private lemma elimInv_initVar (m : ℕ) (v : Fin m) (b : Bool) (x : Fin m → Bool) :
    ElimInv m (List.ofFn x) (List.ofFn (Function.update x v b)) (initVar m v b, []) := by
  refine ⟨by simp, by simp [initVar], ?_⟩
  intro i
  by_cases hi : i < m
  · have hget : (initVar m v b).getD i (Sum.inl false) =
        if (⟨i, hi⟩ : Fin m) = v then Sum.inl b else Sum.inr i := by
      rw [initVar, ofFn_getD_lt _ _ _ hi]
    rw [hget]
    by_cases heq : (⟨i, hi⟩ : Fin m) = v
    · simp only [heq, ↓reduceIte, statValid, statVal]
      rw [ofFn_getD_lt _ _ _ hi, heq, Function.update_self]
      exact ⟨trivial, rfl⟩
    · simp only [heq, ↓reduceIte, statValid, statVal, wiresFrom_nil]
      refine ⟨by omega, ?_⟩
      rw [ofFn_getD_lt _ _ _ hi, ofFn_getD_lt _ _ _ hi, Function.update_of_ne heq]
  · rw [List.getD_eq_default _ _ (by simp [initVar]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

private lemma elim_one_var {m s : ℕ} {F : (Fin m → Bool) → Bool} (v : Fin m) (b : Bool)
    (hC : HasCircuitSize m F s)
    (hdep : ∃ x : Fin m → Bool, F (Function.update x v false) ≠ F (Function.update x v true))
    (hnc : ∃ x x' : Fin m → Bool, F (Function.update x v b) ≠ F (Function.update x' v b)) :
    1 ≤ s ∧ HasCircuitSize m (fun x => F (Function.update x v b)) (s - 1) := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  have hout_ne : C.output ≠ (v : ℕ) := by
    intro heq
    obtain ⟨x, x', hne⟩ := hnc
    have h1 := hev (Function.update x v b)
    have h2 := hev (Function.update x' v b)
    have hw1 : (C.wires (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have hw2 : (C.wires (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b := by
      show (wiresFrom C.gates (List.ofFn (Function.update x' v b))).getD (v : ℕ) false = b
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have e1 : F (Function.update x v b) = b := by
      rw [← h1]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw1
    have e2 : F (Function.update x' v b) = b := by
      rw [← h2]; show (C.wires _).getD C.output false = b; rw [heq]; exact hw2
    exact hne (e1.trans e2.symm)
  have hex : ∃ g ∈ gs, (v : ℕ) ∈ g.inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, (v : ℕ) ∉ g.inputs := fun g hg hv => hno ⟨g, hg, hv⟩
    obtain ⟨x, hne⟩ := hdep
    have hag := wiresFrom_agree gs {(v : ℕ)}
      (List.ofFn (Function.update x v false))
      (List.ofFn (Function.update x v true))
      (by simp)
      (by intro u hu; simp at hu; subst hu; simp)
      (by
        intro i hi
        simp at hi
        by_cases hlt : i < m
        · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
            intro h; apply hi; exact congrArg Fin.val h
          rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
              Function.update_of_ne hne', Function.update_of_ne hne']
        · rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)])
      (by
        intro g hg i hi hmem
        simp at hmem
        subst hmem
        exact hno' g hg hi)
    have hco : C.output ∉ ({(v : ℕ)} : Set ℕ) := by simpa using hout_ne
    have hEq := hag.2 C.output hco
    rw [hgs, wiresFrom_norm, wiresFrom_norm] at hEq
    exact hne ((hev _).symm.trans (hEq.trans (hev _)))
  set acc := elimPass m gs (initVar m v b, []) with hacc
  have hlen : acc.2.length + 1 ≤ gs.length := by
    have := elimPass_len_lt m (v : ℕ) gs (initVar m v b, []) hnok
      (by simp [initVar])
      ⟨b, by rw [initVar, ofFn_getD_lt _ _ _ v.isLt]; simp⟩
      hex
    rw [← hacc] at this
    simpa using this
  have hgs_len : gs.length = C.gates.length := by simp [hgs]
  have hsz' : C.gates.length ≤ s := hsz
  have hval : ∀ x : Fin m → Bool,
      statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
        F (Function.update x v b) := by
    intro x
    have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v b, [])
      (fun g hg => (hnok g hg).1) (elimInv_initVar m v b x)
    rw [← hacc] at hinv
    rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
    exact hev (Function.update x v b)
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    obtain ⟨x, x', hne⟩ := hnc
    have hx := hval x; have hx' := hval x'
    rw [hst] at hx hx'
    exact absurd (hx.symm.trans hx') hne
  | inr j =>
    refine ⟨by omega, ⟨acc.2, j⟩, elimPass_ok m gs _ (by simp), ?_, ?_⟩
    · show acc.2.length ≤ s - 1
      omega
    · intro x
      have := hval x
      rw [hst] at this
      exact this

private lemma list_split_unique_filter {α : Type*} (p : α → Bool) (l : List α)
    (h : (l.filter p).length = 1) :
    ∃ l₁ a l₂, l = l₁ ++ [a] ++ l₂ ∧ p a = true ∧
      (∀ x ∈ l₁, p x = false) ∧ (∀ x ∈ l₂, p x = false) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      have h0 : (xs.filter p).length = 0 := by
        simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons] at h
        omega
      have hnil : xs.filter p = [] := List.eq_nil_of_length_eq_zero h0
      refine ⟨[], x, xs, rfl, hpx, by simp, ?_⟩
      intro y hy
      by_contra hpy
      have hpyt : p y = true := by cases hp : p y <;> simp_all
      have : y ∈ xs.filter p := List.mem_filter.2 ⟨hy, hpyt⟩
      rw [hnil] at this
      simp at this
    | false =>
      have h1 : (xs.filter p).length = 1 := by
        simpa [hpx] using h
      obtain ⟨l₁, a, l₂, rfl, hpa, hl₁, hl₂⟩ := ih h1
      refine ⟨x :: l₁, a, l₂, by simp, hpa, ?_, hl₂⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hpx
      · exact hl₁ y hy'

private lemma elim_two_var {m s : ℕ} {F : (Fin m → Bool) → Bool} (v : Fin m)
    (hC : HasCircuitSize m F s)
    (hdep : ∃ x : Fin m → Bool, F (Function.update x v false) ≠ F (Function.update x v true))
    (hnc0 : ∃ x x' : Fin m → Bool,
      F (Function.update x v false) ≠ F (Function.update x' v false))
    (hnc1 : ∃ x x' : Fin m → Bool,
      F (Function.update x v true) ≠ F (Function.update x' v true)) :
    2 ≤ s ∧ (HasCircuitSize m (fun x => F (Function.update x v false)) (s - 2) ∨
      HasCircuitSize m (fun x => F (Function.update x v true)) (s - 2)) := by
  obtain ⟨C, hok, hsz, hev⟩ := hC
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hok g0 hg0)
  have hgs_len : gs.length = C.gates.length := by simp [hgs]
  have hsz' : C.gates.length ≤ s := hsz
  have hout_ne : C.output ≠ (v : ℕ) := by
    intro heq
    obtain ⟨x, x', hne⟩ := hnc0
    have h1 := hev (Function.update x v false)
    have h2 := hev (Function.update x' v false)
    have hw1 : (C.wires (List.ofFn (Function.update x v false))).getD (v : ℕ) false = false := by
      show (wiresFrom C.gates (List.ofFn (Function.update x v false))).getD (v : ℕ) false = false
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have hw2 : (C.wires (List.ofFn (Function.update x' v false))).getD (v : ℕ) false = false := by
      show (wiresFrom C.gates (List.ofFn (Function.update x' v false))).getD (v : ℕ) false = false
      rw [wiresFrom_getD_lt _ _ _ (by simp), ofFn_getD_lt _ _ _ v.isLt]
      simp
    have e1 : F (Function.update x v false) = false := by
      rw [← h1]; show (C.wires _).getD C.output false = false; rw [heq]; exact hw1
    have e2 : F (Function.update x' v false) = false := by
      rw [← h2]; show (C.wires _).getD C.output false = false; rw [heq]; exact hw2
    exact hne (e1.trans e2.symm)
  set cnt := (gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs))).length with hcnt
  by_cases hge2 : 2 ≤ cnt
  · set acc := elimPass m gs (initVar m v false, []) with hacc
    have hlen : acc.2.length + 2 ≤ gs.length := by
      have := elimPass_len_two m (v : ℕ) gs (initVar m v false, []) hnok
        (by simp [initVar])
        ⟨false, by rw [initVar, ofFn_getD_lt _ _ _ v.isLt]; simp⟩
        (by rw [← hcnt]; exact hge2)
      rw [← hacc] at this
      simpa using this
    have hval : ∀ x : Fin m → Bool,
        statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
          F (Function.update x v false) := by
      intro x
      have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v false, [])
        (fun g hg => (hnok g hg).1) (elimInv_initVar m v false x)
      rw [← hacc] at hinv
      rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
      exact hev (Function.update x v false)
    cases hst : acc.1.getD C.output (Sum.inl false) with
    | inl c =>
      obtain ⟨x, x', hne⟩ := hnc0
      have hx := hval x; have hx' := hval x'
      rw [hst] at hx hx'
      exact absurd (hx.symm.trans hx') hne
    | inr j =>
      refine ⟨by omega, Or.inl ⟨⟨acc.2, j⟩, elimPass_ok m gs _ (by simp), ?_, ?_⟩⟩
      · show acc.2.length ≤ s - 2; omega
      · intro x; have := hval x; rw [hst] at this; exact this
  · by_cases hzero : cnt = 0
    · exfalso
      have hnil : gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs)) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hcnt]; exact hzero)
      obtain ⟨x, hne⟩ := hdep
      have hag := wiresFrom_agree gs {(v : ℕ)}
        (List.ofFn (Function.update x v false))
        (List.ofFn (Function.update x v true))
        (by simp)
        (by intro u hu; simp at hu; subst hu; simp)
        (by
          intro i hi; simp at hi
          by_cases hlt : i < m
          · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
              intro h; apply hi; exact congrArg Fin.val h
            rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
                Function.update_of_ne hne', Function.update_of_ne hne']
          · rw [List.getD_eq_default _ _ (by simp; omega),
                List.getD_eq_default _ _ (by simp; omega)])
        (by
          intro g hg i hi hmem
          simp at hmem; subst hmem
          have : g ∈ gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs)) :=
            List.mem_filter.2 ⟨hg, decide_eq_true hi⟩
          rw [hnil] at this; simp at this)
      have hEq := hag.2 C.output (by simpa using hout_ne)
      rw [hgs, wiresFrom_norm, wiresFrom_norm] at hEq
      exact hne ((hev _).symm.trans (hEq.trans (hev _)))
    · have hone : (gs.filter (fun g => decide ((v : ℕ) ∈ g.inputs))).length = 1 := by
        rw [← hcnt]; omega
      have hsp := list_split_unique_filter (fun g => decide ((v : ℕ) ∈ g.inputs)) gs hone
      rcases hsp with ⟨gs₁, g₁, gs₂, hsplit, hg₁in, hgs₁no, hgs₂no⟩
      have hv_in : (v : ℕ) ∈ g₁.inputs := of_decide_eq_true hg₁in
      have hnok₁ : NOkGate g₁ := hnok g₁ (by rw [hsplit]; simp)
      set b : Bool := match g₁.op with | GateOp.or => true | _ => false with hb
      have hncb : ∃ x x' : Fin m → Bool,
          F (Function.update x v b) ≠ F (Function.update x' v b) := by
        cases hbc : b with
        | false => exact hnc0
        | true => exact hnc1
      set acc₁ := elimPass m gs₁ (initVar m v b, []) with hacc₁
      set accM := elimStep m acc₁ g₁ with haccM
      set acc := elimPass m gs₂ accM with hacc
      have hacc_eq : acc = elimPass m gs (initVar m v b, []) := by
        rw [hsplit, elimPass_append, elimPass_append, ← hacc₁, elimPass_cons, elimPass_nil, ← haccM]
      have hacc₁_len : acc₁.1.length = m + gs₁.length := by
        rw [hacc₁, elimPass_fst_len]; simp [initVar]
      have hacc₁_v : acc₁.1.getD (v : ℕ) (Sum.inl false) = Sum.inl b := by
        rw [hacc₁, elimPass_getD_lt _ _ _ _ _ (by simp [initVar])]
        rw [initVar, ofFn_getD_lt _ _ _ v.isLt]
        simp
      have hmid_props : accM.2.length = acc₁.2.length ∧
          ∃ c : Bool, accM.1.getD (m + gs₁.length) (Sum.inl false) = Sum.inl c := by
        have hmem : Sum.inl b ∈ (g₁.inputs.map fun i => acc₁.1.getD i (Sum.inl false)) :=
          List.mem_map.2 ⟨(v : ℕ), hv_in, hacc₁_v⟩
        have hres : ∃ c : Bool,
            simplifyGate g₁.op (m + acc₁.2.length)
              (g₁.inputs.map fun i => acc₁.1.getD i (Sum.inl false)) = (none, Sum.inl c) := by
          rcases hnok₁.1.1 with hop | hop | hop
          · have : g₁.op = GateOp.and := hop
            have hbf : b = false := by simp [hb, this]
            rw [this]
            rw [hbf] at hmem
            exact ⟨false, simplifyGate_and_false _ _ (by simp; exact hnok₁.1.2) hmem⟩
          · have : g₁.op = GateOp.or := hop
            have hbt : b = true := by simp [hb, this]
            rw [this]
            rw [hbt] at hmem
            exact ⟨true, simplifyGate_or_true _ _ (by simp; exact hnok₁.1.2) hmem⟩
          · have : g₁.op = GateOp.not := hop
            have hbf : b = false := by simp [hb, this]
            have hlen1 : g₁.inputs.length ≤ 1 := hnok₁.2 this
            have hsing : g₁.inputs = [(v : ℕ)] := by
              rcases hgi : g₁.inputs with _ | ⟨a, _ | ⟨d, l⟩⟩
              · rw [hgi] at hv_in; simp at hv_in
              · rw [hgi] at hv_in; simp at hv_in; subst hv_in; rfl
              · rw [hgi] at hlen1; simp at hlen1
            rw [this, hsing, List.map_singleton, hacc₁_v, hbf]
            exact ⟨true, simplifyGate_not_const _ false⟩
        obtain ⟨c, hc⟩ := hres
        refine ⟨by simp only [haccM, elimStep, hc, Option.toList_none, List.append_nil], c, ?_⟩
        simp only [haccM, elimStep, hc]
        exact getD_snoc_eq _ _ _ _ hacc₁_len.symm
      have hval : ∀ x : Fin m → Bool,
          statVal (wiresFrom acc.2 (List.ofFn x)) (acc.1.getD C.output (Sum.inl false)) =
            F (Function.update x v b) := by
        intro x
        have hinv := elimInv_pass m (List.ofFn x) gs _ (initVar m v b, [])
          (fun g hg => (hnok g hg).1) (elimInv_initVar m v b x)
        rw [← hacc_eq] at hinv
        rw [(hinv.2.2 C.output).2, hgs, wiresFrom_norm]
        exact hev (Function.update x v b)
      have hout_ne_w1 : C.output ≠ m + gs₁.length := by
        intro heq
        obtain ⟨c, hc⟩ := hmid_props.2
        have hacc_w1 : acc.1.getD C.output (Sum.inl false) = Sum.inl c := by
          rw [heq, hacc, elimPass_getD_lt _ _ _ _ _ (by simp [haccM, elimStep, hacc₁_len])]
          exact hc
        obtain ⟨x, x', hne⟩ := hncb
        have hx := hval x; have hx' := hval x'
        rw [hacc_w1] at hx hx'
        exact hne (hx.symm.trans hx')
      have hex₂ : ∃ g ∈ gs₂, m + gs₁.length ∈ g.inputs := by
        by_contra hno
        have hno' : ∀ g ∈ gs₂, m + gs₁.length ∉ g.inputs := fun g hg hw => hno ⟨g, hg, hw⟩
        obtain ⟨x, hne⟩ := hdep
        have hag₁ := wiresFrom_agree gs₁ {(v : ℕ)}
          (List.ofFn (Function.update x v false))
          (List.ofFn (Function.update x v true))
          (by simp)
          (by intro u hu; simp at hu; subst hu; simp)
          (by
            intro i hi; simp at hi
            by_cases hlt : i < m
            · have hne' : (⟨i, hlt⟩ : Fin m) ≠ v := by
                intro h; apply hi; exact congrArg Fin.val h
              rw [ofFn_getD_lt _ _ _ hlt, ofFn_getD_lt _ _ _ hlt,
                  Function.update_of_ne hne', Function.update_of_ne hne']
            · rw [List.getD_eq_default _ _ (by simp; omega),
                  List.getD_eq_default _ _ (by simp; omega)])
          (by
            intro g hg i hi hmem
            simp at hmem; subst hmem
            have := hgs₁no g hg
            simp [hi] at this)
        set w0 := wiresFrom gs₁ (List.ofFn (Function.update x v false))
        set w1 := wiresFrom gs₁ (List.ofFn (Function.update x v true))
        have hw0_len : w0.length = m + gs₁.length := by simp [w0, wiresFrom_length]
        have hw1_len : w1.length = m + gs₁.length := by simp [w1, wiresFrom_length]
        have hag₂ := wiresFrom_agree gs₂ {(v : ℕ), m + gs₁.length}
          (wiresFrom [g₁] w0) (wiresFrom [g₁] w1)
          (by simp [wiresFrom_length, hw0_len, hw1_len])
          (by
            intro u hu
            rcases hu with rfl | rfl
            · simp [wiresFrom_length, hw0_len]; omega
            · simp [wiresFrom_length, hw0_len])
          (by
            intro i hi
            have hiv : i ≠ (v : ℕ) := fun h => hi (Or.inl h)
            have hiw : i ≠ m + gs₁.length := fun h => hi (Or.inr h)
            simp only [wiresFrom_cons, wiresFrom_nil]
            rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
            exact hag₁.2 i (by simpa using hiv))
          (by
            intro g hg i hi hmem
            rcases hmem with rfl | rfl
            · have := hgs₂no g hg; simp [hi] at this
            · exact hno' g hg hi)
        have hco : C.output ∉ ({(v : ℕ), m + gs₁.length} : Set ℕ) := by
          intro h; rcases h with h | h
          · exact hout_ne h
          · exact hout_ne_w1 h
        have hEq := hag₂.2 C.output hco
        have hrew0 : wiresFrom gs₂ (wiresFrom [g₁] w0) =
            wiresFrom gs (List.ofFn (Function.update x v false)) := by
          rw [hsplit, wiresFrom_append, wiresFrom_append]
        have hrew1 : wiresFrom gs₂ (wiresFrom [g₁] w1) =
            wiresFrom gs (List.ofFn (Function.update x v true)) := by
          rw [hsplit, wiresFrom_append, wiresFrom_append]
        rw [hrew0, hrew1, hgs, wiresFrom_norm, wiresFrom_norm] at hEq
        exact hne ((hev _).symm.trans (hEq.trans (hev _)))
      have hlen₂ := elimPass_len_lt m (m + gs₁.length) gs₂ accM
        (fun g hg => hnok g (by rw [hsplit]; simp [hg]))
        (by simp [haccM, elimStep, hacc₁_len])
        hmid_props.2
        hex₂
      rw [← hacc] at hlen₂
      have hlen₁ : acc₁.2.length ≤ gs₁.length := by
        have := elimPass_len m gs₁ (initVar m v b, [])
        rw [← hacc₁] at this; simpa using this
      have hsplit_len : gs.length = gs₁.length + 1 + gs₂.length := by
        rw [hsplit]; simp; omega
      have htot : acc.2.length + 2 ≤ gs.length := by omega
      cases hst : acc.1.getD C.output (Sum.inl false) with
      | inl c =>
        obtain ⟨x, x', hne⟩ := hncb
        have hx := hval x; have hx' := hval x'
        rw [hst] at hx hx'
        exact absurd (hx.symm.trans hx') hne
      | inr j =>
        have hres : HasCircuitSize m (fun x => F (Function.update x v b)) (s - 2) := by
          refine ⟨⟨acc.2, j⟩, ?_, ?_, ?_⟩
          · rw [hacc_eq]; exact elimPass_ok m gs _ (by simp)
          · show acc.2.length ≤ s - 2; omega
          · intro x; have := hval x; rw [hst] at this; exact this
        refine ⟨by omega, ?_⟩
        cases hbc : b with
        | false => rw [hbc] at hres; exact Or.inl hres
        | true => rw [hbc] at hres; exact Or.inr hres

private lemma acyclic_leaf_cases {n : ℕ} (G : SimpleGraph (Fin n)) (hAcyc : G.IsAcyclic)
    (hEdge : ∃ u v : Fin n, G.Adj u v) :
    ∃ ℓ p : Fin n, G.Adj ℓ p ∧ (∀ w, G.Adj ℓ w → w = p) ∧
      ((∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ G.Adj ℓ' p ∧ ∀ w, G.Adj ℓ' w → w = p) ∨
       (∀ w, G.Adj p w → w = ℓ) ∨
       (∃ q : Fin n, q ≠ ℓ ∧ G.Adj p q ∧ ∀ w, G.Adj p w → w = ℓ ∨ w = q)) := by
  classical
  have hlen_lt : ∀ {u v : Fin n} (P : G.Walk u v), P.IsPath → P.length < n := by
    intro u v P hP
    have h1 : P.support.length ≤ Fintype.card (Fin n) := hP.support_nodup.length_le_card
    rw [P.length_support, Fintype.card_fin] at h1
    omega
  set S : Finset ℕ := (Finset.range n).filter
    (fun k => ∃ u v : Fin n, ∃ P : G.Walk u v, P.IsPath ∧ P.length = k) with hS
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀, v₀, hadj⟩ := hEdge
    refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, u₀, v₀,
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, rfl⟩⟩
    · have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
      exact hlen_lt _ hp
    · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  set m := S.max' hS_ne with hm
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_ge : 1 ≤ m := by
    obtain ⟨u₀, v₀, hadj⟩ := hEdge
    have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
    have h1 : 1 ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (hlen_lt _ hp), u₀, v₀, _, hp, rfl⟩
    exact Finset.le_max' S 1 h1
  have hm_max : ∀ {u v : Fin n} (P : G.Walk u v), P.IsPath → P.length ≤ m := by
    intro u v P hP
    have hmem : P.length ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (hlen_lt P hP), u, v, P, hP, rfl⟩
    exact Finset.le_max' S P.length hmem
  obtain ⟨_, ℓ, z, P, hP, hPlen⟩ := Finset.mem_filter.1 hm_mem
  cases P with
  | nil => simp at hPlen; omega
  | @cons _ p _ hlp Q =>
    have hQ : Q.IsPath := hP.of_cons
    have hℓ_not_Q : ℓ ∉ Q.support := by
      have hnd := hP.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hℓ_leaf : ∀ w, G.Adj ℓ w → w = p := by
      intro w hlw
      by_cases hw : w ∈ (SimpleGraph.Walk.cons hlp Q).support
      · simpa using hAcyc.eq_snd_of_adj_start hP hlw hw
      · exfalso
        have hP' : (SimpleGraph.Walk.cons hlw.symm (SimpleGraph.Walk.cons hlp Q)).IsPath :=
          SimpleGraph.Walk.IsPath.cons hP hw
        have hle := hm_max _ hP'
        simp only [SimpleGraph.Walk.length_cons] at hPlen hle
        omega
    have hnotQ_leaf : ∀ w, G.Adj p w → w ∉ Q.support → ∀ u, G.Adj w u → u = p := by
      intro w hpw hwQ u hwu
      by_contra hup
      by_cases huQ : u ∈ Q.support
      · set Q' := Q.takeUntil u huQ
        have hQ' : Q'.IsPath := hQ.takeUntil huQ
        have hR : (SimpleGraph.Walk.cons hpw (SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil)).IsPath := by
          refine SimpleGraph.Walk.IsPath.cons
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hwu.ne])) ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hpw.ne, Ne.symm hup⟩
        have heq := (hAcyc.subsingleton_path p u).elim ⟨Q', hQ'⟩ ⟨_, hR⟩
        have hw_in_R : w ∈ (SimpleGraph.Walk.cons hpw (SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil)).support := by
          simp
        have hw_in_Q' : w ∈ Q'.support := by
          rw [Subtype.mk.inj heq]; exact hw_in_R
        exact hwQ (SimpleGraph.Walk.support_takeUntil_subset_support Q huQ hw_in_Q')
      · have hP1 : (SimpleGraph.Walk.cons hpw.symm Q).IsPath :=
          SimpleGraph.Walk.IsPath.cons hQ hwQ
        have hu_not : u ∉ (SimpleGraph.Walk.cons hpw.symm Q).support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
          exact ⟨hwu.ne.symm, huQ⟩
        have hP2 : (SimpleGraph.Walk.cons hwu.symm (SimpleGraph.Walk.cons hpw.symm Q)).IsPath :=
          SimpleGraph.Walk.IsPath.cons hP1 hu_not
        have hle := hm_max _ hP2
        simp only [SimpleGraph.Walk.length_cons] at hPlen hle
        omega
    refine ⟨ℓ, p, hlp, hℓ_leaf, ?_⟩
    cases Q with
    | nil =>
      by_cases hother : ∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ G.Adj z ℓ'
      · obtain ⟨ℓ', hne, hadj⟩ := hother
        have hnot : ℓ' ∉ (SimpleGraph.Walk.nil : G.Walk z z).support := by
          simp [hadj.ne.symm]
        exact Or.inl ⟨ℓ', hne, hadj.symm, hnotQ_leaf ℓ' hadj hnot⟩
      · refine Or.inr (Or.inl ?_)
        intro w hpw
        by_contra hwne
        exact hother ⟨w, hwne, hpw⟩
    | @cons _ q _ hpq Q' =>
      have hq_ne_ℓ : q ≠ ℓ := by
        intro hq
        apply hℓ_not_Q
        rw [← hq]
        simp
      by_cases hother : ∃ ℓ' : Fin n, ℓ' ≠ ℓ ∧ ℓ' ≠ q ∧ G.Adj p ℓ'
      · obtain ⟨ℓ', hne1, hne2, hadj⟩ := hother
        have hnot : ℓ' ∉ (SimpleGraph.Walk.cons hpq Q').support := by
          intro hmem
          exact hne2 (by simpa using hAcyc.eq_snd_of_adj_start hQ hadj hmem)
        exact Or.inl ⟨ℓ', hne1, hadj.symm, hnotQ_leaf ℓ' hadj hnot⟩
      · refine Or.inr (Or.inr ⟨q, hq_ne_ℓ, hpq, ?_⟩)
        intro w hpw
        by_contra hnot
        exact hother ⟨w, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h), hpw⟩

private def IsVC {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S

private def HasMinVC {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  (∃ S : Finset (Fin n), IsVC G S ∧ S.card = t) ∧
  (∀ S : Finset (Fin n), IsVC G S → t ≤ S.card)

private lemma hasMinVC_exists {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ t : ℕ, HasMinVC G t := by
  classical
  have hex : ∃ k : ℕ, ∃ S : Finset (Fin n), IsVC G S ∧ S.card = k :=
    ⟨(Finset.univ : Finset (Fin n)).card, Finset.univ, fun u _ _ => Or.inl (Finset.mem_univ u), rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro S hS
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

private lemma hasMinVC_empty {n t : ℕ} (G : SimpleGraph (Fin n))
    (hempty : ∀ u v : Fin n, ¬ G.Adj u v) (hvc : HasMinVC G t) : t = 0 := by
  have hle : t ≤ (∅ : Finset (Fin n)).card := hvc.2 ∅ (fun u v h => absurd h (hempty u v))
  simpa using hle

private def deleteVertexEdges {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ p ∧ v ≠ p
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private lemma deleteVertexEdges_le {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n) :
    deleteVertexEdges G p ≤ G :=
  fun _ _ h => h.1

private lemma hasMinVC_deleteEdge {n t t₁ : ℕ} (G : SimpleGraph (Fin n)) (ℓ p : Fin n)
    (hvc : HasMinVC G t) (hvc₁ : HasMinVC (G.deleteEdges {s(ℓ, p)}) t₁) :
    t₁ ≤ t ∧ t ≤ t₁ + 1 := by
  obtain ⟨⟨S, hS, hSc⟩, hmin⟩ := hvc
  obtain ⟨⟨S₁, hS₁, hS₁c⟩, hmin₁⟩ := hvc₁
  constructor
  · have hS_sub : IsVC (G.deleteEdges {s(ℓ, p)}) S := fun u v h => hS u v h.1
    rw [← hSc]; exact hmin₁ S hS_sub
  · have hcov : IsVC G (insert p S₁) := by
      intro u v huv
      by_cases hmem : s(u, v) = s(ℓ, p)
      · rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
        · exact Or.inr (hvp ▸ Finset.mem_insert_self p S₁)
        · exact Or.inl (hup ▸ Finset.mem_insert_self p S₁)
      · have hadj : (G.deleteEdges {s(ℓ, p)}).Adj u v :=
          SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩
        rcases hS₁ u v hadj with hu | hv
        · exact Or.inl (Finset.mem_insert_of_mem hu)
        · exact Or.inr (Finset.mem_insert_of_mem hv)
    have hle := hmin (insert p S₁) hcov
    have hcard : (insert p S₁).card ≤ S₁.card + 1 := Finset.card_insert_le p S₁
    omega

private lemma hasMinVC_deleteLeafEdge_eq {n t t₁ : ℕ} (G : SimpleGraph (Fin n)) (ℓ ℓ' p : Fin n)
    (hℓ'ne : ℓ' ≠ ℓ) (hℓ'p : G.Adj ℓ' p) (hℓ'leaf : ∀ w, G.Adj ℓ' w → w = p)
    (hvc : HasMinVC G t) (hvc₁ : HasMinVC (G.deleteEdges {s(ℓ, p)}) t₁) :
    t₁ = t := by
  have hle : t₁ ≤ t := (hasMinVC_deleteEdge G ℓ p hvc hvc₁).1
  obtain ⟨⟨S₁, hS₁, hS₁c⟩, _⟩ := hvc₁
  have hge : t ≤ t₁ := by
    by_cases hp : p ∈ S₁
    · have hcov : IsVC G S₁ := by
        intro u v huv
        by_cases hmem : s(u, v) = s(ℓ, p)
        · rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
          · exact Or.inr (hvp ▸ hp)
          · exact Or.inl (hup ▸ hp)
        · exact hS₁ u v (SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩)
      rw [← hS₁c]; exact hvc.2 S₁ hcov
    · have hℓ'in : ℓ' ∈ S₁ := by
        have hne_edge : s(ℓ', p) ≠ s(ℓ, p) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hℓ'ne h1
          · exact hℓ'p.ne h1
        have hadj : (G.deleteEdges {s(ℓ, p)}).Adj ℓ' p :=
          SimpleGraph.deleteEdges_adj.2 ⟨hℓ'p, by simpa using hne_edge⟩
        rcases hS₁ ℓ' p hadj with h | h
        · exact h
        · exact absurd h hp
      set S' := insert p (S₁.erase ℓ')
      have hcov : IsVC G S' := by
        intro u v huv
        by_cases hmem : s(u, v) = s(ℓ, p)
        · rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨_, hvp⟩ | ⟨hup, _⟩
          · exact Or.inr (hvp ▸ Finset.mem_insert_self p _)
          · exact Or.inl (hup ▸ Finset.mem_insert_self p _)
        · rcases hS₁ u v (SimpleGraph.deleteEdges_adj.2 ⟨huv, by simpa using hmem⟩) with hu | hv
          · by_cases huℓ : u = ℓ'
            · subst huℓ
              have hv_eq : v = p := hℓ'leaf v huv
              exact Or.inr (hv_eq ▸ Finset.mem_insert_self p _)
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huℓ, hu⟩))
          · by_cases hvℓ : v = ℓ'
            · subst hvℓ
              have hu_eq : u = p := hℓ'leaf u huv.symm
              exact Or.inl (hu_eq ▸ Finset.mem_insert_self p _)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvℓ, hv⟩))
      have hcard : S'.card = S₁.card := by
        have hp_not : p ∉ S₁.erase ℓ' := fun h => hp (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hp_not, Finset.card_erase_of_mem hℓ'in]
        have hpos : 1 ≤ S₁.card := Finset.one_le_card.2 ⟨ℓ', hℓ'in⟩
        omega
      have := hvc.2 S' hcov
      omega
  omega

private lemma hasMinVC_deleteVertex {n t t' : ℕ} (G : SimpleGraph (Fin n)) (ℓ p : Fin n)
    (hlp : G.Adj ℓ p) (hleaf : ∀ w, G.Adj ℓ w → w = p)
    (hvc : HasMinVC G t) (hvc' : HasMinVC (deleteVertexEdges G p) t') :
    t' + 1 = t := by
  obtain ⟨⟨S, hS, hSc⟩, hmin⟩ := hvc
  obtain ⟨⟨S', hS', hS'c⟩, hmin'⟩ := hvc'
  have hle : t ≤ t' + 1 := by
    have hcov : IsVC G (insert p S') := by
      intro u v huv
      by_cases hup : u = p
      · exact Or.inl (hup ▸ Finset.mem_insert_self p S')
      · by_cases hvp : v = p
        · exact Or.inr (hvp ▸ Finset.mem_insert_self p S')
        · rcases hS' u v ⟨huv, hup, hvp⟩ with hu | hv
          · exact Or.inl (Finset.mem_insert_of_mem hu)
          · exact Or.inr (Finset.mem_insert_of_mem hv)
    have := hmin (insert p S') hcov
    have := Finset.card_insert_le p S'
    omega
  have hge : t' + 1 ≤ t := by
    by_cases hp : p ∈ S
    · have hcov : IsVC (deleteVertexEdges G p) (S.erase p) := by
        intro u v huv
        rcases hS u v huv.1 with hu | hv
        · exact Or.inl (Finset.mem_erase.2 ⟨huv.2.1, hu⟩)
        · exact Or.inr (Finset.mem_erase.2 ⟨huv.2.2, hv⟩)
      have h1 := hmin' (S.erase p) hcov
      have h2 := Finset.card_erase_of_mem hp
      have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨p, hp⟩
      omega
    · have hℓ : ℓ ∈ S := by
        rcases hS ℓ p hlp with h | h
        · exact h
        · exact absurd h hp
      have hcov : IsVC (deleteVertexEdges G p) (S.erase ℓ) := by
        intro u v huv
        rcases hS u v huv.1 with hu | hv
        · have huℓ : u ≠ ℓ := by
            intro h; subst h; exact huv.2.2 (hleaf v huv.1)
          exact Or.inl (Finset.mem_erase.2 ⟨huℓ, hu⟩)
        · have hvℓ : v ≠ ℓ := by
            intro h; subst h; exact huv.2.1 (hleaf u huv.1.symm)
          exact Or.inr (Finset.mem_erase.2 ⟨hvℓ, hv⟩)
      have h1 := hmin' (S.erase ℓ) hcov
      have h2 := Finset.card_erase_of_mem hℓ
      have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨ℓ, hℓ⟩
      omega
  omega

private lemma edgeFinset_card_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℓ p : Fin n) (hlp : G.Adj ℓ p) [DecidableRel (G.deleteEdges {s(ℓ, p)}).Adj] :
    (G.deleteEdges {s(ℓ, p)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (G.deleteEdges {s(ℓ, p)}).edgeFinset = G.edgeFinset.erase s(ℓ, p) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  rw [heq]
  have hmem : s(ℓ, p) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hpos : 1 ≤ G.edgeFinset.card := Finset.one_le_card.2 ⟨s(ℓ, p), hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

private lemma edgeFinset_card_deleteVertex_deg1 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ p : Fin n) (hlp : G.Adj ℓ p)
    (hpdeg : ∀ w, G.Adj p w → w = ℓ) [DecidableRel (deleteVertexEdges G p).Adj] :
    (deleteVertexEdges G p).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (deleteVertexEdges G p).edgeFinset = G.edgeFinset.erase s(ℓ, p) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      dsimp only [deleteVertexEdges]
      constructor
      · rintro ⟨huv, hup, hvp⟩
        refine ⟨?_, huv⟩
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvp h2
        · exact hup h1
      · rintro ⟨hne, huv⟩
        refine ⟨huv, ?_, ?_⟩
        · intro hup; subst hup
          exact hne (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, hpdeg v huv⟩)
        · intro hvp; subst hvp
          exact hne (by rw [Sym2.eq_iff]; exact Or.inl ⟨hpdeg u huv.symm, rfl⟩)
  rw [heq]
  have hmem : s(ℓ, p) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hpos : 1 ≤ G.edgeFinset.card := Finset.one_le_card.2 ⟨s(ℓ, p), hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega

private lemma edgeFinset_card_deleteVertex_deg2 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ p q : Fin n) (hlp : G.Adj ℓ p) (hpq : G.Adj p q)
    (hqne : q ≠ ℓ) (hpdeg : ∀ w, G.Adj p w → w = ℓ ∨ w = q)
    [DecidableRel (deleteVertexEdges G p).Adj] :
    (deleteVertexEdges G p).edgeFinset.card + 2 = G.edgeFinset.card := by
  have heq : (deleteVertexEdges G p).edgeFinset =
      (G.edgeFinset.erase s(ℓ, p)).erase s(p, q) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_erase, Finset.mem_erase,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      dsimp only [deleteVertexEdges]
      constructor
      · rintro ⟨huv, hup, hvp⟩
        refine ⟨?_, ?_, huv⟩
        · intro he; rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hup h1
          · exact hvp h2
        · intro he; rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hvp h2
          · exact hup h1
      · rintro ⟨hne2, hne1, huv⟩
        refine ⟨huv, ?_, ?_⟩
        · intro hup; subst hup
          rcases hpdeg v huv with rfl | rfl
          · exact hne1 (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩)
          · exact hne2 (by rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩)
        · intro hvp; subst hvp
          rcases hpdeg u huv.symm with rfl | rfl
          · exact hne1 (by rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩)
          · exact hne2 (by rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩)
  rw [heq]
  have hmem1 : s(ℓ, p) ∈ G.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hlp
  have hne_edges : s(p, q) ≠ s(ℓ, p) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hlp.ne h1.symm
    · exact hqne h2
  have hmem2 : s(p, q) ∈ G.edgeFinset.erase s(ℓ, p) :=
    Finset.mem_erase.2 ⟨hne_edges, by rw [SimpleGraph.mem_edgeFinset]; exact hpq⟩
  have hpos2 : 1 ≤ (G.edgeFinset.erase s(ℓ, p)).card := Finset.one_le_card.2 ⟨s(p, q), hmem2⟩
  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]
  rw [Finset.card_erase_of_mem hmem1] at hpos2
  omega

private def forestFun {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool) (x : Fin (n + k) → Bool) : Bool :=
  decide ((∃ a ∈ A, x (Fin.castAdd k a) = true) ∨
    ∃ u v : Fin n, G.Adj u v ∧ x (Fin.castAdd k u) = true ∧ x (Fin.castAdd k v) = true) ||
  g (fun j : Fin k => x (Fin.natAdd n j))

private lemma exists_false_true_of_nonconst {k : ℕ} {g : (Fin k → Bool) → Bool}
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y') :
    (∃ y₀, g y₀ = false) ∧ (∃ y₁, g y₁ = true) := by
  obtain ⟨y, y', hne⟩ := hg_nc
  cases hy : g y <;> cases hy' : g y'
  · exact absurd (hy.trans hy'.symm) hne
  · exact ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
  · exact ⟨⟨y', hy'⟩, ⟨y, hy⟩⟩
  · exact absurd (hy.trans hy'.symm) hne

private lemma forestFun_nonconst {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool)
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y') :
    ∃ x x' : Fin (n + k) → Bool, forestFun G A g x ≠ forestFun G A g x' := by
  obtain ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩ := exists_false_true_of_nonconst hg_nc
  refine ⟨Fin.append (fun _ : Fin n => false) y₀, Fin.append (fun _ : Fin n => false) y₁, ?_⟩
  have h0 : forestFun G A g (Fin.append (fun _ : Fin n => false) y₀) = false := by
    simp only [forestFun, Fin.append_left, Fin.append_right]
    simp [hy₀]
  have h1 : forestFun G A g (Fin.append (fun _ : Fin n => false) y₁) = true := by
    simp only [forestFun, Fin.append_left, Fin.append_right]
    simp [hy₁]
  rw [h0, h1]
  decide

private lemma forestFun_update_A {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool)
    (a : Fin n) (ha_iso : ∀ v : Fin n, ¬ G.Adj a v) :
    (fun x => forestFun G A g (Function.update x (Fin.castAdd k a) false)) =
      forestFun G (A.erase a) g := by
  funext x
  simp only [forestFun]
  have hnat : (fun j : Fin k => Function.update x (Fin.castAdd k a) false (Fin.natAdd n j)) =
      (fun j : Fin k => x (Fin.natAdd n j)) := by
    funext j
    apply Function.update_of_ne
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.castAdd, Fin.natAdd] at hval
    omega
  rw [hnat]
  congr 1
  apply decide_eq_decide.2
  constructor
  · rintro (⟨b, hb, hbx⟩ | ⟨u, v, huv, hux, hvx⟩)
    · left
      have hba : b ≠ a := by
        intro h; subst h; simp at hbx
      refine ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, ?_⟩
      have hne : Fin.castAdd k b ≠ Fin.castAdd k a := fun h => hba (Fin.castAdd_injective n k h)
      rwa [Function.update_of_ne hne] at hbx
    · right
      have hua : u ≠ a := fun h => ha_iso v (h ▸ huv)
      have hva : v ≠ a := fun h => ha_iso u (h ▸ huv.symm)
      have hne1 : Fin.castAdd k u ≠ Fin.castAdd k a := fun h => hua (Fin.castAdd_injective n k h)
      have hne2 : Fin.castAdd k v ≠ Fin.castAdd k a := fun h => hva (Fin.castAdd_injective n k h)
      rw [Function.update_of_ne hne1] at hux
      rw [Function.update_of_ne hne2] at hvx
      exact ⟨u, v, huv, hux, hvx⟩
  · rintro (⟨b, hb, hbx⟩ | ⟨u, v, huv, hux, hvx⟩)
    · left
      obtain ⟨hba, hbA⟩ := Finset.mem_erase.1 hb
      have hne : Fin.castAdd k b ≠ Fin.castAdd k a := fun h => hba (Fin.castAdd_injective n k h)
      exact ⟨b, hbA, by rw [Function.update_of_ne hne]; exact hbx⟩
    · right
      have hua : u ≠ a := fun h => ha_iso v (h ▸ huv)
      have hva : v ≠ a := fun h => ha_iso u (h ▸ huv.symm)
      have hne1 : Fin.castAdd k u ≠ Fin.castAdd k a := fun h => hua (Fin.castAdd_injective n k h)
      have hne2 : Fin.castAdd k v ≠ Fin.castAdd k a := fun h => hva (Fin.castAdd_injective n k h)
      exact ⟨u, v, huv, by rw [Function.update_of_ne hne1]; exact hux,
        by rw [Function.update_of_ne hne2]; exact hvx⟩

private lemma forestFun_update_leaf_false {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : (Fin k → Bool) → Bool) (ℓ p : Fin n) (hleaf : ∀ w, G.Adj ℓ w → w = p)
    [DecidableRel (G.deleteEdges {s(ℓ, p)}).Adj] :
    (fun x => forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) false)) =
      forestFun (G.deleteEdges {s(ℓ, p)}) ∅ g := by
  funext x
  simp only [forestFun]
  have hnat : (fun j : Fin k => Function.update x (Fin.castAdd k ℓ) false (Fin.natAdd n j)) =
      (fun j : Fin k => x (Fin.natAdd n j)) := by
    funext j
    apply Function.update_of_ne
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.castAdd, Fin.natAdd] at hval
    omega
  rw [hnat]
  congr 1
  apply decide_eq_decide.2
  simp only [Finset.notMem_empty, false_and, exists_false, false_or]
  constructor
  · rintro ⟨u, v, huv, hux, hvx⟩
    have huℓ : u ≠ ℓ := by intro h; subst h; simp at hux
    have hvℓ : v ≠ ℓ := by intro h; subst h; simp at hvx
    have hne1 : Fin.castAdd k u ≠ Fin.castAdd k ℓ := fun h => huℓ (Fin.castAdd_injective n k h)
    have hne2 : Fin.castAdd k v ≠ Fin.castAdd k ℓ := fun h => hvℓ (Fin.castAdd_injective n k h)
    rw [Function.update_of_ne hne1] at hux
    rw [Function.update_of_ne hne2] at hvx
    refine ⟨u, v, SimpleGraph.deleteEdges_adj.2 ⟨huv, ?_⟩, hux, hvx⟩
    intro heq
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huℓ rfl
    · exact hvℓ rfl
  · rintro ⟨u, v, hadj, hux, hvx⟩
    obtain ⟨huv, hne⟩ := SimpleGraph.deleteEdges_adj.1 hadj
    simp only [Set.mem_singleton_iff] at hne
    have huℓ : u ≠ ℓ := by
      intro h; subst h
      have hv_eq : v = p := hleaf v huv
      subst hv_eq
      exact hne rfl
    have hvℓ : v ≠ ℓ := by
      intro h; subst h
      have hu_eq : u = p := hleaf u huv.symm
      subst hu_eq
      exact hne Sym2.eq_swap
    have hne1 : Fin.castAdd k u ≠ Fin.castAdd k ℓ := fun h => huℓ (Fin.castAdd_injective n k h)
    have hne2 : Fin.castAdd k v ≠ Fin.castAdd k ℓ := fun h => hvℓ (Fin.castAdd_injective n k h)
    exact ⟨u, v, huv, by rw [Function.update_of_ne hne1]; exact hux,
      by rw [Function.update_of_ne hne2]; exact hvx⟩

private lemma forestFun_update_leaf_true {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : (Fin k → Bool) → Bool) (ℓ p : Fin n) (hlp : G.Adj ℓ p)
    (hleaf : ∀ w, G.Adj ℓ w → w = p) [DecidableRel (deleteVertexEdges G p).Adj] :
    (fun x => forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) true)) =
      forestFun (deleteVertexEdges G p) {p} g := by
  funext x
  simp only [forestFun]
  have hnat : (fun j : Fin k => Function.update x (Fin.castAdd k ℓ) true (Fin.natAdd n j)) =
      (fun j : Fin k => x (Fin.natAdd n j)) := by
    funext j
    apply Function.update_of_ne
    intro h
    have hval := congrArg Fin.val h
    simp [Fin.castAdd, Fin.natAdd] at hval
    omega
  rw [hnat]
  congr 1
  apply decide_eq_decide.2
  simp only [Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_singleton,
    exists_eq_left]
  have hpneℓ : Fin.castAdd k p ≠ Fin.castAdd k ℓ :=
    fun h => hlp.ne.symm (Fin.castAdd_injective n k h)
  constructor
  · rintro ⟨u, v, huv, hux, hvx⟩
    by_cases hup : u = p
    · subst hup
      rw [Function.update_of_ne hpneℓ] at hux
      exact Or.inl hux
    · by_cases hvp : v = p
      · subst hvp
        rw [Function.update_of_ne hpneℓ] at hvx
        exact Or.inl hvx
      · right
        have huℓ : u ≠ ℓ := fun h => hvp (hleaf v (h ▸ huv))
        have hvℓ : v ≠ ℓ := fun h => hup (hleaf u (h ▸ huv.symm))
        have hne1 : Fin.castAdd k u ≠ Fin.castAdd k ℓ := fun h => huℓ (Fin.castAdd_injective n k h)
        have hne2 : Fin.castAdd k v ≠ Fin.castAdd k ℓ := fun h => hvℓ (Fin.castAdd_injective n k h)
        rw [Function.update_of_ne hne1] at hux
        rw [Function.update_of_ne hne2] at hvx
        exact ⟨u, v, ⟨huv, hup, hvp⟩, hux, hvx⟩
  · rintro (hpx | ⟨u, v, ⟨huv, hup, hvp⟩, hux, hvx⟩)
    · exact ⟨ℓ, p, hlp, by simp, by rw [Function.update_of_ne hpneℓ]; exact hpx⟩
    · have huℓ : u ≠ ℓ := fun h => hvp (hleaf v (h ▸ huv))
      have hvℓ : v ≠ ℓ := fun h => hup (hleaf u (h ▸ huv.symm))
      have hne1 : Fin.castAdd k u ≠ Fin.castAdd k ℓ := fun h => huℓ (Fin.castAdd_injective n k h)
      have hne2 : Fin.castAdd k v ≠ Fin.castAdd k ℓ := fun h => hvℓ (Fin.castAdd_injective n k h)
      exact ⟨u, v, huv, by rw [Function.update_of_ne hne1]; exact hux,
        by rw [Function.update_of_ne hne2]; exact hvx⟩

private lemma forestFun_dep_A {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool)
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y') (a : Fin n) (ha : a ∈ A) :
    ∃ x : Fin (n + k) → Bool,
      forestFun G A g (Function.update x (Fin.castAdd k a) false) ≠
      forestFun G A g (Function.update x (Fin.castAdd k a) true) := by
  obtain ⟨⟨y₀, hy₀⟩, _⟩ := exists_false_true_of_nonconst hg_nc
  refine ⟨Fin.append (fun _ : Fin n => false) y₀, ?_⟩
  have h0 : forestFun G A g
      (Function.update (Fin.append (fun _ : Fin n => false) y₀) (Fin.castAdd k a) false) = false := by
    have hupd : Function.update (Fin.append (fun _ : Fin n => false) y₀) (Fin.castAdd k a) false =
        Fin.append (fun _ : Fin n => false) y₀ := by
      funext i
      by_cases hi : i = Fin.castAdd k a
      · subst hi; simp [Fin.append_left]
      · rw [Function.update_of_ne hi]
    rw [hupd]
    simp only [forestFun, Fin.append_left, Fin.append_right]
    simp [hy₀]
  have h1 : forestFun G A g
      (Function.update (Fin.append (fun _ : Fin n => false) y₀) (Fin.castAdd k a) true) = true := by
    simp only [forestFun]
    have ht : (∃ b ∈ A, Function.update (Fin.append (fun _ : Fin n => false) y₀)
        (Fin.castAdd k a) true (Fin.castAdd k b) = true) := ⟨a, ha, by simp⟩
    simp [ht]
  rw [h0, h1]
  decide

private lemma forestFun_dep_edge {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : (Fin k → Bool) → Bool) (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y')
    (ℓ p : Fin n) (hlp : G.Adj ℓ p) :
    ∃ x : Fin (n + k) → Bool,
      forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) false) ≠
      forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) true) := by
  obtain ⟨⟨y₀, hy₀⟩, _⟩ := exists_false_true_of_nonconst hg_nc
  set x0 : Fin (n + k) → Bool := Fin.append (fun i : Fin n => decide (i = p)) y₀ with hx0
  refine ⟨x0, ?_⟩
  have hpneℓ : Fin.castAdd k p ≠ Fin.castAdd k ℓ :=
    fun h => hlp.ne.symm (Fin.castAdd_injective n k h)
  have h0 : forestFun G ∅ g (Function.update x0 (Fin.castAdd k ℓ) false) = false := by
    have hupd : Function.update x0 (Fin.castAdd k ℓ) false = x0 := by
      funext i
      by_cases hi : i = Fin.castAdd k ℓ
      · subst hi; simp [hx0, Fin.append_left, hlp.ne]
      · rw [Function.update_of_ne hi]
    rw [hupd]
    simp only [forestFun, hx0, Fin.append_left, Fin.append_right]
    have hno : ¬ (∃ u v : Fin n, G.Adj u v ∧ decide (u = p) = true ∧ decide (v = p) = true) := by
      rintro ⟨u, v, huv, hu, hv⟩
      rw [decide_eq_true_eq] at hu hv
      subst hu; subst hv
      exact G.loopless.irrefl _ huv
    simp [hy₀]
  have h1 : forestFun G ∅ g (Function.update x0 (Fin.castAdd k ℓ) true) = true := by
    simp only [forestFun]
    have ht : ∃ u v : Fin n, G.Adj u v ∧
        Function.update x0 (Fin.castAdd k ℓ) true (Fin.castAdd k u) = true ∧
        Function.update x0 (Fin.castAdd k ℓ) true (Fin.castAdd k v) = true := by
      refine ⟨ℓ, p, hlp, by simp, ?_⟩
      rw [Function.update_of_ne hpneℓ]
      simp [hx0, Fin.append_left]
    simp [ht]
  rw [h0, h1]
  decide

private lemma lower_bound_aux {k c : ℕ} {g : (Fin k → Bool) → Bool}
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y')
    (hg_sz : ∀ r : ℕ, HasCircuitSize k g r ↔ c ≤ r) :
    ∀ (s : ℕ) {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)),
      G.IsAcyclic →
      (∀ a ∈ A, ∀ v : Fin n, ¬ G.Adj a v) →
      HasMinVC G t →
      HasCircuitSize (n + k) (forestFun G A g) s →
      A.card + G.edgeFinset.card + t + c ≤ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n t G _ A hAcyc hA_iso hvc hC
    by_cases hAne : A.Nonempty
    · obtain ⟨a, ha⟩ := hAne
      have hdep := forestFun_dep_A G A g hg_nc a ha
      have hrew := forestFun_update_A G A g a (hA_iso a ha)
      have hnc : ∃ x x',
          forestFun G A g (Function.update x (Fin.castAdd k a) false) ≠
          forestFun G A g (Function.update x' (Fin.castAdd k a) false) := by
        simpa only [← congrFun hrew] using forestFun_nonconst G (A.erase a) g hg_nc
      obtain ⟨hs1, hC'⟩ := elim_one_var (Fin.castAdd k a) false hC hdep hnc
      rw [hrew] at hC'
      have hih := ih (s - 1) (by omega) G (A.erase a) hAcyc
        (fun b hb => hA_iso b (Finset.mem_of_mem_erase hb)) hvc hC'
      have hcard : (A.erase a).card + 1 = A.card := by
        have hpos : 1 ≤ A.card := Finset.one_le_card.2 ⟨a, ha⟩
        rw [Finset.card_erase_of_mem ha]; omega
      omega
    · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.1 hAne
      subst hAempty
      by_cases hEdge : ∃ u v : Fin n, G.Adj u v
      · obtain ⟨ℓ, p, hlp, hleaf, hcases⟩ := acyclic_leaf_cases G hAcyc hEdge
        rcases hcases with ⟨ℓ', hℓ'ne, hℓ'p, hℓ'leaf⟩ | hpdeg1 | ⟨q, hqne, hpq, hpdeg2⟩
        · classical
          obtain ⟨t₁, hvc₁⟩ := hasMinVC_exists (G.deleteEdges {s(ℓ, p)})
          have ht₁ : t₁ = t := hasMinVC_deleteLeafEdge_eq G ℓ ℓ' p hℓ'ne hℓ'p hℓ'leaf hvc hvc₁
          have hdep := forestFun_dep_edge G g hg_nc ℓ p hlp
          have hrew := forestFun_update_leaf_false G g ℓ p hleaf
          have hnc : ∃ x x',
              forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) false) ≠
              forestFun G ∅ g (Function.update x' (Fin.castAdd k ℓ) false) := by
            obtain ⟨x, x', hne⟩ := forestFun_nonconst (G.deleteEdges {s(ℓ, p)}) ∅ g hg_nc
            refine ⟨x, x', ?_⟩
            rw [congrFun hrew x, congrFun hrew x']
            exact hne
          obtain ⟨hs1, hC'⟩ := elim_one_var (Fin.castAdd k ℓ) false hC hdep hnc
          rw [hrew] at hC'
          have hih := ih (s - 1) (by omega) (G.deleteEdges {s(ℓ, p)}) ∅
            (hAcyc.anti (SimpleGraph.deleteEdges_le _)) (by simp) hvc₁ hC'
          have hedge := edgeFinset_card_deleteEdge G ℓ p hlp
          simp only [Finset.card_empty, zero_add] at hih ⊢
          omega
        · classical
          obtain ⟨t', hvc'⟩ := hasMinVC_exists (deleteVertexEdges G p)
          have ht' : t' + 1 = t := hasMinVC_deleteVertex G ℓ p hlp hleaf hvc hvc'
          have hdep := forestFun_dep_edge G g hg_nc ℓ p hlp
          have hrew := forestFun_update_leaf_true G g ℓ p hlp hleaf
          have hnc : ∃ x x',
              forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) true) ≠
              forestFun G ∅ g (Function.update x' (Fin.castAdd k ℓ) true) := by
            obtain ⟨x, x', hne⟩ := forestFun_nonconst (deleteVertexEdges G p) {p} g hg_nc
            refine ⟨x, x', ?_⟩
            rw [congrFun hrew x, congrFun hrew x']
            exact hne
          obtain ⟨hs1, hC'⟩ := elim_one_var (Fin.castAdd k ℓ) true hC hdep hnc
          rw [hrew] at hC'
          have hih := ih (s - 1) (by omega) (deleteVertexEdges G p) {p}
            (hAcyc.anti (deleteVertexEdges_le G p))
            (by intro a ha v h; simp at ha; subst ha; exact h.2.1 rfl)
            hvc' hC'
          have hedge := edgeFinset_card_deleteVertex_deg1 G ℓ p hlp hpdeg1
          simp only [Finset.card_singleton, Finset.card_empty, zero_add] at hih ⊢
          omega
        · classical
          have hdep := forestFun_dep_edge G g hg_nc ℓ p hlp
          have hrew0 := forestFun_update_leaf_false G g ℓ p hleaf
          have hrew1 := forestFun_update_leaf_true G g ℓ p hlp hleaf
          have hnc0 : ∃ x x',
              forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) false) ≠
              forestFun G ∅ g (Function.update x' (Fin.castAdd k ℓ) false) := by
            obtain ⟨x, x', hne⟩ := forestFun_nonconst (G.deleteEdges {s(ℓ, p)}) ∅ g hg_nc
            refine ⟨x, x', ?_⟩
            rw [congrFun hrew0 x, congrFun hrew0 x']
            exact hne
          have hnc1 : ∃ x x',
              forestFun G ∅ g (Function.update x (Fin.castAdd k ℓ) true) ≠
              forestFun G ∅ g (Function.update x' (Fin.castAdd k ℓ) true) := by
            obtain ⟨x, x', hne⟩ := forestFun_nonconst (deleteVertexEdges G p) {p} g hg_nc
            refine ⟨x, x', ?_⟩
            rw [congrFun hrew1 x, congrFun hrew1 x']
            exact hne
          obtain ⟨hs2, hC0 | hC1⟩ := elim_two_var (Fin.castAdd k ℓ) hC hdep hnc0 hnc1
          · rw [hrew0] at hC0
            obtain ⟨t₁, hvc₁⟩ := hasMinVC_exists (G.deleteEdges {s(ℓ, p)})
            have ht₁ := (hasMinVC_deleteEdge G ℓ p hvc hvc₁).2
            have hih := ih (s - 2) (by omega) (G.deleteEdges {s(ℓ, p)}) ∅
              (hAcyc.anti (SimpleGraph.deleteEdges_le _)) (by simp) hvc₁ hC0
            have hedge := edgeFinset_card_deleteEdge G ℓ p hlp
            simp only [Finset.card_empty, zero_add] at hih ⊢
            omega
          · rw [hrew1] at hC1
            obtain ⟨t', hvc'⟩ := hasMinVC_exists (deleteVertexEdges G p)
            have ht' : t' + 1 = t := hasMinVC_deleteVertex G ℓ p hlp hleaf hvc hvc'
            have hih := ih (s - 2) (by omega) (deleteVertexEdges G p) {p}
              (hAcyc.anti (deleteVertexEdges_le G p))
              (by intro a ha v h; simp at ha; subst ha; exact h.2.1 rfl)
              hvc' hC1
            have hedge := edgeFinset_card_deleteVertex_deg2 G ℓ p q hlp hpq hqne hpdeg2
            simp only [Finset.card_singleton, Finset.card_empty, zero_add] at hih ⊢
            omega
      · have hempty : ∀ u v : Fin n, ¬ G.Adj u v := fun u v h => hEdge ⟨u, v, h⟩
        have ht0 : t = 0 := hasMinVC_empty G hempty hvc
        have he0 : G.edgeFinset.card = 0 := by
          apply Finset.card_eq_zero.2
          ext e
          induction e using Sym2.ind with
          | _ u v => simp [SimpleGraph.mem_edgeFinset, hempty u v]
        have hFg : ∀ x : Fin (n + k) → Bool,
            forestFun G ∅ g x = g (fun j : Fin k => x (Fin.natAdd n j)) := by
          intro x
          simp only [forestFun, Finset.notMem_empty, false_and, exists_false, false_or]
          have hno : ¬ ∃ u v : Fin n, G.Adj u v ∧
              x (Fin.castAdd k u) = true ∧ x (Fin.castAdd k v) = true := by
            rintro ⟨u, v, huv, _, _⟩; exact hempty u v huv
          simp [hno]
        have hCg : HasCircuitSize k g s := hardwire_prefix_nonconst hC hFg hg_nc
        have hcs : c ≤ s := (hg_sz s).1 hCg
        simp only [Finset.card_empty, zero_add, he0, ht0]
        omega

private def shiftGate (n : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (· + n)⟩

private lemma shiftGate_ok (n : ℕ) (g : Gate) (h : OkGate g) : OkGate (shiftGate n g) :=
  ⟨h.1, by simp [shiftGate]; exact h.2⟩

private lemma wiresFrom_shift (n : ℕ) (gs : List Gate) (pref w : List Bool)
    (hpref : pref.length = n) :
    wiresFrom (gs.map (shiftGate n)) (pref ++ w) = pref ++ wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, wiresFrom_cons, wiresFrom_cons]
    have hmap : ((shiftGate n g).inputs.map fun i => (pref ++ w).getD i false) =
        (g.inputs.map fun i => w.getD i false) := by
      simp only [shiftGate, List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i < w.length
      · rw [List.getD_eq_getElem _ _ (by simp [hpref]; omega),
            List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ hi]
        congr 1; omega
      · rw [List.getD_eq_default _ _ (by simp [hpref]; omega),
            List.getD_eq_default _ _ (by omega)]
    rw [hmap, List.append_assoc, ih]
    rfl

private lemma list_any_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hpx⟩; exact ⟨x, hx, by rw [← h x hx]; exact hpx⟩
  · rintro ⟨x, hx, hqx⟩; exact ⟨x, hx, by rw [h x hx]; exact hqx⟩

private def pushOrList (m : ℕ) (gs : List Gate) (acc : ℕ) : List ℕ → List Gate × ℕ
  | [] => (gs, acc)
  | w :: ws => pushOrList m (gs ++ [⟨GateOp.or, [acc, w]⟩]) (m + gs.length) ws

private lemma pushOrList_props (m : ℕ) (ws : List ℕ) :
    ∀ (gs : List Gate) (acc : ℕ),
      (∀ g ∈ gs, OkGate g) →
      acc < m + gs.length →
      (∀ w ∈ ws, w < m + gs.length) →
      (∀ g ∈ (pushOrList m gs acc ws).1, OkGate g) ∧
      (pushOrList m gs acc ws).1.length = gs.length + ws.length ∧
      (pushOrList m gs acc ws).2 < m + (pushOrList m gs acc ws).1.length ∧
      (∀ x : List Bool, x.length = m →
        (∀ i < m + gs.length,
          (wiresFrom (pushOrList m gs acc ws).1 x).getD i false = (wiresFrom gs x).getD i false) ∧
        (wiresFrom (pushOrList m gs acc ws).1 x).getD (pushOrList m gs acc ws).2 false =
          ((wiresFrom gs x).getD acc false ||
            ws.any (fun w => (wiresFrom gs x).getD w false))) := by
  induction ws with
  | nil =>
    intro gs acc hok hacc _
    refine ⟨hok, by simp [pushOrList], hacc, fun x _ => ⟨fun _ _ => rfl, by simp [pushOrList]⟩⟩
  | cons w ws ih =>
    intro gs acc hok hacc hws
    set gs' := gs ++ [⟨GateOp.or, [acc, w]⟩] with hgs'
    have hok' : ∀ g ∈ gs', OkGate g := by
      intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hok g h
      · simp at h; subst h; simp [OkGate]
    have hlen' : gs'.length = gs.length + 1 := by simp [hgs']
    have hacc' : m + gs.length < m + gs'.length := by omega
    have hws' : ∀ u ∈ ws, u < m + gs'.length := by
      intro u hu
      have := hws u (List.mem_cons_of_mem _ hu)
      omega
    obtain ⟨hok2, hlen2, hlt2, hev2⟩ := ih gs' (m + gs.length) hok' hacc' hws'
    refine ⟨hok2, ?_, hlt2, ?_⟩
    · show (pushOrList m gs' (m + gs.length) ws).1.length = gs.length + (w :: ws).length
      rw [hlen2, hlen']
      simp
      omega
    · intro x hx
      obtain ⟨hpres, hval⟩ := hev2 x hx
      have hstep_pres : ∀ i < m + gs.length,
          (wiresFrom gs' x).getD i false = (wiresFrom gs x).getD i false := by
        intro i hi
        rw [hgs', wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
        exact getD_snoc_lt _ _ _ _ (by rw [wiresFrom_length, hx]; exact hi)
      have hstep_new : (wiresFrom gs' x).getD (m + gs.length) false =
          ((wiresFrom gs x).getD acc false || (wiresFrom gs x).getD w false) := by
        rw [hgs', wiresFrom_append, wiresFrom_cons, wiresFrom_nil,
            getD_snoc_eq _ _ _ _ (by rw [wiresFrom_length, hx])]
        simp [GateOp.eval]
      refine ⟨fun i hi => (hpres i (by omega)).trans (hstep_pres i hi), ?_⟩
      show (wiresFrom (pushOrList m gs' (m + gs.length) ws).1 x).getD
          (pushOrList m gs' (m + gs.length) ws).2 false = _
      rw [hval, hstep_new]
      have hany : ws.any (fun u => (wiresFrom gs' x).getD u false) =
          ws.any (fun u => (wiresFrom gs x).getD u false) :=
        list_any_congr_mem fun u hu => hstep_pres u (hws u (List.mem_cons_of_mem _ hu))
      rw [hany]
      simp [Bool.or_assoc]

private def pushStarStep (m : ℕ) (gs : List Gate) (acc : ℕ) (u : ℕ) (vs : List ℕ) :
    List Gate × ℕ :=
  match vs with
  | [] => (gs, acc)
  | v₀ :: vs' =>
    let r1 := pushOrList m gs v₀ vs'
    let gs1 := r1.1 ++ [⟨GateOp.and, [u, r1.2]⟩]
    let w_and := m + r1.1.length
    let gs2 := gs1 ++ [⟨GateOp.or, [acc, w_and]⟩]
    (gs2, m + gs1.length)

private lemma pushStarStep_props (m : ℕ) (gs : List Gate) (acc u : ℕ) (vs : List ℕ)
    (hok : ∀ g ∈ gs, OkGate g) (hacc : acc < m + gs.length) (hu : u < m + gs.length)
    (hvs : ∀ v ∈ vs, v < m + gs.length) :
    (∀ g ∈ (pushStarStep m gs acc u vs).1, OkGate g) ∧
    (pushStarStep m gs acc u vs).1.length ≤ gs.length + vs.length + 1 ∧
    (pushStarStep m gs acc u vs).2 < m + (pushStarStep m gs acc u vs).1.length ∧
    (∀ x : List Bool, x.length = m →
      (∀ i < m + gs.length,
        (wiresFrom (pushStarStep m gs acc u vs).1 x).getD i false = (wiresFrom gs x).getD i false) ∧
      (wiresFrom (pushStarStep m gs acc u vs).1 x).getD (pushStarStep m gs acc u vs).2 false =
        ((wiresFrom gs x).getD acc false ||
          ((wiresFrom gs x).getD u false && vs.any (fun v => (wiresFrom gs x).getD v false)))) := by
  cases vs with
  | nil =>
    refine ⟨hok, by simp [pushStarStep], hacc, fun x _ => ⟨fun _ _ => rfl, by simp [pushStarStep]⟩⟩
  | cons v₀ vs' =>
    obtain ⟨hok1, hlen1, hlt1, hev1⟩ := pushOrList_props m vs' gs v₀ hok
      (hvs v₀ List.mem_cons_self) (fun v hv => hvs v (List.mem_cons_of_mem _ hv))
    set r1 := pushOrList m gs v₀ vs' with hr1
    set gs1 := r1.1 ++ [⟨GateOp.and, [u, r1.2]⟩] with hgs1
    set w_and := m + r1.1.length with hwand
    set gs2 := gs1 ++ [⟨GateOp.or, [acc, w_and]⟩] with hgs2
    have hok1' : ∀ g ∈ gs1, OkGate g := by
      intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hok1 g h
      · simp at h; subst h; simp [OkGate]
    have hok2 : ∀ g ∈ gs2, OkGate g := by
      intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hok1' g h
      · simp at h; subst h; simp [OkGate]
    have hlen_gs2 : gs2.length = gs.length + (v₀ :: vs').length + 1 := by
      simp [hgs2, hgs1, hlen1]; omega
    refine ⟨hok2, ?_, ?_, ?_⟩
    · show gs2.length ≤ gs.length + (v₀ :: vs').length + 1; omega
    · show m + gs1.length < m + gs2.length; simp [hgs2]
    · intro x hx
      obtain ⟨hpres1, hval1⟩ := hev1 x hx
      have hpres_and : ∀ i < m + r1.1.length,
          (wiresFrom gs1 x).getD i false = (wiresFrom r1.1 x).getD i false := by
        intro i hi
        rw [hgs1, wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
        exact getD_snoc_lt _ _ _ _ (by rw [wiresFrom_length, hx]; exact hi)
      have hpres_or : ∀ i < m + gs1.length,
          (wiresFrom gs2 x).getD i false = (wiresFrom gs1 x).getD i false := by
        intro i hi
        rw [hgs2, wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
        exact getD_snoc_lt _ _ _ _ (by rw [wiresFrom_length, hx]; exact hi)
      have hval_and : (wiresFrom gs1 x).getD w_and false =
          ((wiresFrom r1.1 x).getD u false && (wiresFrom r1.1 x).getD r1.2 false) := by
        rw [hgs1, wiresFrom_append, wiresFrom_cons, wiresFrom_nil,
            getD_snoc_eq _ _ _ _ (by rw [wiresFrom_length, hx])]
        simp [GateOp.eval]
      have hval_or : (wiresFrom gs2 x).getD (m + gs1.length) false =
          ((wiresFrom gs1 x).getD acc false || (wiresFrom gs1 x).getD w_and false) := by
        rw [hgs2, wiresFrom_append, wiresFrom_cons, wiresFrom_nil,
            getD_snoc_eq _ _ _ _ (by rw [wiresFrom_length, hx])]
        simp [GateOp.eval]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hlen_le : gs.length ≤ r1.1.length := by omega
        have hlen_le1 : r1.1.length ≤ gs1.length := by simp [hgs1]
        exact (hpres_or i (by omega)).trans ((hpres_and i (by omega)).trans (hpres1 i hi))
      · show (wiresFrom gs2 x).getD (m + gs1.length) false = _
        rw [hval_or, hpres_and acc (by omega), hpres1 acc hacc,
            hval_and, hpres1 u hu, hval1]
        simp

private def pushStars (m : ℕ) (gs : List Gate) (acc : ℕ) : List (ℕ × List ℕ) → List Gate × ℕ
  | [] => (gs, acc)
  | (u, vs) :: rest =>
    let r := pushStarStep m gs acc u vs
    pushStars m r.1 r.2 rest

private lemma pushStars_props (m : ℕ) (stars : List (ℕ × List ℕ)) :
    ∀ (gs : List Gate) (acc : ℕ),
      (∀ g ∈ gs, OkGate g) →
      acc < m + gs.length →
      (∀ p ∈ stars, p.1 < m ∧ ∀ v ∈ p.2, v < m) →
      (∀ g ∈ (pushStars m gs acc stars).1, OkGate g) ∧
      (pushStars m gs acc stars).1.length ≤
        gs.length + (stars.map (fun p => p.2.length + 1)).sum ∧
      (pushStars m gs acc stars).2 < m + (pushStars m gs acc stars).1.length ∧
      (∀ x : List Bool, x.length = m →
        (∀ i < m + gs.length,
          (wiresFrom (pushStars m gs acc stars).1 x).getD i false = (wiresFrom gs x).getD i false) ∧
        (wiresFrom (pushStars m gs acc stars).1 x).getD (pushStars m gs acc stars).2 false =
          ((wiresFrom gs x).getD acc false ||
            stars.any (fun p => (wiresFrom gs x).getD p.1 false &&
              p.2.any (fun v => (wiresFrom gs x).getD v false)))) := by
  induction stars with
  | nil =>
    intro gs acc hok hacc _
    refine ⟨hok, by simp [pushStars], hacc, fun x _ => ⟨fun _ _ => rfl, by simp [pushStars]⟩⟩
  | cons st rest ih =>
    obtain ⟨u, vs⟩ := st
    intro gs acc hok hacc hst
    have hst0 := hst (u, vs) List.mem_cons_self
    obtain ⟨hok1, hlen1, hlt1, hev1⟩ := pushStarStep_props m gs acc u vs hok hacc
      (by omega) (fun v hv => by have := hst0.2 v hv; omega)
    set r := pushStarStep m gs acc u vs with hr
    obtain ⟨hok2, hlen2, hlt2, hev2⟩ := ih r.1 r.2 hok1 hlt1
      (fun p hp => hst p (List.mem_cons_of_mem _ hp))
    refine ⟨hok2, ?_, hlt2, ?_⟩
    · show (pushStars m r.1 r.2 rest).1.length ≤
        gs.length + (((u, vs) :: rest).map (fun p => p.2.length + 1)).sum
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro x hx
      obtain ⟨hpres1, hval1⟩ := hev1 x hx
      obtain ⟨hpres2, hval2⟩ := hev2 x hx
      have hlen_le : gs.length ≤ r.1.length := by
        cases vs with
        | nil => simp [hr, pushStarStep]
        | cons v₀ vs' =>
          have := (pushOrList_props m vs' gs v₀ hok (by have := hst0.2 v₀ List.mem_cons_self; omega)
            (fun v hv => by have := hst0.2 v (List.mem_cons_of_mem _ hv); omega)).2.1
          simp [hr, pushStarStep]
          omega
      refine ⟨fun i hi => (hpres2 i (by omega)).trans (hpres1 i hi), ?_⟩
      show (wiresFrom (pushStars m r.1 r.2 rest).1 x).getD (pushStars m r.1 r.2 rest).2 false = _
      rw [hval2, hval1]
      have hany : rest.any (fun p => (wiresFrom r.1 x).getD p.1 false &&
            p.2.any (fun v => (wiresFrom r.1 x).getD v false)) =
          rest.any (fun p => (wiresFrom gs x).getD p.1 false &&
            p.2.any (fun v => (wiresFrom gs x).getD v false)) := by
        refine list_any_congr_mem fun p hp => ?_
        have hpm := hst p (List.mem_cons_of_mem _ hp)
        rw [hpres1 p.1 (by omega)]
        congr 1
        exact list_any_congr_mem fun v hv => hpres1 v (by have := hpm.2 v hv; omega)
      rw [hany]
      simp [Bool.or_assoc]

private lemma upper_bound_aux {n k c t s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool)
    (hg_nc : ∃ y y' : Fin k → Bool, g y ≠ g y')
    (hg_sz : ∀ r : ℕ, HasCircuitSize k g r ↔ c ≤ r)
    (hvc_ex : ∃ S : Finset (Fin n), IsVC G S ∧ S.card = t)
    (hs : A.card + G.edgeFinset.card + t + c ≤ s) :
    HasCircuitSize (n + k) (forestFun G A g) s := by
  obtain ⟨Cg, hCg_ok, hCg_sz, hCg_ev⟩ := (hg_sz c).2 (le_refl c)
  obtain ⟨_, ⟨y₁, hy₁⟩⟩ := exists_false_true_of_nonconst hg_nc
  have hCg_out : Cg.output < k + Cg.gates.length := by
    by_contra hge
    have h1 : Cg.eval (List.ofFn y₁) = false := by
      show (wiresFrom Cg.gates (List.ofFn y₁)).getD Cg.output false = false
      exact List.getD_eq_default _ _ (by rw [wiresFrom_length]; simp; omega)
    have h2 := hCg_ev y₁
    rw [h1, hy₁] at h2
    exact Bool.false_ne_true h2
  set gs0 : List Gate := Cg.gates.map (shiftGate n) with hgs0
  have hgs0_ok : ∀ g ∈ gs0, OkGate g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact shiftGate_ok n g0 (hCg_ok g0 hg0)
  have hgs0_len : gs0.length = Cg.gates.length := by simp [hgs0]
  have hgs0_eval : ∀ x : Fin (n + k) → Bool,
      (wiresFrom gs0 (List.ofFn x)).getD (Cg.output + n) false =
        g (fun j : Fin k => x (Fin.natAdd n j)) := by
    intro x
    set pref := List.ofFn (fun i : Fin n => x (Fin.castAdd k i)) with hpref
    set suff := List.ofFn (fun j : Fin k => x (Fin.natAdd n j)) with hsuff
    have hsplit : List.ofFn x = pref ++ suff := by
      apply List.ext_getElem (by simp [hpref, hsuff])
      intro i h1 h2
      by_cases hi : i < n
      · rw [List.getElem_append_left (by simp [hpref]; exact hi)]
        simp [hpref, List.getElem_ofFn, Fin.castAdd]
      · rw [List.getElem_append_right (by simp [hpref]; omega)]
        simp only [hpref, hsuff, List.length_ofFn, List.getElem_ofFn]
        congr 1; ext; simp [Fin.natAdd]; omega
    rw [hsplit, hgs0, wiresFrom_shift n Cg.gates pref suff (by simp [hpref])]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, wiresFrom_length]; simp [hpref, hsuff]; omega),
        List.getElem_append_right (by simp [hpref])]
    have heq_idx : Cg.output + n - pref.length = Cg.output := by simp [hpref]
    simp only [heq_idx]
    rw [← List.getD_eq_getElem _ false (by rw [wiresFrom_length]; simp [hsuff]; omega)]
    exact hCg_ev (fun j : Fin k => x (Fin.natAdd n j))
  obtain ⟨S, hS_vc, hS_card⟩ := hvc_ex
  set N : Fin n → Finset (Fin n) :=
    fun u => Finset.univ.filter (fun v => G.Adj u v ∧ (v ∈ S → u < v)) with hN
  have hsum_N : ∑ u ∈ S, (N u).card = G.edgeFinset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.1 hp.2).2.1
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂
      have h1 := (Finset.mem_filter.1 hp₁.2).2
      have h2 := (Finset.mem_filter.1 hp₂.2).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sigma.ext ha (by simpa using hb)
      · exfalso
        have hlt1 : p₁.1 < p₁.2 := h1.2 (hb ▸ hp₂.1)
        have hlt2 : p₂.1 < p₂.2 := h2.2 (ha ▸ hp₁.1)
        rw [ha, hb] at hlt1
        exact lt_asymm hlt1 hlt2
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases hS_vc a b he with ha | hb
        · by_cases hba : b ∈ S ∧ b < a
          · refine ⟨⟨b, a⟩, Finset.mem_sigma.2 ⟨hba.1, Finset.mem_filter.2
              ⟨Finset.mem_univ a, he.symm, fun _ => hba.2⟩⟩, Sym2.eq_swap⟩
          · refine ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨ha, Finset.mem_filter.2
              ⟨Finset.mem_univ b, he, fun hb' => ?_⟩⟩, rfl⟩
            rcases lt_trichotomy a b with h | h | h
            · exact h
            · exact absurd h he.ne
            · exact absurd ⟨hb', h⟩ hba
        · by_cases hab : a ∈ S ∧ a < b
          · refine ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨hab.1, Finset.mem_filter.2
              ⟨Finset.mem_univ b, he, fun _ => hab.2⟩⟩, rfl⟩
          · refine ⟨⟨b, a⟩, Finset.mem_sigma.2 ⟨hb, Finset.mem_filter.2
              ⟨Finset.mem_univ a, he.symm, fun ha' => ?_⟩⟩, Sym2.eq_swap⟩
            rcases lt_trichotomy b a with h | h | h
            · exact h
            · exact absurd h he.ne.symm
            · exact absurd ⟨ha', h⟩ hab
  set stars : List (ℕ × List ℕ) :=
    S.toList.map (fun u : Fin n => ((u : ℕ), (N u).toList.map Fin.val)) with hstars
  obtain ⟨hok1, hlen1, hlt1, hev1⟩ := pushStars_props (n + k) stars gs0 (Cg.output + n)
    hgs0_ok (by rw [hgs0_len]; omega)
    (by
      intro p hp
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hp
      refine ⟨by omega, ?_⟩
      intro v hv
      obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
      omega)
  set r1 := pushStars (n + k) gs0 (Cg.output + n) stars with hr1
  set wsA : List ℕ := A.toList.map Fin.val with hwsA
  obtain ⟨hok2, hlen2, _, hev2⟩ := pushOrList_props (n + k) wsA r1.1 r1.2
    hok1 hlt1 (by
      intro w hw
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hw
      omega)
  set r2 := pushOrList (n + k) r1.1 r1.2 wsA with hr2
  have hstars_sum : (stars.map (fun p => p.2.length + 1)).sum = G.edgeFinset.card + t := by
    have hmap : stars.map (fun p => p.2.length + 1) =
        S.toList.map (fun u : Fin n => (N u).card + 1) := by
      simp [hstars, List.map_map, Function.comp_def]
    have hsum_list : (S.toList.map (fun u : Fin n => (N u).card + 1)).sum =
        ∑ u ∈ S, ((N u).card + 1) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hmap, hsum_list, Finset.sum_add_distrib,
        hsum_N, Finset.sum_const, smul_eq_mul, mul_one, hS_card]
  have hlen_tot : r2.1.length ≤ s := by
    have hwsA_len : wsA.length = A.card := by simp [hwsA]
    have hCg_sz' : Cg.gates.length ≤ c := hCg_sz
    omega
  refine ⟨⟨r2.1, r2.2⟩, hok2, hlen_tot, ?_⟩
  intro x
  obtain ⟨hpres1, hval1⟩ := hev1 (List.ofFn x) (by simp)
  obtain ⟨_, hval2⟩ := hev2 (List.ofFn x) (by simp)
  show (wiresFrom r2.1 (List.ofFn x)).getD r2.2 false = forestFun G A g x
  rw [hval2, hval1, hgs0_eval x]
  have hwire_in : ∀ u : Fin n, (wiresFrom gs0 (List.ofFn x)).getD (u : ℕ) false =
      x (Fin.castAdd k u) := by
    intro u
    rw [wiresFrom_getD_lt _ _ _ (by simp; omega), ofFn_getD_lt _ _ _ (by omega)]
    rfl
  have hwire_r1 : ∀ u : Fin n, (wiresFrom r1.1 (List.ofFn x)).getD (u : ℕ) false =
      x (Fin.castAdd k u) := by
    intro u
    rw [hpres1 (u : ℕ) (by omega), hwire_in u]
  have hA_eq : wsA.any (fun w => (wiresFrom r1.1 (List.ofFn x)).getD w false) =
      decide (∃ a ∈ A, x (Fin.castAdd k a) = true) := by
    apply Bool.eq_iff_iff.2
    simp only [hwsA, List.any_map, List.any_eq_true, Function.comp_apply, Finset.mem_toList,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, h⟩; rw [hwire_r1 a] at h; exact ⟨a, ha, h⟩
    · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rw [hwire_r1 a]; exact h⟩
  have hS_eq : stars.any (fun p => (wiresFrom gs0 (List.ofFn x)).getD p.1 false &&
        p.2.any (fun v => (wiresFrom gs0 (List.ofFn x)).getD v false)) =
      decide (∃ u v : Fin n, G.Adj u v ∧ x (Fin.castAdd k u) = true ∧ x (Fin.castAdd k v) = true) := by
    apply Bool.eq_iff_iff.2
    simp only [hstars, List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true,
      Finset.mem_toList, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, hux, v, hv, hvx⟩
      rw [hwire_in u] at hux
      rw [hwire_in v] at hvx
      exact ⟨u, v, (Finset.mem_filter.1 hv).2.1, hux, hvx⟩
    · rintro ⟨u, v, huv, hux, hvx⟩
      rcases hS_vc u v huv with hu | hv
      · by_cases hvu : v ∈ S ∧ v < u
        · exact ⟨v, hvu.1, by rw [hwire_in v]; exact hvx,
            u, Finset.mem_filter.2 ⟨Finset.mem_univ u, huv.symm, fun _ => hvu.2⟩,
            by rw [hwire_in u]; exact hux⟩
        · refine ⟨u, hu, by rw [hwire_in u]; exact hux,
            v, Finset.mem_filter.2 ⟨Finset.mem_univ v, huv, fun hv' => ?_⟩,
            by rw [hwire_in v]; exact hvx⟩
          rcases lt_trichotomy u v with h | h | h
          · exact h
          · exact absurd h huv.ne
          · exact absurd ⟨hv', h⟩ hvu
      · by_cases huv_lt : u ∈ S ∧ u < v
        · exact ⟨u, huv_lt.1, by rw [hwire_in u]; exact hux,
            v, Finset.mem_filter.2 ⟨Finset.mem_univ v, huv, fun _ => huv_lt.2⟩,
            by rw [hwire_in v]; exact hvx⟩
        · refine ⟨v, hv, by rw [hwire_in v]; exact hvx,
            u, Finset.mem_filter.2 ⟨Finset.mem_univ u, huv.symm, fun hu' => ?_⟩,
            by rw [hwire_in u]; exact hux⟩
          rcases lt_trichotomy v u with h | h | h
          · exact h
          · exact absurd h huv.ne.symm
          · exact absurd ⟨hu', h⟩ huv_lt
  rw [hA_eq, hS_eq]
  apply Bool.eq_iff_iff.2
  simp only [forestFun, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  · rintro ((h | h) | h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)

theorem bound :
    ∀ (n k c t s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (g : (Fin k → Bool) → Bool), G.IsAcyclic → (∀ a ∈ A, ∀ v : Fin n, ¬ G.Adj a v) → (A.Nonempty ∨ ∃ u v : Fin n, G.Adj u v) → (∃ y y' : Fin k → Bool, g y ≠ g y') → (∀ r : ℕ, PEqualNP.MetaComplexity.HasCircuitSize k g r ↔ c ≤ r) → (∃ S : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card = t) → (∀ S : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) → t ≤ S.card) → (PEqualNP.MetaComplexity.HasCircuitSize (n + k) (fun x : Fin (n + k) → Bool => decide ((∃ a ∈ A, x (Fin.castAdd k a) = true) ∨ ∃ u v : Fin n, G.Adj u v ∧ x (Fin.castAdd k u) = true ∧ x (Fin.castAdd k v) = true) || g (fun j : Fin k => x (Fin.natAdd n j))) s ↔ A.card + G.edgeFinset.card + t + c ≤ s) := by
  intro n k c t s G _ A g hAcyc hA_iso _ hg_nc hg_sz hvc_ex hvc_min
  exact ⟨lower_bound_aux hg_nc hg_sz s G A hAcyc hA_iso ⟨hvc_ex, hvc_min⟩,
    upper_bound_aux G A g hg_nc hg_sz hvc_ex⟩

end Independent

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.MetaComplexity
open scoped Classical

private abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

private theorem realizable {n : ℕ} (f : Fn n) : ∃ s, HasCircuitSize n f s :=
  ⟨_, Shannon.hasCircuitSize_all n f⟩

private noncomputable def cost {n : ℕ} (f : Fn n) : ℕ := by
  classical exact Nat.find (realizable f)

private theorem attained {n : ℕ} (f : Fn n) : HasCircuitSize n f (cost f) := by
  classical exact Nat.find_spec (realizable f)

private theorem size_iff {n s : ℕ} {f : Fn n} : HasCircuitSize n f s ↔ cost f ≤ s := by
  classical
  constructor
  · exact Nat.find_min' (realizable f)
  · rintro h
    obtain ⟨C, hC, hm, he⟩ := attained f
    exact ⟨C, hC, hm.trans h, he⟩

private theorem projection {n m : ℕ} {f : Fn n} {g : Fn m} (p : Fin n → Fin m)
    (h : ∀ x, g x = f (x ∘ p)) : cost g ≤ cost f := by
  apply size_iff.mp
  rw [show g = (fun x => f (x ∘ p)) from funext h]
  exact ForestUpper.Gap548Circuit.relabel_size p f _ (attained f)

private abbrev Cover := @PEqualNP.MetaComplexity.CoverPromise.IsVertexCover

private theorem coverExists {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ t, ∃ S : Finset (Fin n), Cover G S ∧ S.card = t :=
  ⟨_, Finset.univ, fun _ _ _ => Or.inl (Finset.mem_univ _), rfl⟩

private noncomputable def tau {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact Nat.find (coverExists G)

private theorem minCover {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), Cover G S ∧ S.card = tau G := by
  classical exact Nat.find_spec (coverExists G)

private theorem coverLower {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : Cover G S) : tau G ≤ S.card := by
  classical exact Nat.find_min' (coverExists G) ⟨S, h, rfl⟩

private def eligible {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∃ S : Finset (Fin n), Cover G S ∧ S.card = tau G ∧ r ∈ S

private noncomputable def edgeTest {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Bool :=
  @decide (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) (Classical.propDecidable _)

private def base {n : ℕ} (g : (Fin n → Bool) → Bool → Bool) : Fn (n + 1) :=
  fun x => g (fun i => x i.castSucc) (x (Fin.last n))

private def pendant {n : ℕ} (g : (Fin n → Bool) → Bool → Bool) : Fn (n + 1 + 1) :=
  fun x => base g (fun i => x i.castSucc) || (x (Fin.last n).castSucc && x (Fin.last (n + 1)))

private noncomputable def joined {n k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (g : (Fin n → Bool) → Bool → Bool) : Fn (n + (k + 1)) :=
  fun x => g (fun i => x (Fin.castAdd (k+1) i)) (x (Fin.natAdd n 0)) ||
    edgeTest G (fun i => x (Fin.natAdd n i))

private theorem single {n k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj]
    (g : (Fin n → Bool) → Bool → Bool) (ha : G.IsAcyclic)
    (h1 : ∃ y b, g y b = true) (h0 : ∀ b, ∃ y, g y b = false) :
    (if eligible G 0 then
      cost (joined G g) + 2 = G.edgeFinset.card + tau G + cost (pendant g)
    else cost (joined G g) = G.edgeFinset.card + tau G + cost (base g)) := by
  classical
  obtain ⟨y, b, hy⟩ := h1
  obtain ⟨z, hz⟩ := h0 false
  have nc : ∃ y y' b b', g y b ≠ g y' b' :=
    ⟨y, z, b, false, by simp [hy, hz]⟩
  have ext (x : Fin n → Bool) (b : Bool) :
      base g (Fin.snoc x b) = g x b := by simp [base, Fin.snoc]
  have baseNc : ∃ x x', base g x ≠ base g x' :=
    ⟨Fin.snoc y b, Fin.snoc z false, by simp only [ext, hy, hz]; decide⟩
  obtain ⟨w, hw⟩ := h0 true
  have witness : ∃ x, x (Fin.last n) = true ∧ base g x = false :=
    ⟨Fin.snoc w true, Fin.snoc_last .., (ext ..).trans hw⟩
  have pdUp : cost (pendant g) ≤ cost (base g) + 2 :=
    size_iff.mp (PendantUpper.bound _ _ _ (Fin.last n) (attained (base g)))
  obtain ⟨v, hv, hv'⟩ := PendantLower.bound _ _ _ (Fin.last n) baseNc witness
    (attained (pendant g))
  have pdLow := size_iff.mp hv'
  have unwrap : ∀ x : Fin (n + ((k + 1) + 0)) → Bool,
      (g (fun i => x (Fin.castAdd ((k + 1) + 0) i)) (x (Fin.natAdd n (Fin.castAdd 0 0))) ||
       decide (∃ u v, G.Adj u v ∧ x (Fin.natAdd n (Fin.castAdd 0 u)) = true ∧
           x (Fin.natAdd n (Fin.castAdd 0 v)) = true) ||
       decide (∃ i : Fin 0, x (Fin.natAdd n (Fin.natAdd (k + 1) i)) = true)) = joined G g x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [joined, edgeTest]
  have U := ForestUpper.bound n k 0 G g
  have D := ForestLower.bound n k 0 G g ha nc (h0 false) (h0 true)
    (cost (joined G g)) (by simpa only [unwrap] using attained (joined G g))
  simp only [Nat.zero_add] at D
  split
  · rename_i good
    obtain ⟨S, hs, hsz, hr⟩ := good
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hr⟩
    have app := (U S (cost (base g)) (cost (pendant g)) nc (h0 false) (h0 true) hs).2
       hr (attained (pendant g))
    have bound := app (G.edgeFinset.card + tau G + cost (pendant g) - 2) (by omega)
    simp only [unwrap] at bound
    have up : cost (joined G g) ≤ _ := size_iff.mp bound
    rcases D with ⟨A, a, ca, _, H, lim⟩ | ⟨A, a, ca, _, H, lim⟩
    · have := coverLower ca
      have V : cost (base g) ≤ a := size_iff.mp H
      omega
    · have := coverLower ca
      have V : cost (pendant g) ≤ a := size_iff.mp H
      omega
  · rename_i bad
    obtain ⟨S, hs, hsz⟩ := minCover G
    have hr : (0 : Fin (k+1)) ∉ S := fun h => bad ⟨S, hs, hsz, h⟩
    have bound := (U S (cost (base g)) (cost (pendant g)) nc (h0 false) (h0 true) hs).1
      hr (attained (base g))
    simp only [unwrap, Nat.zero_add] at bound
    have up : cost (joined G g) ≤ _ := size_iff.mp bound
    rcases D with ⟨A, a, ca, _, H, lim⟩ | ⟨A, a, ca, hrA, H, lim⟩
    · have := coverLower ca
      have V : cost (base g) ≤ a := size_iff.mp H
      omega
    · have ne : A.card ≠ tau G := fun h => bad ⟨A, ca, h, hrA⟩
      have := coverLower ca
      have V : cost (pendant g) ≤ a := size_iff.mp H
      omega

private def part {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∈ U ∧ j ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun i h => G.loopless.irrefl i h.1⟩

private def Closed {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  ∀ ⦃i j⦄, G.Adj i j → (i ∈ U ↔ j ∈ U)

private theorem closed_compl {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (h : Closed G U) : Closed G Uᶜ := by
  intro i j e
  simpa only [Finset.mem_compl] using (h e).not

private theorem coverPart {n : ℕ} {G : SimpleGraph (Fin n)} {U A : Finset (Fin n)}
    (h : Cover G A) : Cover (part G U) (A ∩ U) := by
  intro i j e
  rcases h i j e.1 with hi | hj
  · exact .inl (Finset.mem_inter.mpr ⟨hi, e.2.1⟩)
  · exact .inr (Finset.mem_inter.mpr ⟨hj, e.2.2⟩)

private theorem coversJoin {n : ℕ} {G : SimpleGraph (Fin n)} {U A B : Finset (Fin n)}
    (cl : Closed G U) (ha : Cover (part G U) A) (hb : Cover (part G Uᶜ) B) :
    Cover G (A ∪ B) := by
  intro i j e
  by_cases hi : i ∈ U
  · rcases ha i j ⟨e, hi, (cl e).mp hi⟩ with a | b
    · exact .inl (Finset.mem_union_left _ a)
    · exact .inr (Finset.mem_union_left _ b)
  · rcases hb i j ⟨e, Finset.mem_compl.mpr hi, Finset.mem_compl.mpr (hi ∘ (cl e).mpr)⟩ with a | b
    · exact .inl (Finset.mem_union_right _ a)
    · exact .inr (Finset.mem_union_right _ b)

private theorem splitCount {n : ℕ} (A U : Finset (Fin n)) :
    (A ∩ U).card + (A ∩ Uᶜ).card = A.card := by
  rw [show A ∩ Uᶜ = A \ U by ext; simp]
  exact Finset.card_inter_add_card_sdiff A U

private theorem splitTau {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} (cl : Closed G U) :
    tau G = tau (part G U) + tau (part G Uᶜ) := by
  obtain ⟨C, hc, hcm⟩ := minCover G
  obtain ⟨A, ha, ham⟩ := minCover (part G U)
  obtain ⟨B, hb, hbm⟩ := minCover (part G Uᶜ)
  have h1 := coverLower (coverPart (U := U) hc)
  have h2 := coverLower (coverPart (U := Uᶜ) hc)
  have h3 := splitCount C U
  have h4 := coverLower (coversJoin cl ha hb)
  have h5 := Finset.card_union_le A B
  omega

private theorem splitEligible {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {r : Fin n} (cl : Closed G U) (hr : r ∈ U) : eligible G r ↔ eligible (part G U) r := by
  have tot := splitTau cl
  constructor
  · rintro ⟨A, ha, hsz, hra⟩
    have h1 := coverLower (coverPart (U := U) ha)
    have h2 := coverLower (coverPart (U := Uᶜ) ha)
    have h3 := splitCount A U
    exact ⟨A ∩ U, coverPart ha, by omega, Finset.mem_inter.mpr ⟨hra, hr⟩⟩
  · rintro ⟨A, ha, ham, hra⟩
    obtain ⟨B, hb, hbm⟩ := minCover (part G Uᶜ)
    have cov := coversJoin cl ha hb
    have h1 := coverLower cov
    have h2 := Finset.card_union_le A B
    exact ⟨A ∪ B, cov, by omega, Finset.mem_union_left _ hra⟩

private noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) := G.edgeFinset.card

private theorem edges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    edges G = G.edgeFinset.card := by
  unfold edges
  apply congrArg Finset.card
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

private theorem splitEdges {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (cl : Closed G U) : edges G = edges (part G U) + edges (part G Uᶜ) := by
  classical
  have union : G.edgeFinset = (part G U).edgeFinset ∪ (part G Uᶜ).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change G.Adj i j ↔ (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∨ (G.Adj i j ∧ i ∈ Uᶜ ∧ j ∈ Uᶜ)
      simp only [Finset.mem_compl]
      constructor
      · intro e
        by_cases a : i ∈ U
        · exact .inl ⟨e, a, (cl e).mp a⟩
        · exact .inr ⟨e, a, a ∘ (cl e).mpr⟩
      · exact fun h => h.elim And.left And.left
  have dis : Disjoint (part G U).edgeFinset (part G Uᶜ).edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun a b => (Finset.mem_compl.mp b.2.1) a.2.1
  rw [edges_eq G, union, Finset.card_union_of_disjoint dis, edges_eq, edges_eq]

private theorem edgeTest_true {n : ℕ} {G : SimpleGraph (Fin n)} {x} :
    edgeTest G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem edgeTest_split {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (cl : Closed G U) (x : Fin n → Bool) :
    edgeTest G x = (edgeTest (part G U) x || edgeTest (part G Uᶜ) x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, edgeTest_true]
  constructor
  · rintro ⟨i,j,e,hi,hj⟩
    by_cases h : i ∈ U
    · exact .inl ⟨i,j,⟨e,h,(cl e).mp h⟩,hi,hj⟩
    · exact .inr ⟨i,j,⟨e,Finset.mem_compl.mpr h,Finset.mem_compl.mpr (h ∘ (cl e).mpr)⟩,hi,hj⟩
  · rintro (⟨i,j,e,hi,hj⟩ | ⟨i,j,e,hi,hj⟩) <;> exact ⟨i,j,e.1,hi,hj⟩

private theorem isoCover {n m : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin m)}
    (e : G ≃g K) {A : Finset (Fin n)} (ca : Cover G A) : Cover K (A.map e.toEquiv.toEmbedding) := by
  intro i j h
  rcases ca _ _ (e.symm.map_adj_iff.mpr h) with hi | hj
  · exact .inl (Finset.mem_map.mpr ⟨_,hi,e.apply_symm_apply i⟩)
  · exact .inr (Finset.mem_map.mpr ⟨_,hj,e.apply_symm_apply j⟩)

private theorem isoTau {n m : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin m)}
    (e : G ≃g K) : tau G = tau K := by
  obtain ⟨A, ca, ha⟩ := minCover G
  obtain ⟨B, cb, hb⟩ := minCover K
  have h1 := coverLower (isoCover e ca)
  have h2 := coverLower (isoCover e.symm cb)
  simp only [Finset.card_map] at h1 h2
  omega

private theorem isoEligibleFwd {n m : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin m)}
    (e : G ≃g K) {r : Fin n} (h : eligible G r) : eligible K (e r) := by
  obtain ⟨A, ca, ha, hr⟩ := h
  exact ⟨_, isoCover e ca, (Finset.card_map _).trans (ha.trans (isoTau e)),
    Finset.mem_map.mpr ⟨r,hr,rfl⟩⟩

private theorem isoEdge {n m : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin m)}
    (e : G ≃g K) (x : Fin m → Bool) : edgeTest K x = edgeTest G (x ∘ e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeTest_true]
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨e.symm i, e.symm j, e.symm.map_adj_iff.mpr h, by simpa using hi, by simpa using hj⟩
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨e i,e j,e.map_adj_iff.mpr h,hi,hj⟩

private abbrev left {n m : ℕ} (z : Fin (n+m) → Bool) (i : Fin n) := z (Fin.castAdd m i)
private abbrev right {n m : ℕ} (z : Fin (n+m) → Bool) (j : Fin m) := z (Fin.natAdd n j)
private theorem lcomp {a b t : ℕ} (z : Fin t → Bool) (p : Fin a → Fin t) (q : Fin b → Fin t) :
    @left a b (z ∘ Fin.append p q) = z ∘ p := by
  funext i
  exact congrArg z (Fin.append_left p q i)

private theorem rcomp {a b t : ℕ} (z : Fin t → Bool) (p : Fin a → Fin t) (q : Fin b → Fin t) :
    @right a b (z ∘ Fin.append p q) = z ∘ q := by
  funext i
  exact congrArg z (Fin.append_right p q i)

private theorem lpair {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    @left a b (Fin.append x y) = x := funext (Fin.append_left x y)

private theorem rpair {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    @right a b (Fin.append x y) = y := funext (Fin.append_right x y)

private abbrev PairFn (n : ℕ) := (Fin n → Bool) → (Fin n → Bool) → Bool
private def packed {n : ℕ} (H : PairFn n) : Fn (n+n) := fun z => H (left z) (right z)

private noncomputable def joinedAt {m n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (h : (Fin m → Bool) → Bool → Bool) : Fn (m+n) :=
  fun z => h (left z) (right z r) || edgeTest G (right z)

private theorem singleAt {m n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (h : (Fin m → Bool) → Bool → Bool) (ha : G.IsAcyclic)
    (h1 : ∃ y b, h y b = true) (h0 : ∀ b, ∃ y, h y b = false) :
    (if eligible G r then
      cost (joinedAt G r h) + 2 = edges G + tau G + cost (pendant h)
    else cost (joinedAt G r h) = edges G + tau G + cost (base h)) := by
  classical
  cases n with
  | zero => exact Fin.elim0 r
  | succ k =>
    let p := Equiv.swap (0 : Fin (k+1)) r
    let J := G.comap p
    let e : J ≃g G := SimpleGraph.Iso.comap p G
    have er : e 0 = r := by change p 0 = r; exact Equiv.swap_apply_left (0 : Fin (k+1)) r
    have ej : eligible J 0 ↔ eligible G r := by
      rw [← er]
      exact ⟨isoEligibleFwd e, fun a => by simpa using isoEligibleFwd e.symm a⟩
    have ce : cost (joined J h) = cost (joinedAt G r h) := by
      apply le_antisymm
      · apply projection (Fin.append (Fin.castAdd _) (fun i => Fin.natAdd m (e.symm i)))
        intro z
        simp only [joined, joinedAt, lcomp, rcomp, right, Function.comp_apply,
          Fin.append_right]
        rw [← er, e.symm_apply_apply]
        congr 1
        exact isoEdge e.symm _
      · apply projection (Fin.append (Fin.castAdd _) (fun i => Fin.natAdd m (e i)))
        intro z
        simp only [joined, joinedAt, right, Function.comp_apply, Fin.append_left,
          Fin.append_right, er]
        congr 1
        exact isoEdge e _
    have frame := single J h (SimpleGraph.IsAcyclic.comap e.toHom e.injective ha) h1 h0
    have ed : J.edgeFinset.card = edges G := e.card_edgeFinset_eq.trans (edges_eq G).symm
    simpa only [ej, ce, ed, isoTau e] using frame

private def rootArg {n : ℕ} (H : PairFn n) (r : Fin n) (z : Fin (n+n) → Bool) (b : Bool) :=
  H (Function.update (left z) r b) (right z)

private def addPend {n : ℕ} (H : PairFn n) (r : Fin n) : PairFn n :=
  fun x y => H x y || (x r && y r)

private def Local {n : ℕ} (H : PairFn n) (U : Finset (Fin n)) (r : Fin n) :=
  ∀ x y x' y', (∀ i, i ∉ U ∨ i = r → x i = x' i) →
    (∀ i, i ≠ r → y i = y' i) → H x y = H x' y'

private theorem basePrice {n : ℕ} (H : PairFn n) (r : Fin n) :
    cost (base (rootArg H r)) = cost (packed H) := by
  classical
  let m := n+n
  let L : Fin n → Fin m := Fin.castAdd n
  let R : Fin n → Fin m := Fin.natAdd n
  apply le_antisymm
  · let p : Fin m → Fin (m+1) := Fin.append
      (fun i => if i = r then Fin.last m else (L i).castSucc) (fun i => (R i).castSucc)
    apply projection p
    intro z
    unfold base rootArg packed
    congr 1
    · funext i
      by_cases ei : i = r <;> simp [p, left, L, m, ei, Function.update, Function.comp_apply]
    · funext i
      simp only [p, right, R, m, Function.comp_apply, Fin.append_right]
  · let p : Fin (m+1) → Fin m := Fin.lastCases (L r) id
    apply projection p
    intro z
    simp [p, base, rootArg, packed, L, m]

private theorem pendPrice {n : ℕ} {H : PairFn n} {r : Fin n} {U : Finset (Fin n)}
    (loc : Local H U r) : cost (pendant (rootArg H r)) = cost (packed (addPend H r)) := by
  classical
  let m := n+n
  let L : Fin n → Fin m := Fin.castAdd n
  let R : Fin n → Fin m := Fin.natAdd n
  apply le_antisymm
  · let p : Fin m → Fin (m+1+1) := Fin.append
      (fun i => if i = r then (Fin.last m).castSucc else (L i).castSucc.castSucc)
      (fun i => if i = r then Fin.last (m+1) else (R i).castSucc.castSucc)
    apply projection p
    intro z
    unfold pendant base rootArg packed addPend
    congr 1
    · apply loc
      · intro i _
        by_cases ei : i = r <;> simp [p, left, L, m, ei, Function.update, Function.comp_apply]
      · intro i ei
        simp only [p, right, R, m, ei, Function.comp_apply, Fin.append_right, ite_false]
    · simp only [p, left, right, m, Function.comp_apply, Fin.append_left, Fin.append_right, ite_true]
  · let p : Fin (m+1+1) → Fin m := Fin.lastCases (R r) (Fin.lastCases (L r) id)
    apply projection p
    intro z
    simp [p, packed, addPend, pendant, base, rootArg, left, right, L, R, m]

private theorem part_agree {n : ℕ} (T : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {x x' : Fin n → Bool} (h : ∀ i ∈ U, x i = x' i) :
    edgeTest (part T U) x = edgeTest (part T U) x' := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeTest_true]
  constructor <;> rintro ⟨i,j,e,hi,hj⟩ <;> refine ⟨i,j,e,?_,?_⟩
  · exact (h i e.2.1).symm.trans hi
  · exact (h j e.2.2).symm.trans hj
  · exact (h i e.2.1).trans hi
  · exact (h j e.2.2).trans hj

private theorem joinPrice {n : ℕ} (T : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {r : Fin n} {H : PairFn n} (hr : r ∈ U) (loc : Local H U r) :
    cost (joinedAt (part T U) r (rootArg H r)) =
      cost (packed (fun x y => H x y || edgeTest (part T U) x)) := by
  classical
  let m := n+n
  let L : Fin n → Fin m := Fin.castAdd n
  let R : Fin n → Fin m := Fin.natAdd n
  apply le_antisymm
  · let p : Fin m → Fin (m+n) := Fin.append
      (fun i => if i ∈ U then Fin.natAdd m i else Fin.castAdd n (L i))
      (fun i => Fin.castAdd n (R i))
    apply projection p
    intro z
    unfold joinedAt rootArg packed
    congr 1
    · apply loc
      · intro i hi
        rcases hi with hi | rfl
        · have ne : i ≠ r := fun e => hi (e ▸ hr)
          simp [p, left, m, L, hi, ne, Function.update, Function.comp_apply]
        · simp [p, left, right, m, hr, Function.comp_apply]
      · intro i _
        simp only [p, left, right, m, R, Function.comp_apply, Fin.append_right]
    · apply part_agree
      intro i hi
      simp [p, left, right, m, hi, Function.comp_apply]
  · let p : Fin (m+n) → Fin m := Fin.append id L
    apply projection p
    intro z
    dsimp only [p, packed, joinedAt, rootArg, left, right, L, m, Function.comp_apply]
    simp only [lcomp, rcomp, Function.comp_id, Fin.append_right]
    exact congrArg (fun x => H x (right z) || edgeTest (part T U) (left z)) (Function.update_eq_self ..).symm

private def Isolated {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) := ∀ j, ¬ G.Adj i j

private def Supports {n : ℕ} (T : SimpleGraph (Fin n)) (R : Finset (Fin n)) (F : PairFn n) :=
  ∀ x y x' y', (∀ i, i ∈ R ∨ Isolated T i → x i = x' i) →
    (∀ i, i ∉ R → y i = y' i) → F x y = F x' y'

private theorem edge_agree {n : ℕ} (T : SimpleGraph (Fin n)) {x x' : Fin n → Bool}
    (h : ∀ i, ¬ Isolated T i → x i = x' i) : edgeTest T x = edgeTest T x' := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeTest_true]
  constructor <;> rintro ⟨i,j,e,hi,hj⟩ <;> refine ⟨i,j,e,?_,?_⟩
  · exact (h i (fun hiso => hiso _ e)).symm.trans hi
  · exact (h j (fun hiso => hiso _ e.symm)).symm.trans hj
  · exact (h i (fun hiso => hiso _ e)).trans hi
  · exact (h j (fun hiso => hiso _ e.symm)).trans hj

private noncomputable def withEdges {n : ℕ} (F : PairFn n) (T : SimpleGraph (Fin n)) : PairFn n :=
  fun x y => F x y || edgeTest T x

private theorem noRoots {n : ℕ} (T : SimpleGraph (Fin n)) (F : PairFn n)
    (ha : T.IsAcyclic) (supp : Supports T ∅ F) (h1 : ∃ x y, F x y = true)
    (h0 : ∃ x y, F x y = false) :
    cost (packed (withEdges F T)) = edges T + tau T + cost (packed F) := by
  classical
  by_cases has : ∃ i j, T.Adj i j
  · let E : Fn (n+(n+n)) := fun z => edgeTest T (left z) || packed F (right z)
    have ce : cost (packed (withEdges F T)) = cost E := by
      apply le_antisymm
      · apply projection (Fin.append (Fin.castAdd n) id)
        intro z
        dsimp only [E, packed, withEdges, left, right, Function.comp_apply]
        simp only [lcomp, rcomp, Function.comp_id, Bool.or_comm]
        rfl
      · let p : Fin (n+n) → Fin (n+(n+n)) := Fin.append
          (fun i => if Isolated T i then Fin.natAdd n (Fin.castAdd n i) else Fin.castAdd (n+n) i)
          (fun i => Fin.natAdd n (Fin.natAdd n i))
        apply projection p
        intro z
        change (edgeTest T (left z) || F (left (right z)) (right (right z))) =
          (F (left (z ∘ p)) (right (z ∘ p)) || edgeTest T (left (z ∘ p)))
        rw [Bool.or_comm]
        congr 1
        · apply supp
          · intro i hi
            have iso : Isolated T i := hi.resolve_left (Finset.notMem_empty i)
            simp only [p, left, right, Function.comp_apply, Fin.append_left, ite_eq_left iso]
          · intro i _
            simp only [p, right, Function.comp_apply, Fin.append_right]
        · apply edge_agree
          intro i hi
          simp only [p, left, Function.comp_apply, Fin.append_left, ite_eq_right hi]
    obtain ⟨x,y,hy⟩ := h1
    obtain ⟨x',y',hy'⟩ := h0
    have nc : ∃ z z', packed F z ≠ packed F z' :=
      ⟨Fin.append x y, Fin.append x' y', by
        simpa only [packed, lpair, rpair, hy, hy'] using (by decide : true ≠ false)⟩
    have iffE (s : ℕ) : HasCircuitSize _ E s ↔ T.edgeFinset.card + tau T + cost (packed F) ≤ s := by
      have localBound := Independent.bound n (n+n) (cost (packed F)) (tau T) s T ∅
        (packed F) ha (by simp) (.inr has) nc (fun _ => size_iff) (minCover T)
        (fun _ h => coverLower h)
      have eqf : (fun z : Fin (n+(n+n)) → Bool => decide
          ((∃ a ∈ (∅ : Finset (Fin n)), z (Fin.castAdd (n+n) a) = true) ∨
          ∃ u v, T.Adj u v ∧ z (Fin.castAdd (n+n) u) = true ∧ z (Fin.castAdd (n+n) v) = true) ||
          packed F (fun j => z (Fin.natAdd n j))) = E := by
        funext z
        apply Bool.eq_iff_iff.mpr
        simp [E, edgeTest, left]
      simpa only [eqf, Finset.card_empty, Nat.zero_add] using localBound
    rw [ce, edges_eq T]
    exact Nat.le_antisymm (size_iff.mp ((iffE _).mpr le_rfl)) ((iffE _).mp (attained E))
  · have ht : T = ⊥ := by
      ext i j
      exact iff_of_false (fun h => has ⟨i,j,h⟩) (by simp)
    subst T
    have emptyCov : Cover (⊥ : SimpleGraph (Fin n)) ∅ := by intro i j h; cases h
    have t0 := coverLower emptyCov
    have e0 : edges (⊥ : SimpleGraph (Fin n)) = 0 := by simp [edges]
    have eq : withEdges F ⊥ = F := by funext x y; simp [withEdges, edgeTest]
    simp only [Finset.card_empty, Nat.le_zero] at t0
    simp [eq, t0, e0]

private noncomputable def withP {n : ℕ} (F : PairFn n) (S : Finset (Fin n)) : PairFn n :=
  fun x y => F x y || decide (∃ r ∈ S, x r = true ∧ y r = true)

private theorem withP_insert {n : ℕ} (F : PairFn n) (r : Fin n) (S : Finset (Fin n)) :
    withP F (insert r S) = withP (addPend F r) S := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp [withP, addPend, Bool.or_assoc]

private theorem part_le {n : ℕ} (T : SimpleGraph (Fin n)) (U : Finset (Fin n)) : part T U ≤ T :=
  fun _ _ e => e.1

private theorem part_isolated {n : ℕ} (T : SimpleGraph (Fin n)) {i : Fin n} {U : Finset (Fin n)}
    (h : i ∈ U) : Isolated (part T Uᶜ) i :=
  fun _ e => Finset.mem_compl.mp e.2.1 h

private noncomputable def component {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => T.Reachable r i ∧ (i = r ∨ ¬ Isolated T i))

private theorem mem_component {n : ℕ} {T : SimpleGraph (Fin n)} {r i : Fin n} :
    i ∈ component T r ↔ T.Reachable r i ∧ (i = r ∨ ¬ Isolated T i) := by
  simp [component]

private theorem component_closed {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) :
    Closed T (component T r) := by
  intro i j e
  simp only [mem_component]
  exact ⟨fun h => ⟨h.1.trans e.reachable, .inr (fun iso => iso i e.symm)⟩,
    fun h => ⟨h.1.trans e.symm.reachable, .inr (fun iso => iso j e)⟩⟩

private def Separated {n : ℕ} (T : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  ∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r'

private def Zeros {n : ℕ} (R : Finset (Fin n)) (F : PairFn n) :=
  ∀ i ∈ R, ∀ b : Bool, ∃ x y, x i = b ∧ F x y = false

private theorem sparse_zero {n : ℕ} {T : SimpleGraph (Fin n)} {R : Finset (Fin n)} {F : PairFn n}
    (sep : Separated T R) (supp : Supports T R F) (D : SimpleGraph (Fin n)) (sub : D ≤ T)
    {r : Fin n} (hr : r ∈ R) (b : Bool) (zero : Zeros R F) :
    ∃ x y, x r = b ∧ withEdges F D x y = false := by
  classical
  obtain ⟨x,y,hb,hf⟩ := zero r hr b
  let z (i : Fin n) : Bool := if i ∈ R ∨ Isolated T i then x i else false
  have eq : F z y = F x y := supp _ _ _ _ (fun i hi => by simp [z,hi]) (fun _ _ => rfl)
  have ed : edgeTest D z = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,j,e,hi,hj⟩ := edgeTest_true.mp bad
    have ij := sub e
    have rootOf {v : Fin n} (nz : ¬ Isolated T v) (on : z v = true) : v ∈ R := by
      by_contra h
      simp [z,h,nz] at on
    exact ij.ne (sep i (rootOf (fun iso => iso j ij) hi) j
      (rootOf (fun iso => iso i ij.symm) hj) ij.reachable)
  refine ⟨z,y,?_,?_⟩
  · simpa [z,hr] using hb
  · simp [withEdges, eq, hf, ed]

private theorem component_step {n : ℕ} {T : SimpleGraph (Fin n)} {R : Finset (Fin n)}
    {F : PairFn n} (ha : T.IsAcyclic) (sep : Separated T R) (supp : Supports T R F)
    (one : ∃ x y, F x y = true) (zero : Zeros R F) {r : Fin n} (hr : r ∈ R) :
    let U := component T r
    let K := part T U
    let D := part T Uᶜ
    (if eligible K r then
      cost (packed (withEdges F T)) + 2 = edges K + tau K + cost (packed (withEdges (addPend F r) D))
    else cost (packed (withEdges F T)) = edges K + tau K + cost (packed (withEdges F D))) := by
  classical
  dsimp only
  let U := component T r
  let K := part T U
  let D := part T Uᶜ
  let H := withEdges F D
  have ru : r ∈ U := mem_component.mpr ⟨.rfl, .inl rfl⟩
  have cl : Closed T U := component_closed T r
  have loc : Local H U r := by
    intro x y x' y' hx hy
    have hf : F x y = F x' y' := by
      apply supp
      · intro i hi
        by_cases iu : i ∈ U
        · have m := mem_component.mp iu
          rcases hi with ri | iso
          · exact hx i (.inr (sep r hr i ri m.1).symm)
          · exact hx i (.inr (m.2.resolve_right (fun h => h iso)))
        · exact hx i (.inl iu)
      · intro i hi
        exact hy i (fun eq => hi (eq ▸ hr))
    have ed : edgeTest D x = edgeTest D x' :=
      part_agree T (fun i h => hx i (.inl (Finset.mem_compl.mp h)))
    exact congrArg₂ (· || ·) hf ed
  obtain ⟨x,y,hxy⟩ := one
  have hb1 : ∃ z b, rootArg H r z b = true := by
    refine ⟨Fin.append x y, x r, ?_⟩
    simp only [rootArg, lpair, rpair, Function.update_eq_self, H, withEdges, hxy, Bool.true_or]
  have hb0 : ∀ b, ∃ z, rootArg H r z b = false := by
    intro b
    obtain ⟨x,y,hb,hh⟩ := sparse_zero sep supp D (part_le T _) hr b zero
    refine ⟨Fin.append x y, ?_⟩
    simpa only [rootArg, lpair, rpair, ← hb, Function.update_eq_self] using hh
  have merged : withEdges H K = withEdges F T := by
    funext x y
    simp only [H, withEdges, edgeTest_split cl x]
    change (F x y || edgeTest D x || edgeTest K x) = (F x y || (edgeTest K x || edgeTest D x))
    ac_rfl
  have switched : addPend H r = withEdges (addPend F r) D := by
    funext x y
    simp only [H, addPend, withEdges]
    ac_rfl
  have jp : cost (joinedAt K r (rootArg H r)) = cost (packed (withEdges F T)) :=
    (joinPrice T ru loc).trans (congrArg (fun f => cost (packed f)) merged)
  have step := singleAt K r (rootArg H r) (ha.anti (part_le T U)) hb1 hb0
  simpa only [jp, pendPrice loc, basePrice, switched] using step

private theorem many {n : ℕ} (R : Finset (Fin n)) :
    ∀ (T : SimpleGraph (Fin n)) (F : PairFn n) (S : Finset (Fin n)),
    T.IsAcyclic → Separated T R → Supports T R F →
    (∃ x y, F x y = true) → (∃ x y, F x y = false) → Zeros R F →
    (∀ i, i ∈ S ↔ i ∈ R ∧ eligible T i) →
    cost (packed (withEdges F T)) + 2 * S.card =
      edges T + tau T + cost (packed (withP F S)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro T F S ha _ supp one none _ good
    have eS : S = ∅ := by ext i; simp [good i]
    have eF : withP F ∅ = F := by funext x y; simp [withP]
    simpa only [eS,eF,Finset.card_empty,Nat.mul_zero,Nat.add_zero] using noRoots T F ha supp one none
  | @insert r R hr ih =>
    intro T F S ha sep supp one none zs good
    let U := component T r
    let K := part T U
    let D := part T Uᶜ
    let F' := if r ∈ S then addPend F r else F
    have ru : r ∈ U := mem_component.mpr ⟨.rfl, .inl rfl⟩
    have cl : Closed T U := component_closed T r
    have rin : r ∈ insert r R := Finset.mem_insert_self ..
    have riso : Isolated D r := part_isolated T ru
    have eligibleRoot : eligible K r ↔ r ∈ S :=
      (splitEligible cl ru).symm.trans (by simp [good r])
    have away {v : Fin n} (hv : v ∈ R) : v ∈ Uᶜ := by
      apply Finset.mem_compl.mpr
      intro hu
      exact hr ((sep r rin v (Finset.mem_insert_of_mem hv) (mem_component.mp hu).1) ▸ hv)
    have good' (i : Fin n) : i ∈ S.erase r ↔ i ∈ R ∧ eligible D i := by
      rw [Finset.mem_erase, good i]
      constructor
      · rintro ⟨ne, hR, he⟩
        have hv := (Finset.mem_insert.mp hR).resolve_left ne
        exact ⟨hv, (splitEligible (closed_compl cl) (away hv)).mp he⟩
      · rintro ⟨hv,he⟩
        exact ⟨fun eq => hr (eq ▸ hv), Finset.mem_insert_of_mem hv,
          (splitEligible (closed_compl cl) (away hv)).mpr he⟩
    have supp' : Supports D R F' := by
      intro x y x' y' hx hy
      have hf : F x y = F x' y' := by
        apply supp
        · intro i hi
          rcases hi with hi | iso
          · rcases Finset.mem_insert.mp hi with eq | hv
            · exact hx i (.inr (eq ▸ riso))
            · exact hx i (.inl hv)
          · exact hx i (.inr (fun j e => iso j e.1))
        · exact fun i hi => hy i (fun h => hi (Finset.mem_insert_of_mem h))
      by_cases a : r ∈ S
      · simp only [F', ite_eq_left a, addPend, hf, hx r (.inr riso), hy r hr]
      · simpa only [F', ite_eq_right a] using hf
    have one' : ∃ x y, F' x y = true := by
      obtain ⟨x,y,h⟩ := one
      exact ⟨x,y,by by_cases a : r ∈ S <;> simp [F', a, addPend, h]⟩
    have adjust {x y} (hz : F x y = false) : F' x (Function.update y r false) = false := by
      have eq : F x (Function.update y r false) = F x y :=
        supp _ _ _ _ (fun _ _ => rfl) (fun i hv => Function.update_of_ne (fun (e : i = r) => hv (e ▸ rin)) ..)
      by_cases a : r ∈ S <;> simp [F', a, addPend, eq, hz]
    have none' : ∃ x y, F' x y = false := by
      obtain ⟨x,y,h⟩ := none
      exact ⟨x,_,adjust h⟩
    have zs' : Zeros R F' := by
      intro i hi b
      obtain ⟨x,y,hi',hf⟩ := zs i (Finset.mem_insert_of_mem hi) b
      exact ⟨x,_,hi',adjust hf⟩
    have sep' : Separated D R := fun i hi j hj reach => sep i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj) (reach.mono (part_le T _))
    have rest := ih D F' (S.erase r) (ha.anti (part_le T _)) sep' supp' one' none' zs' good'
    have edgeSum : edges T = edges K + edges D := splitEdges cl
    have tauSum : tau T = tau K + tau D := splitTau cl
    have step := component_step ha sep supp one zs rin
    change (if eligible K r then cost (packed (withEdges F T)) + 2 =
      edges K + tau K + cost (packed (withEdges (addPend F r) D))
      else cost (packed (withEdges F T)) = edges K + tau K + cost (packed (withEdges F D))) at step
    by_cases a : r ∈ S
    · have ok := eligibleRoot.mpr a
      rw [ite_eq_left ok] at step
      have card := Finset.card_erase_add_one a
      have feq : withP (addPend F r) (S.erase r) = withP F S :=
        (withP_insert F r (S.erase r)).symm.trans (by rw [Finset.insert_erase a])
      simp only [F', ite_eq_left a, feq] at rest
      omega
    · have bad : ¬eligible K r := fun e => a (eligibleRoot.mp e)
      rw [ite_eq_right bad] at step
      simp only [F', ite_eq_right a, Finset.erase_eq_of_notMem a] at rest
      omega

private theorem duplicate {n : ℕ} (f : Fn n) :
    cost (packed (fun x _ => f x)) = cost f := by
  apply le_antisymm
  · exact projection (Fin.castAdd n) (fun _ => rfl)
  · apply projection (Fin.append id id)
    intro x
    change f x = f (left (x ∘ Fin.append id id))
    rw [lcomp, Function.comp_id]

end PEqualNP.Outside.L_meta_560_aux

open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_560_aux in
theorem PEqualNP.Outside.L_meta_560 : (∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (R S : Finset (Fin N)) (g : (Fin N → Bool) → Bool) (t c : ℕ), T.IsAcyclic → (∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r') → (∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) → g x = g x') → (∃ x : Fin N → Bool, g x = true) → (∃ x : Fin N → Bool, g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ g x = false) → (∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t) → (∀ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C → t ≤ C.card) → (∀ r : Fin N, r ∈ S ↔ r ∈ R ∧ ∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t ∧ r ∈ C) → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool => g (fun i : Fin N => x (Fin.castAdd N i)) || decide (∃ r ∈ S, x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + t + c ≤ s + 2 * S.card)) := by

  classical
  intro N T inst R S g t c ha sep supp yes no on off existsMin minBound good hp s
  let F : PairFn N := fun x _ => g x
  have sf : Supports T R F := fun _ _ _ _ hx _ => supp _ _ hx
  have zf : Zeros R F := by
    intro i hi b
    cases b with
    | false =>
      obtain ⟨x,hx,hg⟩ := off i hi
      exact ⟨x, fun _ => false, hx, hg⟩
    | true =>
      obtain ⟨x,hx,hg⟩ := on i hi
      exact ⟨x, fun _ => false, hx, hg⟩
  obtain ⟨A, hA, hAt⟩ := existsMin
  obtain ⟨C, hC, hCt⟩ := minCover T
  have tval : tau T = t := (hAt ▸ coverLower hA).antisymm (hCt ▸ minBound C hC)
  have ge (i : Fin N) : i ∈ S ↔ i ∈ R ∧ eligible T i := by
    simpa only [eligible, tval] using good i
  obtain ⟨x,hx⟩ := yes
  obtain ⟨y,hy⟩ := no
  have sum := many R T F S ha sep sf ⟨x, fun _ => false,hx⟩
    ⟨y, fun _ => false,hy⟩ zf ge
  let f : Fn N := fun x => g x || edgeTest T x
  have reduced : cost (packed (withEdges F T)) = cost f := duplicate f
  have ph (q : ℕ) : HasCircuitSize (N+N) (packed (withP F S)) q ↔ c ≤ q := by
    exact hp q
  have cval : cost (packed (withP F S)) = c := Nat.le_antisymm
    (size_iff.mp ((ph c).mpr le_rfl)) ((ph _).mp (attained _))
  have feq : (fun x : Fin N → Bool => g x ||
      decide (∃ u v, T.Adj u v ∧ x u = true ∧ x v = true)) = f := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [f, edgeTest]
  rw [feq, size_iff]
  rw [reduced, edges_eq T, tval, cval] at sum
  omega
