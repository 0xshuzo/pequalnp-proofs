import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19062_aux

namespace P18183

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_stepWire_len (gs : List Gate) :
    ∀ xs : List Bool, (gs.foldl stepWire xs).length = xs.length + gs.length := by
  induction gs with
  | nil => intro xs; simp
  | cons g gs ih =>
      intro xs
      simp only [List.foldl_cons, List.length_cons, ih, stepWire, List.length_append, List.length_nil]
      omega

theorem foldl_stepWire_getD_lt (gs : List Gate) :
    ∀ (xs : List Bool) (i : ℕ), i < xs.length →
      (gs.foldl stepWire xs).getD i false = xs.getD i false := by
  induction gs with
  | nil => intro xs i _; rfl
  | cons g gs ih =>
      intro xs i hi
      simp only [List.foldl_cons]
      rw [ih (stepWire xs g) i (by simp [stepWire]; omega)]
      exact List.getD_append _ _ _ _ hi

theorem getD_append_add (p w : List Bool) (i : ℕ) :
    (p ++ w).getD (i + p.length) false = w.getD i false := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    rw [List.getD_eq_getElem _ _ hi]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_self (l : List Bool) (x : Bool) (n : ℕ) (h : l.length = n) :
    (l ++ [x]).getD n false = x := by
  subst h; simp

-- Helper: chain of OR gates over a list of wire indices of length >= 1.
-- Given base index `base` (current wire count) and a non-empty list of wire indices `ws`,
-- `orChainGates base ws` appends `ws.length - 1` OR gates computing the OR of `ws`,
-- whose output wire is `orChainOut base ws`.
def orChainAux : ℕ → ℕ → List ℕ → List Gate
  | _, _, [] => []
  | base, acc, x :: xs => ⟨.or, [acc, x]⟩ :: orChainAux (base + 1) base xs

def orChainGates (base : ℕ) : List ℕ → List Gate
  | [] => []
  | x :: xs => orChainAux base x xs

def orChainOut (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: xs => base + xs.length - 1

theorem orChainAux_len (base acc : ℕ) (xs : List ℕ) :
    (orChainAux base acc xs).length = xs.length := by
  induction xs generalizing base acc with
  | nil => rfl
  | cons x xs ih => simp [orChainAux, ih]

theorem orChainGates_len (base : ℕ) (ws : List ℕ) :
    (orChainGates base ws).length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons x xs => simp [orChainGates, orChainAux_len]

theorem orChainAux_mono (base acc : ℕ) (xs : List ℕ) :
    ∀ g ∈ orChainAux base acc xs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction xs generalizing base acc with
  | nil => intro g hg; cases hg
  | cons x xs ih =>
      intro g hg
      simp only [orChainAux, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨by simp, by simp⟩
      · exact ih _ _ g hg

theorem orChainGates_mono (base : ℕ) (ws : List ℕ) :
    ∀ g ∈ orChainGates base ws, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  cases ws with
  | nil => intro g hg; cases hg
  | cons x xs => exact orChainAux_mono base x xs

theorem foldl_orChainAux (base acc : ℕ) (xs : List ℕ) :
    ∀ (w : List Bool), w.length = base →
      (∀ x ∈ xs, x < base) →
      acc < base →
      ((orChainAux base acc xs).foldl stepWire w).getD (if xs.isEmpty then acc else base + xs.length - 1) false =
        xs.foldl (fun b x => b || w.getD x false) (w.getD acc false) := by
  induction xs generalizing base acc with
  | nil =>
      intro w _ _ _
      simp [orChainAux]
  | cons x xs ih =>
      intro w hlen hxs hacc
      simp only [orChainAux, List.foldl_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have hx : x < base := hxs x List.mem_cons_self
      let w' := stepWire w ⟨.or, [acc, x]⟩
      have hw'_len : w'.length = base + 1 := by simp [w', stepWire, hlen]
      have hw'_acc : w'.getD base false = (w.getD acc false || w.getD x false) := by
        simp only [w', stepWire, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, getD_snoc_self w _ base hlen]
      have hxs' : ∀ y ∈ xs, y < base + 1 := fun y hy => by
        have := hxs y (List.mem_cons_of_mem _ hy); omega
      have hsub := ih (base + 1) base w' hw'_len hxs' (by omega)
      have hfold_eq : xs.foldl (fun b y => b || w'.getD y false) (w'.getD base false) =
          xs.foldl (fun b y => b || w.getD y false) (w.getD acc false || w.getD x false) := by
        rw [hw'_acc]
        have hcong : ∀ (l : List ℕ) (b0 : Bool), (∀ y ∈ l, y < base) →
            l.foldl (fun b y => b || w'.getD y false) b0 =
            l.foldl (fun b y => b || w.getD y false) b0 := by
          intro l
          induction l with
          | nil => intro b0 _; rfl
          | cons y ys ihl =>
              intro b0 hyl
              simp only [List.foldl_cons]
              have hy : y < base := hyl y List.mem_cons_self
              have hget : w'.getD y false = w.getD y false := by
                simpa [w', stepWire] using List.getD_append w _ false y (by omega)
              rw [hget]
              exact ihl _ (fun z hz => hyl z (List.mem_cons_of_mem _ hz))
        exact hcong xs _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      cases xs with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil] at hsub ⊢
          have hidx : base + 1 - 1 = base := by omega
          rw [hidx, hsub, hfold_eq]
      | cons y ys =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsub ⊢
          have hidx : base + (ys.length + 1 + 1) - 1 = base + 1 + (ys.length + 1) - 1 := by omega
          rw [hidx, hsub, hfold_eq]

theorem foldl_orChainGates (base : ℕ) (ws : List ℕ) (w : List Bool)
    (hlen : w.length = base) (hne : ws ≠ []) (hlt : ∀ x ∈ ws, x < base) :
    ((orChainGates base ws).foldl stepWire w).getD (orChainOut base ws) false =
      ws.any (fun x => w.getD x false) := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons x xs =>
      have h1 := foldl_orChainAux base x xs w hlen
        (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) (hlt x List.mem_cons_self)
      have hout : orChainOut base (x :: xs) = if xs.isEmpty then x else base + xs.length - 1 := by
        cases xs <;> simp [orChainOut]
      rw [orChainGates, hout, h1]
      have hany : ∀ (l : List ℕ) (b : Bool),
          l.foldl (fun acc y => acc || w.getD y false) b = (b || l.any (fun y => w.getD y false)) := by
        intro l
        induction l with
        | nil => intro b; simp
        | cons y ys ihl =>
            intro b
            simp only [List.foldl_cons, List.any_cons, ihl, Bool.or_assoc]
      rw [hany, List.any_cons]

-- Threshold-2 circuit on a list of wires `xs` of length >= 2, starting at wire index `base`.
-- Cost: 3 * xs.length - 5 gates!
-- For [a, b]: 1 gate: AND(a, b), out = base.
-- For a :: b :: c :: rest:
--   gate base: OR(a, b) = t1
--   gate base+1: AND(a, b) = t2
--   then `t2Loop (base + 2) t1 t2 (c :: rest)`:
--     on [z]: AND(t1, z) at p, OR(t2, p) at p+1 -> out = p+1 (2 gates)
--     on z :: zs (zs non-empty):
--       p: OR(t1, z)
--       p+1: AND(t1, z)
--       p+2: OR(t2, p+1)
--       recurse with base=p+3, t1=p, t2=p+2, zs! (3 gates)
def t2Loop : ℕ → ℕ → ℕ → List ℕ → List Gate
  | _, _, _, [] => []
  | p, t1, t2, [z] => [⟨.and, [t1, z]⟩, ⟨.or, [t2, p]⟩]
  | p, t1, t2, z :: y :: ys =>
      ⟨.or, [t1, z]⟩ :: ⟨.and, [t1, z]⟩ :: ⟨.or, [t2, p + 1]⟩ ::
        t2Loop (p + 3) p (p + 2) (y :: ys)

def t2Gates (base : ℕ) : List ℕ → List Gate
  | [] => []
  | [_] => []
  | [a, b] => [⟨.and, [a, b]⟩]
  | a :: b :: c :: rest => ⟨.or, [a, b]⟩ :: ⟨.and, [a, b]⟩ :: t2Loop (base + 2) base (base + 1) (c :: rest)

def t2Out (base : ℕ) (xs : List ℕ) : ℕ :=
  base + (3 * xs.length - 5) - 1

theorem t2Loop_len (p t1 t2 : ℕ) : ∀ zs : List ℕ, zs ≠ [] →
    (t2Loop p t1 t2 zs).length = 3 * zs.length - 1
  | [], h => absurd rfl h
  | [_], _ => by simp [t2Loop]
  | _ :: y :: ys, _ => by
      have ih := t2Loop_len (p + 3) p (p + 2) (y :: ys) (by simp)
      simp only [t2Loop, List.length_cons, ih]
      omega

theorem t2Gates_len (base : ℕ) (xs : List ℕ) (h : 2 ≤ xs.length) :
    (t2Gates base xs).length = 3 * xs.length - 5 := by
  match xs with
  | [] => simp at h
  | [_] => simp at h
  | [_, _] => simp [t2Gates]
  | _ :: _ :: c :: rest =>
      have hl := t2Loop_len (base + 2) base (base + 1) (c :: rest) (by simp)
      simp only [t2Gates, List.length_cons, hl]
      omega

theorem t2Loop_mono (p t1 t2 : ℕ) : ∀ zs : List ℕ,
    ∀ g ∈ t2Loop p t1 t2 zs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
  | [], g, hg => by cases hg
  | [_], g, hg => by
      simp only [t2Loop, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨by simp, by simp⟩
  | _ :: y :: ys, g, hg => by
      simp only [t2Loop, List.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | hg
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact t2Loop_mono (p + 3) p (p + 2) (y :: ys) g hg

theorem t2Gates_mono (base : ℕ) (xs : List ℕ) :
    ∀ g ∈ t2Gates base xs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  match xs with
  | [] => intro g hg; cases hg
  | [_] => intro g hg; cases hg
  | [_, _] =>
      intro g hg
      simp only [t2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact ⟨by simp, by simp⟩
  | _ :: _ :: c :: rest =>
      intro g hg
      simp only [t2Gates, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact t2Loop_mono (base + 2) base (base + 1) (c :: rest) g hg

theorem t1_step_bool (cnt : ℕ) (b : Bool) :
    (decide (1 ≤ cnt) || b) = decide (1 ≤ cnt + if b then 1 else 0) := by
  rcases cnt with _ | n <;> cases b <;> simp

theorem t2_step_bool (cnt : ℕ) (b : Bool) :
    (decide (2 ≤ cnt) || (decide (1 ≤ cnt) && b)) = decide (2 ≤ cnt + if b then 1 else 0) := by
  rcases cnt with _ | _ | n <;> cases b <;> simp

-- Semantic spec of t2Loop: given initial counts `c1 = (1 <= cnt)` at `t1` and `c2 = (2 <= cnt)` at `t2`,
-- computes `2 <= cnt + count true on zs` at wire `p + (3 * zs.length - 1) - 1`!
def countTrue (w : List Bool) (xs : List ℕ) : ℕ :=
  (xs.map fun i => w.getD i false).count true

theorem countTrue_cons (w : List Bool) (a : ℕ) (xs : List ℕ) :
    countTrue w (a :: xs) = (if w.getD a false then 1 else 0) + countTrue w xs := by
  unfold countTrue
  rw [List.map_cons, List.count_cons]
  cases w.getD a false <;> simp [Nat.add_comm]

theorem countTrue_nil (w : List Bool) : countTrue w [] = 0 := rfl

theorem t2Loop_eval (p t1 t2 : ℕ) :
    ∀ (zs : List ℕ) (hne : zs ≠ []) (w : List Bool) (cnt : ℕ),
      w.length = p →
      t1 < p → t2 < p →
      (∀ z ∈ zs, z < p) →
      w.getD t1 false = decide (1 ≤ cnt) →
      w.getD t2 false = decide (2 ≤ cnt) →
      ((t2Loop p t1 t2 zs).foldl stepWire w).getD (p + (3 * zs.length - 1) - 1) false =
        decide (2 ≤ cnt + countTrue w zs)
  | [], hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [z], _, w, cnt, hlen, ht1, ht2, hzs, h1, h2 => by
      have hz : z < p := hzs z List.mem_cons_self
      let w1 := stepWire w ⟨.and, [t1, z]⟩
      let w2 := stepWire w1 ⟨.or, [t2, p]⟩
      have hw1_len : w1.length = p + 1 := by simp [w1, stepWire, hlen]
      have hw1_p : w1.getD p false = (decide (1 ≤ cnt) && w.getD z false) := by
        simp only [w1, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, getD_snoc_self w _ p hlen, h1]
      have hw1_t2 : w1.getD t2 false = decide (2 ≤ cnt) := by
        rw [show w1.getD t2 false = w.getD t2 false from List.getD_append w _ false t2 (by omega), h2]
      have hidx : p + (3 * [z].length - 1) - 1 = p + 1 := by simp
      simp only [t2Loop, List.foldl_cons, List.foldl_nil, hidx]
      change w2.getD (p + 1) false = decide (2 ≤ cnt + countTrue w [z])
      have hw2_out : w2.getD (p + 1) false = (decide (2 ≤ cnt) || (decide (1 ≤ cnt) && w.getD z false)) := by
        simp only [w2, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, getD_snoc_self w1 _ (p + 1) hw1_len, hw1_t2, hw1_p]
      rw [hw2_out, t2_step_bool]
      have hct : countTrue w [z] = if w.getD z false then 1 else 0 := by
        rw [countTrue_cons, countTrue_nil]; omega
      rw [hct]
  | z :: y :: ys, _, w, cnt, hlen, ht1, ht2, hzs, h1, h2 => by
      have hz : z < p := hzs z List.mem_cons_self
      let w1 := stepWire w ⟨.or, [t1, z]⟩
      let w2 := stepWire w1 ⟨.and, [t1, z]⟩
      let w3 := stepWire w2 ⟨.or, [t2, p + 1]⟩
      have hw1_len : w1.length = p + 1 := by simp [w1, stepWire, hlen]
      have hw2_len : w2.length = p + 2 := by simp [w2, stepWire, hw1_len]
      have hw3_len : w3.length = p + 3 := by simp [w3, stepWire, hw2_len]
      have hw1_lt : ∀ i < p, w1.getD i false = w.getD i false := fun i hi =>
        List.getD_append w _ false i (by omega)
      have hw2_lt : ∀ i < p + 1, w2.getD i false = w1.getD i false := fun i hi =>
        List.getD_append w1 _ false i (by omega)
      have hw3_lt : ∀ i < p + 2, w3.getD i false = w2.getD i false := fun i hi =>
        List.getD_append w2 _ false i (by omega)
      have hw3_old : ∀ i < p, w3.getD i false = w.getD i false := fun i hi => by
        rw [hw3_lt i (by omega), hw2_lt i (by omega), hw1_lt i hi]
      have hw1_p : w1.getD p false = (decide (1 ≤ cnt) || w.getD z false) := by
        simp only [w1, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, getD_snoc_self w _ p hlen, h1]
      have hw2_p1 : w2.getD (p + 1) false = (decide (1 ≤ cnt) && w.getD z false) := by
        simp only [w2, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, getD_snoc_self w1 _ (p + 1) hw1_len, hw1_lt t1 ht1, hw1_lt z hz, h1]
      have hw3_p : w3.getD p false = decide (1 ≤ cnt + (if w.getD z false then 1 else 0)) := by
        rw [hw3_lt p (by omega), hw2_lt p (by omega), hw1_p, t1_step_bool]
      have hw3_p2 : w3.getD (p + 2) false = decide (2 ≤ cnt + (if w.getD z false then 1 else 0)) := by
        have ht2' : w2.getD t2 false = decide (2 ≤ cnt) := by
          rw [hw2_lt t2 (by omega), hw1_lt t2 ht2, h2]
        simp only [w3, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, getD_snoc_self w2 _ (p + 2) hw2_len, ht2', hw2_p1, t2_step_bool]
      have ih := t2Loop_eval (p + 3) p (p + 2) (y :: ys) (by simp) w3
        (cnt + if w.getD z false then 1 else 0) hw3_len (by omega) (by omega)
        (fun q hq => by have := hzs q (List.mem_cons_of_mem _ hq); omega) hw3_p hw3_p2
      have hidx : p + (3 * (z :: y :: ys).length - 1) - 1 = (p + 3) + (3 * (y :: ys).length - 1) - 1 := by
        simp; omega
      have hct : countTrue w3 (y :: ys) = countTrue w (y :: ys) := by
        unfold countTrue
        congr 1
        apply List.map_congr_left
        intro q hq
        exact hw3_old q (hzs q (List.mem_cons_of_mem _ hq))
      have hct_cons : countTrue w (z :: y :: ys) = (if w.getD z false then 1 else 0) + countTrue w (y :: ys) :=
        countTrue_cons w z (y :: ys)
      simp only [t2Loop, List.foldl_cons, hidx]
      change ((t2Loop (p + 3) p (p + 2) (y :: ys)).foldl stepWire w3).getD
        ((p + 3) + (3 * (y :: ys).length - 1) - 1) false = _
      rw [ih, hct, hct_cons, Nat.add_assoc]

theorem or_eq_ge1 (ba bb : Bool) :
    (ba || bb) = decide (1 ≤ (if ba then 1 else 0) + (if bb then 1 else 0)) := by
  cases ba <;> cases bb <;> rfl

theorem and_eq_ge2 (ba bb : Bool) :
    (ba && bb) = decide (2 ≤ (if ba then 1 else 0) + (if bb then 1 else 0)) := by
  cases ba <;> cases bb <;> rfl

theorem t2Gates_eval (base : ℕ) (xs : List ℕ) (w : List Bool)
    (hlen : w.length = base) (h2 : 2 ≤ xs.length) (hlt : ∀ x ∈ xs, x < base) :
    ((t2Gates base xs).foldl stepWire w).getD (t2Out base xs) false =
      decide (2 ≤ countTrue w xs) := by
  match xs with
  | [] => simp at h2
  | [_] => simp at h2
  | [a, b] =>
      have hidx : t2Out base [a, b] = base := by simp [t2Out]
      rw [t2Gates, hidx, List.foldl_cons, List.foldl_nil]
      simp only [stepWire, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, getD_snoc_self w _ base hlen]
      rw [countTrue_cons, countTrue_cons, countTrue_nil, Nat.add_zero]
      exact and_eq_ge2 _ _
  | a :: b :: c :: rest =>
      have ha : a < base := hlt a List.mem_cons_self
      have hb : b < base := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
      let w1 := stepWire w ⟨.or, [a, b]⟩
      let w2 := stepWire w1 ⟨.and, [a, b]⟩
      have hw1_len : w1.length = base + 1 := by simp [w1, stepWire, hlen]
      have hw2_len : w2.length = base + 2 := by simp [w2, stepWire, hw1_len]
      have hw1_lt : ∀ i < base, w1.getD i false = w.getD i false := fun i hi =>
        List.getD_append w _ false i (by omega)
      have hw2_lt : ∀ i < base + 1, w2.getD i false = w1.getD i false := fun i hi =>
        List.getD_append w1 _ false i (by omega)
      let cnt0 := (if w.getD a false then 1 else 0) + (if w.getD b false then 1 else 0)
      have hw2_b0 : w2.getD base false = decide (1 ≤ cnt0) := by
        rw [hw2_lt base (by omega)]
        simp only [w1, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, getD_snoc_self w _ base hlen]
        exact or_eq_ge1 _ _
      have hw2_b1 : w2.getD (base + 1) false = decide (2 ≤ cnt0) := by
        simp only [w2, stepWire, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, getD_snoc_self w1 _ (base + 1) hw1_len, hw1_lt a ha, hw1_lt b hb]
        exact and_eq_ge2 _ _
      have hloop := t2Loop_eval (base + 2) base (base + 1) (c :: rest) (by simp) w2 cnt0 hw2_len
        (by omega) (by omega)
        (fun q hq => by have := hlt q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)); omega)
        hw2_b0 hw2_b1
      have hidx : t2Out base (a :: b :: c :: rest) = (base + 2) + (3 * (c :: rest).length - 1) - 1 := by
        simp only [t2Out, List.length_cons]; omega
      have hct : countTrue w2 (c :: rest) = countTrue w (c :: rest) := by
        unfold countTrue
        congr 1
        apply List.map_congr_left
        intro q hq
        rw [hw2_lt q (by have := hlt q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)); omega),
            hw1_lt q (hlt q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))]
      have hct_all : countTrue w (a :: b :: c :: rest) = cnt0 + countTrue w (c :: rest) := by
        rw [countTrue_cons, countTrue_cons]
        dsimp only [cnt0]; omega
      simp only [t2Gates, List.foldl_cons, hidx]
      change ((t2Loop (base + 2) base (base + 1) (c :: rest)).foldl stepWire w2).getD
        ((base + 2) + (3 * (c :: rest).length - 1) - 1) false = _
      rw [hloop, hct, hct_all]
def Legal (gs : List Gate) := ∀ g∈gs, g.op∈({GateOp.and,GateOp.or}:Set GateOp) ∧ g.inputs.length≤2
def raws (B : List (List ℕ)) (w : List Bool) := B.map (fun q => q.any (fun i => w.getD i false))
theorem outBound (base : ℕ) (q : List ℕ) (hne : q≠[]) (lt : ∀ i∈q, i<base) :
    orChainOut base q < base+(orChainGates base q).length := by
  rw [orChainGates_len]
  rcases q with _ | ⟨i,q⟩
  · exact False.elim (hne rfl)
  · cases q with
    | nil => simpa [orChainOut] using lt i List.mem_cons_self
    | cons j q => simp [orChainOut]
theorem legalPlus {g h : List Gate} (hg : Legal g) (hh : Legal h) : Legal (g++h) := by
  intro i hi; exact (List.mem_append.mp hi).elim (hg i) (hh i)
theorem groupBank (base : ℕ) (B : List (List ℕ))
    (ok : ∀ q∈B, q≠[] ∧ ∀ i∈q, i<base) :
    ∃ (gs : List Gate) (ports : List ℕ), Legal gs ∧ gs.length+B.length=B.flatten.length ∧
      ports.length=B.length ∧ (∀ i∈ports, i<base+gs.length) ∧
      ∀ w : List Bool, w.length=base →
        ports.map (fun i => (gs.foldl stepWire w).getD i false) = raws B w := by
  induction B with
  | nil => exact ⟨[],[],by simp [Legal],rfl,rfl,by simp,by simp [raws]⟩
  | cons q qs ih =>
    obtain ⟨gs,ports,hleg,hlen,hpl,hbound,he⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    obtain ⟨hne,hlt⟩ := ok q List.mem_cons_self
    let pos := base+gs.length
    let more := orChainGates pos q
    let top := orChainOut pos q
    have qpos : 0<q.length := List.length_pos_iff.mpr hne
    have lengthMore : more.length=q.length-1 := orChainGates_len _ _
    have hi : ∀ i∈q, i<pos := fun i h => by have := hlt i h; dsimp [pos];omega
    have topBound := outBound pos q hne hi
    refine ⟨gs++more,top::ports,legalPlus hleg (orChainGates_mono _ _),?_,by simp [hpl],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.flatten_cons]
      omega
    · intro i hmem
      rcases List.mem_cons.mp hmem with rfl | hp
      · simpa only [pos,List.length_append,Nat.add_assoc] using topBound
      · have := hbound i hp; simp only [List.length_append];omega
    · intro w hw
      let w1 := gs.foldl stepWire w
      have hw1 : w1.length=pos := by simp [w1,pos,foldl_stepWire_len,hw]
      have hkeep (i : ℕ) (h : i<base) : w1.getD i false=w.getD i false :=
        foldl_stepWire_getD_lt gs w i (by omega)
      have mask : q.any (fun i => w1.getD i false) = q.any (fun i => w.getD i false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor <;> rintro ⟨i,hi,hh⟩
        · exact ⟨i,hi,(hkeep i (hlt i hi)) ▸ hh⟩
        · exact ⟨i,hi,(hkeep i (hlt i hi)).symm ▸ hh⟩
      simp only [List.foldl_append,List.map_cons,raws]
      apply List.cons_eq_cons.mpr
      refine ⟨(foldl_orChainGates pos q w1 hw1 hne hi).trans mask,?_⟩
      change ports.map (fun i => (more.foldl stepWire w1).getD i false) = raws qs w
      rw [←he w hw]
      apply List.map_congr_left.mpr
      exact fun i hh=>foldl_stepWire_getD_lt more w1 i (by rw [hw1];exact hbound i hh)
theorem groupPhysical {r c : ℕ} (B : List (List ℕ)) (D : List ℕ) (hB : 2≤B.length)
    (ok : ∀ q∈B, q≠[] ∧ ∀ i∈q, i<r+c) (direct : ∀ i∈D, i<r+c) :
    RepSizeAtMost (fun (u : Fin r) (v : Fin c) => (decide (2≤(raws B (oneEach u v)).count true)) ||
        D.any (fun i=>(oneEach u v).getD i false))
      (B.flatten.length+D.length+2*B.length-5) := by
  obtain ⟨gs,ps,law,price,hl,prev,work⟩ := groupBank (r+c) B ok
  let base := r+c+gs.length
  let hs := t2Gates base ps
  let result := t2Out base ps
  let edge := base+hs.length
  let all := result::D
  let zs := orChainGates edge all
  have two : 2≤ps.length := by omega
  have hp : hs.length=3*ps.length-5 := t2Gates_len _ _ two
  have hr : result<edge := by dsimp [result,edge,t2Out];omega
  have hall : ∀ i∈all, i<edge := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact hr
    · have := direct i h;dsimp [edge,base];omega
  have hz : zs.length = D.length := by simp [zs,all,orChainGates_len]
  refine ⟨⟨(gs++hs)++zs,orChainOut edge all⟩,legalPlus (legalPlus law (t2Gates_mono _ _)) (orChainGates_mono _ _),?_,?_⟩
  · change ((gs++hs)++zs).length≤_
    simp only [List.length_append];omega
  · intro u v
    let w := oneEach u v
    let w1 := gs.foldl stepWire w
    let w2 := hs.foldl stepWire w1
    have hw : w.length=r+c := by simp [w,oneEach]
    have h1 : w1.length=base := by simp [w1,foldl_stepWire_len,hw,base]
    have h2 : w2.length=edge := by simp [w2,foldl_stepWire_len,h1,edge]
    have bit := t2Gates_eval base ps w1 h1 two prev
    have count : countTrue w1 ps=(raws B w).count true := congrArg (fun l : List Bool => l.count true) (work w hw)
    change (((gs++hs)++zs).foldl stepWire w).getD (orChainOut edge all) false = _
    rw [List.foldl_append,List.foldl_append]
    change (zs.foldl stepWire w2).getD (orChainOut edge all) false = _
    rw [foldl_orChainGates edge all w2 h2 (by simp [all]) hall]
    simp only [all,List.any_cons]
    change (w2.getD result false || D.any _) = _
    rw [show w2.getD result false=decide (2≤(raws B w).count true) from bit.trans (by rw [count])]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have keep (i : ℕ) (hi : i∈D) : w2.getD i false=w.getD i false := by
      have hb := direct i hi
      exact (foldl_stepWire_getD_lt hs w1 i (by rw [h1]; dsimp [base];omega)).trans (foldl_stepWire_getD_lt gs w i (by omega))
    constructor <;> rintro ⟨i,hh,t⟩
    · exact ⟨i,hh,(keep i hh) ▸ t⟩
    · exact ⟨i,hh,(keep i hh).symm ▸ t⟩

theorem blockPrice {n m h U s : ℕ} (G : Fin n → Fin n → Bool) (B : List (List ℕ)) (D : List ℕ)
    (many : 2 ≤ m) (groups : B.length=m+h) (extra : h ≤ U)
    (partition : B.flatten.length+D.length+U=2*n) (floor : 2*m+U ≤ s+1)
    (valid : ∀ q∈B, q≠[] ∧ ∀ i∈q, i<n+n) (direct : ∀ i∈D, i<n+n)
    (rep : ∀ i j, !G i j=((decide (2≤(raws B (oneEach i j)).count true)) ||
        D.any (fun w=>(oneEach i j).getD w false))) :
    RepSizeAtMost (fun i j => !G i j) (s+2*n-4) := by
  obtain ⟨C,hm,hs,hh⟩ := groupPhysical (r:=n) (c:=n) B D (by omega) valid direct
  exact ⟨C,hm,by omega,fun i j => (hh i j).trans (rep i j).symm⟩
end P18183
end PEqualNP.Outside.L_meta_19062_aux
