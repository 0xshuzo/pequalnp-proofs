import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_784_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun wl g => wl ++ [g.op.eval (g.inputs.map fun i => wl.getD i false)]) w

theorem wires_eq_evalGates (C : Circuit) (x : List Bool) :
    C.wires x = evalGates C.gates x := rfl

theorem evalGates_nil (w : List Bool) : evalGates [] w = w := rfl

theorem evalGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalGates (g :: gs) w =
      evalGates gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem evalGates_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    evalGates (gs₁ ++ gs₂) w = evalGates gs₂ (evalGates gs₁ w) :=
  List.foldl_append

theorem evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates_nil]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp
    omega

theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right h]

theorem getD_eq_default {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem evalGates_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (evalGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons, ih _ (by simp; omega)]
    exact getD_append_left w _ i false h

theorem evalGates_singleton_getD (g : Gate) (w : List Bool) :
    (evalGates [g] w).getD w.length false =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rw [evalGates_cons, evalGates_nil]
  rw [getD_append_right w _ w.length false (le_refl _)]
  simp

def IsMono2 (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def IsFanInTwo (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem isMono2_nil : IsMono2 [] := by
  intro g hg; simp at hg

theorem isMono2_cons {g : Gate} {gs : List Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hgs : IsMono2 gs) : IsMono2 (g :: gs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hgs x hx

theorem isMono2_append {gs₁ gs₂ : List Gate} (h₁ : IsMono2 gs₁) (h₂ : IsMono2 gs₂) :
    IsMono2 (gs₁ ++ gs₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem isMono2_to_fanInTwo {gs : List Gate} (h : IsMono2 gs) : IsFanInTwo gs := by
  intro g hg
  rcases h g hg with ⟨hop, hlen⟩
  refine ⟨?_, hlen⟩
  rcases hop with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

theorem isFanInTwo_nil : IsFanInTwo [] := by
  intro g hg; simp at hg

theorem isFanInTwo_append {gs₁ gs₂ : List Gate} (h₁ : IsFanInTwo gs₁) (h₂ : IsFanInTwo gs₂) :
    IsFanInTwo (gs₁ ++ gs₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem isMono2_notCount_zero {gs : List Gate} (h : IsMono2 gs) :
    (gs.filter (fun g => g.op.eval [true] = false)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  have hop := (h g hg).1
  rcases hop with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

inductive WRef where
  | const (b : Bool)
  | wire (i : ℕ)

def WRef.eval (w : List Bool) : WRef → Bool
  | .const b => b
  | .wire i => w.getD i false

def WRef.Valid (L : ℕ) : WRef → Prop
  | .const _ => True
  | .wire i => i < L

theorem WRef.valid_mono {L L' : ℕ} {r : WRef} (h : r.Valid L) (hle : L ≤ L') : r.Valid L' := by
  cases r with
  | const _ => trivial
  | wire i => exact Nat.lt_of_lt_of_le h hle

theorem WRef.eval_evalGates (gs : List Gate) (w : List Bool) {r : WRef} (h : r.Valid w.length) :
    r.eval (evalGates gs w) = r.eval w := by
  cases r with
  | const _ => rfl
  | wire i => exact evalGates_getD_lt gs w i h

def mkAnd (L : ℕ) (a b : WRef) : List Gate × WRef :=
  match a, b with
  | .const false, _ => ([], .const false)
  | _, .const false => ([], .const false)
  | .const true, b => ([], b)
  | a, .const true => ([], a)
  | .wire i, .wire j => ([⟨GateOp.and, [i, j]⟩], .wire L)

theorem mkAnd_length (L : ℕ) (a b : WRef) : (mkAnd L a b).1.length ≤ 1 := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkAnd]
    | wire _ => simp [mkAnd]
  | wire _ =>
    cases b with
    | const bb => cases bb <;> simp [mkAnd]
    | wire _ => simp [mkAnd]

theorem mkAnd_mono (L : ℕ) (a b : WRef) : IsMono2 (mkAnd L a b).1 := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> exact isMono2_nil
    | wire _ => exact isMono2_nil
  | wire _ =>
    cases b with
    | const bb => cases bb <;> exact isMono2_nil
    | wire _ => exact isMono2_cons ⟨Or.inl rfl, by simp⟩ isMono2_nil

theorem mkAnd_valid {L : ℕ} {a b : WRef} (ha : a.Valid L) (hb : b.Valid L) :
    (mkAnd L a b).2.Valid (L + (mkAnd L a b).1.length) := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkAnd, WRef.Valid]
    | wire _ => simp_all [mkAnd, WRef.Valid]
  | wire _ =>
    cases b with
    | const bb => cases bb <;> simp_all [mkAnd, WRef.Valid]
    | wire _ => simp [mkAnd, WRef.Valid]

theorem mkAnd_eval (w : List Bool) (a b : WRef) :
    (mkAnd w.length a b).2.eval (evalGates (mkAnd w.length a b).1 w) = (a.eval w && b.eval w) := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkAnd, WRef.eval]
    | wire _ => simp [mkAnd, WRef.eval, evalGates_nil]
  | wire i =>
    cases b with
    | const bb => cases bb <;> simp [mkAnd, WRef.eval, evalGates_nil]
    | wire j =>
      simp only [mkAnd, WRef.eval]
      rw [evalGates_singleton_getD]
      simp [GateOp.eval]

def mkOr (L : ℕ) (a b : WRef) : List Gate × WRef :=
  match a, b with
  | .const true, _ => ([], .const true)
  | _, .const true => ([], .const true)
  | .const false, b => ([], b)
  | a, .const false => ([], a)
  | .wire i, .wire j => ([⟨GateOp.or, [i, j]⟩], .wire L)

theorem mkOr_length (L : ℕ) (a b : WRef) : (mkOr L a b).1.length ≤ 1 := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkOr]
    | wire _ => simp [mkOr]
  | wire _ =>
    cases b with
    | const bb => cases bb <;> simp [mkOr]
    | wire _ => simp [mkOr]

theorem mkOr_mono (L : ℕ) (a b : WRef) : IsMono2 (mkOr L a b).1 := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> exact isMono2_nil
    | wire _ => exact isMono2_nil
  | wire _ =>
    cases b with
    | const bb => cases bb <;> exact isMono2_nil
    | wire _ => exact isMono2_cons ⟨Or.inr rfl, by simp⟩ isMono2_nil

theorem mkOr_valid {L : ℕ} {a b : WRef} (ha : a.Valid L) (hb : b.Valid L) :
    (mkOr L a b).2.Valid (L + (mkOr L a b).1.length) := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkOr, WRef.Valid]
    | wire _ => simp_all [mkOr, WRef.Valid]
  | wire _ =>
    cases b with
    | const bb => cases bb <;> simp_all [mkOr, WRef.Valid]
    | wire _ => simp [mkOr, WRef.Valid]

theorem mkOr_eval (w : List Bool) (a b : WRef) :
    (mkOr w.length a b).2.eval (evalGates (mkOr w.length a b).1 w) = (a.eval w || b.eval w) := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkOr, WRef.eval]
    | wire _ => simp [mkOr, WRef.eval, evalGates_nil]
  | wire i =>
    cases b with
    | const bb => cases bb <;> simp [mkOr, WRef.eval, evalGates_nil]
    | wire j =>
      simp only [mkOr, WRef.eval]
      rw [evalGates_singleton_getD]
      simp [GateOp.eval]

def mkNot (L : ℕ) (a : WRef) : List Gate × WRef :=
  match a with
  | .const b => ([], .const (!b))
  | .wire i => ([⟨GateOp.not, [i]⟩], .wire L)

theorem mkNot_length (L : ℕ) (a : WRef) : (mkNot L a).1.length ≤ 1 := by
  cases a <;> simp [mkNot]

theorem mkNot_fanInTwo (L : ℕ) (a : WRef) : IsFanInTwo (mkNot L a).1 := by
  cases a with
  | const _ => exact isFanInTwo_nil
  | wire i =>
    intro g hg
    simp [mkNot] at hg
    subst hg
    exact ⟨Or.inr (Or.inr rfl), by simp⟩

theorem mkNot_notCount (L : ℕ) (a : WRef) :
    ((mkNot L a).1.filter (fun g => g.op.eval [true] = false)).length ≤ 1 := by
  cases a <;> simp [mkNot, GateOp.eval]

theorem mkNot_valid {L : ℕ} {a : WRef} :
    (mkNot L a).2.Valid (L + (mkNot L a).1.length) := by
  cases a <;> simp [mkNot, WRef.Valid]

theorem mkNot_eval (w : List Bool) (a : WRef) :
    (mkNot w.length a).2.eval (evalGates (mkNot w.length a).1 w) = !(a.eval w) := by
  cases a with
  | const b => simp [mkNot, WRef.eval]
  | wire i =>
    simp only [mkNot, WRef.eval]
    rw [evalGates_singleton_getD]
    simp [GateOp.eval]

def toOutput (L : ℕ) (r : WRef) : List Gate × ℕ :=
  match r with
  | .wire i => ([], i)
  | .const false => ([], L)
  | .const true => ([⟨GateOp.and, []⟩], L)

theorem toOutput_length (L : ℕ) (r : WRef) : (toOutput L r).1.length ≤ 1 := by
  cases r with
  | wire _ => simp [toOutput]
  | const b => cases b <;> simp [toOutput]

theorem toOutput_mono (L : ℕ) (r : WRef) : IsMono2 (toOutput L r).1 := by
  cases r with
  | wire _ => exact isMono2_nil
  | const b =>
    cases b with
    | false => exact isMono2_nil
    | true => exact isMono2_cons ⟨Or.inl rfl, by simp⟩ isMono2_nil

theorem toOutput_eval (w : List Bool) (r : WRef) :
    (evalGates (toOutput w.length r).1 w).getD (toOutput w.length r).2 false = r.eval w := by
  cases r with
  | wire i => simp [toOutput, WRef.eval, evalGates_nil]
  | const b =>
    cases b with
    | false =>
      simp only [toOutput, WRef.eval, evalGates_nil]
      exact getD_eq_default w w.length false (le_refl _)
    | true =>
      simp only [toOutput, WRef.eval]
      rw [evalGates_singleton_getD]
      simp [GateOp.eval]

theorem mkOr_toOutput_length (L : ℕ) (a b : WRef) :
    (mkOr L a b).1.length + (toOutput (L + (mkOr L a b).1.length) (mkOr L a b).2).1.length ≤ 1 := by
  cases a with
  | const ba =>
    cases ba <;> cases b with
    | const bb => cases bb <;> simp [mkOr, toOutput]
    | wire _ => simp [mkOr, toOutput]
  | wire _ =>
    cases b with
    | const bb => cases bb <;> simp [mkOr, toOutput]
    | wire _ => simp [mkOr, toOutput]

def mapWire (m L : ℕ) (inW : ℕ → ℕ) (j k : ℕ) : ℕ :=
  if k < m then inW k else if k < m + j then L + (k - m) else L + j

def spliceAux (m L : ℕ) (inW : ℕ → ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | j, g :: gs =>
    ⟨g.op, g.inputs.map (mapWire m L inW j)⟩ :: spliceAux m L inW (j + 1) gs

theorem spliceAux_length (m L : ℕ) (inW : ℕ → ℕ) (j : ℕ) (gs : List Gate) :
    (spliceAux m L inW j gs).length = gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [spliceAux, ih]

theorem spliceAux_mono (m L : ℕ) (inW : ℕ → ℕ) (j : ℕ) {gs : List Gate} (h : IsMono2 gs) :
    IsMono2 (spliceAux m L inW j gs) := by
  induction gs generalizing j with
  | nil => exact isMono2_nil
  | cons g gs ih =>
    simp only [spliceAux]
    have hg := h g (List.mem_cons_self ..)
    have hgs : IsMono2 gs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact isMono2_cons ⟨hg.1, by simp [hg.2]⟩ (ih (j + 1) hgs)

theorem spliceAux_fanInTwo (m L : ℕ) (inW : ℕ → ℕ) (j : ℕ) {gs : List Gate} (h : IsFanInTwo gs) :
    IsFanInTwo (spliceAux m L inW j gs) := by
  induction gs generalizing j with
  | nil => exact isFanInTwo_nil
  | cons g gs ih =>
    intro x hx
    simp only [spliceAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hg := h g (List.mem_cons_self ..)
      exact ⟨hg.1, by simp [hg.2]⟩
    · exact ih (j + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem spliceAux_eval (m L : ℕ) (inW : ℕ → ℕ) (hin : ∀ k < m, inW k < L)
    (gs : List Gate) (j : ℕ) (w w_orig : List Bool)
    (hw : w.length = L + j) (ho : w_orig.length = m + j)
    (h_in : ∀ k < m, w.getD (inW k) false = w_orig.getD k false)
    (h_prev : ∀ t < j, w.getD (L + t) false = w_orig.getD (m + t) false) :
    ∀ t < j + gs.length,
      (evalGates (spliceAux m L inW j gs) w).getD (L + t) false =
        (evalGates gs w_orig).getD (m + t) false := by
  induction gs generalizing j w w_orig with
  | nil =>
    intro t ht
    simpa [spliceAux, evalGates_nil] using h_prev t (by simpa using ht)
  | cons g gs ih =>
    have hmap :
        (g.inputs.map (mapWire m L inW j)).map (fun i => w.getD i false) =
          g.inputs.map (fun i => w_orig.getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, mapWire]
      by_cases hkm : k < m
      · simp [hkm]; exact h_in k hkm
      · simp only [hkm, ↓reduceIte]
        by_cases hkj : k < m + j
        · simp only [hkj, ↓reduceIte]
          have ht := h_prev (k - m) (by omega)
          have heq : m + (k - m) = k := by omega
          simpa [heq] using ht
        · simp only [hkj, ↓reduceIte]
          rw [getD_eq_default w (L + j) false (by omega)]
          rw [getD_eq_default w_orig k false (by omega)]
    set val := g.op.eval (g.inputs.map fun i => w_orig.getD i false)
    have hg_eq :
        (⟨g.op, g.inputs.map (mapWire m L inW j)⟩ : Gate).op.eval
          ((g.inputs.map (mapWire m L inW j)).map fun i => w.getD i false) = val := by
      show g.op.eval ((g.inputs.map (mapWire m L inW j)).map fun i => w.getD i false) = val
      rw [hmap]
    intro t ht
    simp only [spliceAux, evalGates_cons]
    rw [hg_eq]
    have h_next := ih (j + 1) (w ++ [val]) (w_orig ++ [val])
      (by simp [hw, Nat.add_assoc]) (by simp [ho, Nat.add_assoc])
      (by
        intro k hkm
        rw [getD_append_left w _ (inW k) false (by have := hin k hkm; omega)]
        rw [getD_append_left w_orig _ k false (by omega)]
        exact h_in k hkm)
      (by
        intro s hs
        by_cases hlt : s < j
        · rw [getD_append_left w _ (L + s) false (by omega)]
          rw [getD_append_left w_orig _ (m + s) false (by omega)]
          exact h_prev s hlt
        · have hsj : s = j := by omega
          subst hsj
          rw [getD_append_right w _ (L + s) false (by omega)]
          rw [getD_append_right w_orig _ (m + s) false (by omega)]
          simp [hw, ho])
      t (by simp at ht ⊢; omega)
    exact h_next

def spliceRef (m L : ℕ) (inW : ℕ → ℕ) (glen idx : ℕ) : WRef :=
  if idx < m then .wire (inW idx)
  else if idx < m + glen then .wire (L + (idx - m))
  else .const false

theorem spliceRef_valid (m L : ℕ) (inW : ℕ → ℕ) (hin : ∀ k < m, inW k < L) (glen idx : ℕ) :
    (spliceRef m L inW glen idx).Valid (L + glen) := by
  unfold spliceRef
  by_cases h1 : idx < m
  · simp only [h1, ↓reduceIte, WRef.Valid]; have := hin idx h1; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : idx < m + glen
    · simp only [h2, ↓reduceIte, WRef.Valid]; omega
    · simp only [h2, ↓reduceIte]; trivial

theorem spliceCircuit_eval (C : Circuit) (m L : ℕ) (inW : ℕ → ℕ)
    (hin : ∀ k < m, inW k < L) (w y : List Bool)
    (hw : w.length = L) (hy : y.length = m)
    (h_in : ∀ k < m, w.getD (inW k) false = y.getD k false) (idx : ℕ) :
    (spliceRef m L inW C.gates.length idx).eval
        (evalGates (spliceAux m L inW 0 C.gates) w) =
      (C.wires y).getD idx false := by
  unfold spliceRef
  by_cases h1 : idx < m
  · simp only [h1, ↓reduceIte, WRef.eval]
    rw [evalGates_getD_lt _ w (inW idx) (by have := hin idx h1; omega)]
    rw [h_in idx h1]
    rw [wires_eq_evalGates, evalGates_getD_lt _ y idx (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : idx < m + C.gates.length
    · simp only [h2, ↓reduceIte, WRef.eval]
      have hev := spliceAux_eval m L inW hin C.gates 0 w y
        (by omega) (by omega) h_in (by intro t ht; omega) (idx - m) (by omega)
      have heq : m + (idx - m) = idx := by omega
      simpa [heq, wires_eq_evalGates] using hev
    · simp only [h2, ↓reduceIte, WRef.eval]
      rw [wires_eq_evalGates, getD_eq_default _ idx false (by rw [evalGates_length]; omega)]

def dualSemStep (p n : List Bool) (g : Gate) : Bool × Bool :=
  let getP (k : ℕ) : Bool := p.getD k false
  let getN (k : ℕ) : Bool := n.getD k true
  match g.op with
  | GateOp.not =>
    let k := g.inputs.headD p.length
    (getN k, getP k)
  | GateOp.and =>
    match g.inputs with
    | [] => (true, false)
    | [a] => (getP a, getN a)
    | [a, b] => (getP a && getP b, getN a || getN b)
    | _ => (false, true)
  | GateOp.or =>
    match g.inputs with
    | [] => (false, true)
    | [a] => (getP a, getN a)
    | [a, b] => (getP a || getP b, getN a && getN b)
    | _ => (false, true)
  | _ => (false, true)

def dualSem : List Gate → List Bool → List Bool → List Bool × List Bool
  | [], p, n => (p, n)
  | g :: gs, p, n =>
    let res := dualSemStep p n g
    dualSem gs (p ++ [res.1]) (n ++ [res.2])

theorem dualSem_length (gs : List Gate) (p n : List Bool) :
    (dualSem gs p n).1.length = p.length + gs.length ∧
    (dualSem gs p n).2.length = n.length + gs.length := by
  induction gs generalizing p n with
  | nil => simp [dualSem]
  | cons g gs ih =>
    simp only [dualSem]
    have h := ih (p ++ [(dualSemStep p n g).1]) (n ++ [(dualSemStep p n g).2])
    simp only [List.length_append, List.length_singleton] at h
    simp only [List.length_cons]
    omega

theorem dualSem_mono (gs : List Gate) (p₁ n₁ p₂ n₂ : List Bool)
    (hp_len : p₁.length = p₂.length) (hn_len : n₁.length = n₂.length)
    (hp : ∀ i, p₁.getD i false = true → p₂.getD i false = true)
    (hn : ∀ i, n₁.getD i true = true → n₂.getD i true = true) :
    (∀ i, (dualSem gs p₁ n₁).1.getD i false = true → (dualSem gs p₂ n₂).1.getD i false = true) ∧
    (∀ i, (dualSem gs p₁ n₁).2.getD i true = true → (dualSem gs p₂ n₂).2.getD i true = true) := by
  induction gs generalizing p₁ n₁ p₂ n₂ with
  | nil => exact ⟨hp, hn⟩
  | cons g gs ih =>
    have hstep :
        ((dualSemStep p₁ n₁ g).1 = true → (dualSemStep p₂ n₂ g).1 = true) ∧
        ((dualSemStep p₁ n₁ g).2 = true → (dualSemStep p₂ n₂ g).2 = true) := by
      unfold dualSemStep
      cases g.op with
      | not =>
        simp only [hp_len]
        exact ⟨fun h => hn _ h, fun h => hp _ h⟩
      | and =>
        cases g.inputs with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => exact ⟨fun h => hp a h, fun h => hn a h⟩
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              constructor
              · intro h; simp at h ⊢; exact ⟨hp a h.1, hp b h.2⟩
              · intro h; simp at h ⊢; rcases h with h | h; exact Or.inl (hn a h); exact Or.inr (hn b h)
            | cons _ _ => simp
      | or =>
        cases g.inputs with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => exact ⟨fun h => hp a h, fun h => hn a h⟩
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              constructor
              · intro h; simp at h ⊢; rcases h with h | h; exact Or.inl (hp a h); exact Or.inr (hp b h)
              · intro h; simp at h ⊢; exact ⟨hn a h.1, hn b h.2⟩
            | cons _ _ => simp
      | mod _ => simp
      | maj => simp
    apply ih (p₁ ++ [(dualSemStep p₁ n₁ g).1]) (n₁ ++ [(dualSemStep p₁ n₁ g).2])
             (p₂ ++ [(dualSemStep p₂ n₂ g).1]) (n₂ ++ [(dualSemStep p₂ n₂ g).2])
    · simp [hp_len]
    · simp [hn_len]
    · intro i hi
      by_cases hlt : i < p₁.length
      · rw [getD_append_left p₁ _ i false hlt] at hi
        rw [getD_append_left p₂ _ i false (by omega)]
        exact hp i hi
      · by_cases heq : i = p₁.length
        · subst heq
          rw [getD_append_right p₁ _ p₁.length false (le_refl _)] at hi
          rw [getD_append_right p₂ _ p₁.length false (by omega)]
          simp [hp_len] at hi ⊢
          exact hstep.1 hi
        · rw [getD_eq_default (p₁ ++ _) i false (by simp; omega)] at hi
          simp at hi
    · intro i hi
      by_cases hlt : i < n₁.length
      · rw [getD_append_left n₁ _ i true hlt] at hi
        rw [getD_append_left n₂ _ i true (by omega)]
        exact hn i hi
      · by_cases heq : i = n₁.length
        · subst heq
          rw [getD_append_right n₁ _ n₁.length true (le_refl _)] at hi
          rw [getD_append_right n₂ _ n₁.length true (by omega)]
          simp [hn_len] at hi ⊢
          exact hstep.2 hi
        · rw [getD_eq_default (n₂ ++ _) i true (by simp; omega)]

theorem getD_map_not (l : List Bool) (k : ℕ) :
    (l.map (!·)).getD k true = !(l.getD k false) := by
  by_cases h : k < l.length
  · simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · rw [getD_eq_default (l.map (!·)) k true (by simp; omega)]
    rw [getD_eq_default l k false (by omega)]
    rfl

theorem dualSem_comp {gs : List Gate} (hfit : IsFanInTwo gs) (y : List Bool) :
    dualSem gs y (y.map (!·)) = (evalGates gs y, (evalGates gs y).map (!·)) := by
  induction gs generalizing y with
  | nil => simp [dualSem, evalGates_nil]
  | cons g gs ih =>
    have hg := hfit g (List.mem_cons_self ..)
    have hgs : IsFanInTwo gs := fun x hx => hfit x (List.mem_cons_of_mem _ hx)
    have hstep :
        dualSemStep y (y.map (!·)) g =
          (g.op.eval (g.inputs.map fun i => y.getD i false),
           !(g.op.eval (g.inputs.map fun i => y.getD i false))) := by
      rcases hg with ⟨hop, hlen⟩
      unfold dualSemStep
      rcases hop with h1 | h2 | h3
      · rw [h1]
        cases hi : g.inputs with
        | nil => simp [GateOp.eval]
        | cons a tl =>
          cases tl with
          | nil => simp only [getD_map_not, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          | cons b tl2 =>
            cases tl2 with
            | nil => simp only [getD_map_not, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.not_and]
            | cons _ _ => simp [hi] at hlen
      · rw [h2]
        cases hi : g.inputs with
        | nil => simp [GateOp.eval]
        | cons a tl =>
          cases tl with
          | nil => simp only [getD_map_not, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          | cons b tl2 =>
            cases tl2 with
            | nil => simp only [getD_map_not, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.not_or]
            | cons _ _ => simp [hi] at hlen
      · rw [h3]
        cases hi : g.inputs with
        | nil =>
          simp only [getD_map_not, GateOp.eval, List.headD_nil, List.map_nil, getD_eq_default y y.length false (le_refl _), Bool.not_false, Bool.not_true]
        | cons a tl =>
          simp only [getD_map_not, GateOp.eval, List.headD_cons, List.map_cons, Bool.not_not]
    simp only [dualSem, evalGates_cons, hstep]
    have hm : (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).map (!·) =
        y.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => y.getD i false))] := by
      simp
    rw [← hm]
    exact ih hgs _

def dualRailStep (L : ℕ) (pos neg : List WRef) (g : Gate) : List Gate × WRef × WRef :=
  let getP (k : ℕ) : WRef := pos.getD k (.const false)
  let getN (k : ℕ) : WRef := neg.getD k (.const true)
  match g.op with
  | GateOp.not =>
    let k := g.inputs.headD pos.length
    ([], getN k, getP k)
  | GateOp.and =>
    match g.inputs with
    | [] => ([], .const true, .const false)
    | [a] => ([], getP a, getN a)
    | [a, b] =>
      let r1 := mkAnd L (getP a) (getP b)
      let r2 := mkOr (L + r1.1.length) (getN a) (getN b)
      (r1.1 ++ r2.1, r1.2, r2.2)
    | _ => ([], .const false, .const true)
  | GateOp.or =>
    match g.inputs with
    | [] => ([], .const false, .const true)
    | [a] => ([], getP a, getN a)
    | [a, b] =>
      let r1 := mkOr L (getP a) (getP b)
      let r2 := mkAnd (L + r1.1.length) (getN a) (getN b)
      (r1.1 ++ r2.1, r1.2, r2.2)
    | _ => ([], .const false, .const true)
  | _ => ([], .const false, .const true)

theorem dualRailStep_length (L : ℕ) (pos neg : List WRef) (g : Gate) :
    (dualRailStep L pos neg g).1.length ≤ 2 := by
  unfold dualRailStep
  cases g.op with
  | not => simp
  | and =>
    cases g.inputs with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.length_append]
          have h1 := mkAnd_length L (pos.getD a (.const false)) (pos.getD b (.const false))
          have h2 := mkOr_length (L + (mkAnd L (pos.getD a (.const false)) (pos.getD b (.const false))).1.length)
            (neg.getD a (.const true)) (neg.getD b (.const true))
          omega
        | cons _ _ => simp
  | or =>
    cases g.inputs with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.length_append]
          have h1 := mkOr_length L (pos.getD a (.const false)) (pos.getD b (.const false))
          have h2 := mkAnd_length (L + (mkOr L (pos.getD a (.const false)) (pos.getD b (.const false))).1.length)
            (neg.getD a (.const true)) (neg.getD b (.const true))
          omega
        | cons _ _ => simp
  | mod _ => simp
  | maj => simp

theorem dualRailStep_mono (L : ℕ) (pos neg : List WRef) (g : Gate) :
    IsMono2 (dualRailStep L pos neg g).1 := by
  unfold dualRailStep
  cases g.op with
  | not => exact isMono2_nil
  | and =>
    cases g.inputs with
    | nil => exact isMono2_nil
    | cons a tl =>
      cases tl with
      | nil => exact isMono2_nil
      | cons b tl2 =>
        cases tl2 with
        | nil => exact isMono2_append (mkAnd_mono _ _ _) (mkOr_mono _ _ _)
        | cons _ _ => exact isMono2_nil
  | or =>
    cases g.inputs with
    | nil => exact isMono2_nil
    | cons a tl =>
      cases tl with
      | nil => exact isMono2_nil
      | cons b tl2 =>
        cases tl2 with
        | nil => exact isMono2_append (mkOr_mono _ _ _) (mkAnd_mono _ _ _)
        | cons _ _ => exact isMono2_nil
  | mod _ => exact isMono2_nil
  | maj => exact isMono2_nil

theorem getD_valid {L : ℕ} {rs : List WRef} (d : WRef)
    (hrs : ∀ r ∈ rs, r.Valid L) (hd : d.Valid L) (k : ℕ) : (rs.getD k d).Valid L := by
  by_cases h : k < rs.length
  · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact hrs _ (List.getElem_mem h)
  · rw [getD_eq_default rs k d (by omega)]
    exact hd

theorem dualRailStep_valid {L : ℕ} {pos neg : List WRef} (g : Gate)
    (hp : ∀ r ∈ pos, r.Valid L) (hn : ∀ r ∈ neg, r.Valid L) :
    (dualRailStep L pos neg g).2.1.Valid (L + (dualRailStep L pos neg g).1.length) ∧
    (dualRailStep L pos neg g).2.2.Valid (L + (dualRailStep L pos neg g).1.length) := by
  have hgp : ∀ k, (pos.getD k (.const false)).Valid L := getD_valid (.const false) hp trivial
  have hgn : ∀ k, (neg.getD k (.const true)).Valid L := getD_valid (.const true) hn trivial
  unfold dualRailStep
  cases g.op with
  | not => simp; exact ⟨hgn _, hgp _⟩
  | and =>
    cases g.inputs with
    | nil => simp [WRef.Valid]
    | cons a tl =>
      cases tl with
      | nil => simp; exact ⟨hgp a, hgn a⟩
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.length_append]
          set r1 := mkAnd L (pos.getD a (.const false)) (pos.getD b (.const false))
          set r2 := mkOr (L + r1.1.length) (neg.getD a (.const true)) (neg.getD b (.const true))
          have hv1 : r1.2.Valid (L + r1.1.length) := mkAnd_valid (hgp a) (hgp b)
          have hv2 : r2.2.Valid (L + r1.1.length + r2.1.length) :=
            mkOr_valid (WRef.valid_mono (hgn a) (Nat.le_add_right ..))
                       (WRef.valid_mono (hgn b) (Nat.le_add_right ..))
          exact ⟨WRef.valid_mono hv1 (by omega), by simpa [Nat.add_assoc] using hv2⟩
        | cons _ _ => simp [WRef.Valid]
  | or =>
    cases g.inputs with
    | nil => simp [WRef.Valid]
    | cons a tl =>
      cases tl with
      | nil => simp; exact ⟨hgp a, hgn a⟩
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.length_append]
          set r1 := mkOr L (pos.getD a (.const false)) (pos.getD b (.const false))
          set r2 := mkAnd (L + r1.1.length) (neg.getD a (.const true)) (neg.getD b (.const true))
          have hv1 : r1.2.Valid (L + r1.1.length) := mkOr_valid (hgp a) (hgp b)
          have hv2 : r2.2.Valid (L + r1.1.length + r2.1.length) :=
            mkAnd_valid (WRef.valid_mono (hgn a) (Nat.le_add_right ..))
                        (WRef.valid_mono (hgn b) (Nat.le_add_right ..))
          exact ⟨WRef.valid_mono hv1 (by omega), by simpa [Nat.add_assoc] using hv2⟩
        | cons _ _ => simp [WRef.Valid]
  | mod _ => simp [WRef.Valid]
  | maj => simp [WRef.Valid]

theorem map_eval_getD (rs : List WRef) (w : List Bool) (d : Bool) (k : ℕ) :
    (rs.map (·.eval w)).getD k d = (rs.getD k (.const d)).eval w := by
  by_cases h : k < rs.length
  · simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · rw [getD_eq_default (rs.map _) k d (by simp; omega)]
    rw [getD_eq_default rs k (.const d) (by omega)]
    rfl

theorem dualRailStep_eval (w : List Bool) {pos neg : List WRef} (g : Gate)
    (hp : ∀ r ∈ pos, r.Valid w.length) (hn : ∀ r ∈ neg, r.Valid w.length) :
    ((dualRailStep w.length pos neg g).2.1.eval (evalGates (dualRailStep w.length pos neg g).1 w),
     (dualRailStep w.length pos neg g).2.2.eval (evalGates (dualRailStep w.length pos neg g).1 w)) =
      dualSemStep (pos.map (·.eval w)) (neg.map (·.eval w)) g := by
  have hgp : ∀ k, (pos.getD k (.const false)).Valid w.length := getD_valid (.const false) hp trivial
  have hgn : ∀ k, (neg.getD k (.const true)).Valid w.length := getD_valid (.const true) hn trivial
  unfold dualRailStep dualSemStep
  cases g.op with
  | not =>
    simp only [evalGates_nil, List.length_map, map_eval_getD]
  | and =>
    cases g.inputs with
    | nil => simp [evalGates_nil, WRef.eval]
    | cons a tl =>
      cases tl with
      | nil => simp only [evalGates_nil, map_eval_getD]
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          set pa := pos.getD a (.const false)
          set pb := pos.getD b (.const false)
          set na := neg.getD a (.const true)
          set nb := neg.getD b (.const true)
          set r1 := mkAnd w.length pa pb
          set w1 := evalGates r1.1 w
          have hw1 : w1.length = w.length + r1.1.length := evalGates_length r1.1 w
          set r2 := mkOr (w.length + r1.1.length) na nb
          have hr1v : r1.2.Valid w1.length := by rw [hw1]; exact mkAnd_valid (hgp a) (hgp b)
          have he1 : r1.2.eval (evalGates (r1.1 ++ r2.1) w) = (pa.eval w && pb.eval w) := by
            rw [evalGates_append, WRef.eval_evalGates r2.1 w1 hr1v]
            exact mkAnd_eval w pa pb
          have he2 : r2.2.eval (evalGates (r1.1 ++ r2.1) w) = (na.eval w || nb.eval w) := by
            rw [evalGates_append]
            have h2 := mkOr_eval w1 na nb
            rw [hw1] at h2
            rw [h2, WRef.eval_evalGates r1.1 w (hgn a), WRef.eval_evalGates r1.1 w (hgn b)]
          simp only [map_eval_getD]
          exact Prod.ext he1 he2
        | cons _ _ => simp [evalGates_nil, WRef.eval]
  | or =>
    cases g.inputs with
    | nil => simp [evalGates_nil, WRef.eval]
    | cons a tl =>
      cases tl with
      | nil => simp only [evalGates_nil, map_eval_getD]
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          set pa := pos.getD a (.const false)
          set pb := pos.getD b (.const false)
          set na := neg.getD a (.const true)
          set nb := neg.getD b (.const true)
          set r1 := mkOr w.length pa pb
          set w1 := evalGates r1.1 w
          have hw1 : w1.length = w.length + r1.1.length := evalGates_length r1.1 w
          set r2 := mkAnd (w.length + r1.1.length) na nb
          have hr1v : r1.2.Valid w1.length := by rw [hw1]; exact mkOr_valid (hgp a) (hgp b)
          have he1 : r1.2.eval (evalGates (r1.1 ++ r2.1) w) = (pa.eval w || pb.eval w) := by
            rw [evalGates_append, WRef.eval_evalGates r2.1 w1 hr1v]
            exact mkOr_eval w pa pb
          have he2 : r2.2.eval (evalGates (r1.1 ++ r2.1) w) = (na.eval w && nb.eval w) := by
            rw [evalGates_append]
            have h2 := mkAnd_eval w1 na nb
            rw [hw1] at h2
            rw [h2, WRef.eval_evalGates r1.1 w (hgn a), WRef.eval_evalGates r1.1 w (hgn b)]
          simp only [map_eval_getD]
          exact Prod.ext he1 he2
        | cons _ _ => simp [evalGates_nil, WRef.eval]
  | mod _ => simp [evalGates_nil, WRef.eval]
  | maj => simp [evalGates_nil, WRef.eval]

def dualRailLoop (L : ℕ) (pos neg : List WRef) : List Gate → List Gate × List WRef × List WRef
  | [] => ([], pos, neg)
  | g :: gs =>
    let step := dualRailStep L pos neg g
    let rest := dualRailLoop (L + step.1.length) (pos ++ [step.2.1]) (neg ++ [step.2.2]) gs
    (step.1 ++ rest.1, rest.2.1, rest.2.2)

theorem dualRailLoop_spec (L : ℕ) (pos neg : List WRef) (gs : List Gate)
    (hp : ∀ r ∈ pos, r.Valid L) (hn : ∀ r ∈ neg, r.Valid L) :
    IsMono2 (dualRailLoop L pos neg gs).1 ∧
    (dualRailLoop L pos neg gs).1.length ≤ 2 * gs.length ∧
    (∀ r ∈ (dualRailLoop L pos neg gs).2.1, r.Valid (L + (dualRailLoop L pos neg gs).1.length)) ∧
    (∀ r ∈ (dualRailLoop L pos neg gs).2.2, r.Valid (L + (dualRailLoop L pos neg gs).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ((dualRailLoop L pos neg gs).2.1.map (·.eval (evalGates (dualRailLoop L pos neg gs).1 w)),
       (dualRailLoop L pos neg gs).2.2.map (·.eval (evalGates (dualRailLoop L pos neg gs).1 w))) =
        dualSem gs (pos.map (·.eval w)) (neg.map (·.eval w))) := by
  induction gs generalizing L pos neg with
  | nil =>
    refine ⟨isMono2_nil, by simp [dualRailLoop], ?_, ?_, ?_⟩
    · simpa [dualRailLoop] using hp
    · simpa [dualRailLoop] using hn
    · intro w _; simp [dualRailLoop, evalGates_nil, dualSem]
  | cons g gs ih =>
    set step := dualRailStep L pos neg g
    have hsm : IsMono2 step.1 := dualRailStep_mono L pos neg g
    have hsl : step.1.length ≤ 2 := dualRailStep_length L pos neg g
    have hsv := dualRailStep_valid g hp hn
    have hp1 : ∀ r ∈ pos ++ [step.2.1], r.Valid (L + step.1.length) := by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact WRef.valid_mono (hp r h) (Nat.le_add_right ..)
      · simp at h; subst h; exact hsv.1
    have hn1 : ∀ r ∈ neg ++ [step.2.2], r.Valid (L + step.1.length) := by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact WRef.valid_mono (hn r h) (Nat.le_add_right ..)
      · simp at h; subst h; exact hsv.2
    have hrest := ih (L + step.1.length) (pos ++ [step.2.1]) (neg ++ [step.2.2]) hp1 hn1
    rcases hrest with ⟨hrm, hrl, hrp, hrn, hre⟩
    refine ⟨isMono2_append hsm hrm, ?_, ?_, ?_, ?_⟩
    · show (step.1 ++ (dualRailLoop (L + step.1.length) (pos ++ [step.2.1]) (neg ++ [step.2.2]) gs).1).length ≤ 2 * (gs.length + 1)
      simp only [List.length_append]
      omega
    · intro r hr
      show r.Valid (L + (step.1 ++ (dualRailLoop (L + step.1.length) (pos ++ [step.2.1]) (neg ++ [step.2.2]) gs).1).length)
      simp only [List.length_append]
      exact WRef.valid_mono (hrp r hr) (by omega)
    · intro r hr
      show r.Valid (L + (step.1 ++ (dualRailLoop (L + step.1.length) (pos ++ [step.2.1]) (neg ++ [step.2.2]) gs).1).length)
      simp only [List.length_append]
      exact WRef.valid_mono (hrn r hr) (by omega)
    · intro w hw
      subst hw
      simp only [dualRailLoop, evalGates_append, dualSem]
      set w1 := evalGates step.1 w
      have hw1 : w1.length = w.length + step.1.length := evalGates_length step.1 w
      have hsub := hre w1 hw1
      rw [hsub]
      have hpeq : (pos ++ [step.2.1]).map (·.eval w1) =
          pos.map (·.eval w) ++ [(dualSemStep (pos.map (·.eval w)) (neg.map (·.eval w)) g).1] := by
        rw [List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro r hr; exact WRef.eval_evalGates step.1 w (hp r hr)
        · have hev := dualRailStep_eval w g hp hn
          have h1 := congrArg Prod.fst hev
          exact congrArg (fun b => [b]) h1
      have hneq : (neg ++ [step.2.2]).map (·.eval w1) =
          neg.map (·.eval w) ++ [(dualSemStep (pos.map (·.eval w)) (neg.map (·.eval w)) g).2] := by
        rw [List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro r hr; exact WRef.eval_evalGates step.1 w (hn r hr)
        · have hev := dualRailStep_eval w g hp hn
          have h2 := congrArg Prod.snd hev
          exact congrArg (fun b => [b]) h2
      rw [hpeq, hneq]

def threshLayer (L : ℕ) (x : WRef) (dp : List WRef) : ℕ → List Gate × List WRef
  | 0 => ([], [.const true])
  | k + 1 =>
    let prev := threshLayer L x dp k
    let L1 := L + prev.1.length
    let r1 := mkAnd L1 (dp.getD k (.const false)) x
    let L2 := L1 + r1.1.length
    let r2 := mkOr L2 (dp.getD (k + 1) (.const false)) r1.2
    (prev.1 ++ r1.1 ++ r2.1, prev.2 ++ [r2.2])

theorem threshLayer_spec (L : ℕ) (x : WRef) (dp : List WRef) (K : ℕ)
    (hx : x.Valid L) (hdp : ∀ r ∈ dp, r.Valid L) :
    IsMono2 (threshLayer L x dp K).1 ∧
    (threshLayer L x dp K).1.length ≤ 2 * K ∧
    (threshLayer L x dp K).2.length = K + 1 ∧
    (∀ r ∈ (threshLayer L x dp K).2, r.Valid (L + (threshLayer L x dp K).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ∀ k ≤ K,
        ((threshLayer L x dp K).2.getD k (.const false)).eval
            (evalGates (threshLayer L x dp K).1 w) =
          if k = 0 then true
          else ((dp.getD k (.const false)).eval w ||
                ((dp.getD (k - 1) (.const false)).eval w && x.eval w))) := by
  induction K with
  | zero =>
    refine ⟨isMono2_nil, by simp [threshLayer], by simp [threshLayer], ?_, ?_⟩
    · intro r hr; simp [threshLayer] at hr; subst hr; trivial
    · intro w _ k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [threshLayer, WRef.eval]
  | succ K ih =>
    rcases ih with ⟨hmP, hlP, hlenP, hvP, hevP⟩
    set prev := threshLayer L x dp K
    set L1 := L + prev.1.length
    set a := dp.getD K (.const false)
    set b := dp.getD (K + 1) (.const false)
    have haL : a.Valid L := getD_valid (.const false) hdp trivial K
    have hbL : b.Valid L := getD_valid (.const false) hdp trivial (K + 1)
    set r1 := mkAnd L1 a x
    set L2 := L1 + r1.1.length
    set r2 := mkOr L2 b r1.2
    have h1l : r1.1.length ≤ 1 := mkAnd_length L1 a x
    have h2l : r2.1.length ≤ 1 := mkOr_length L2 b r1.2
    have h1v : r1.2.Valid L2 :=
      mkAnd_valid (WRef.valid_mono haL (Nat.le_add_right ..))
                  (WRef.valid_mono hx (Nat.le_add_right ..))
    have h2v : r2.2.Valid (L2 + r2.1.length) :=
      mkOr_valid (WRef.valid_mono hbL (by omega)) h1v
    refine ⟨isMono2_append (isMono2_append hmP (mkAnd_mono L1 a x)) (mkOr_mono L2 b r1.2), ?_, ?_, ?_, ?_⟩
    · show (prev.1 ++ r1.1 ++ r2.1).length ≤ 2 * (K + 1)
      simp only [List.length_append]
      omega
    · show (prev.2 ++ [r2.2]).length = K + 1 + 1
      simp only [List.length_append, List.length_singleton]
      omega
    · intro r hr
      simp only [threshLayer, List.mem_append, List.mem_singleton] at hr
      show r.Valid (L + (prev.1 ++ r1.1 ++ r2.1).length)
      simp only [List.length_append]
      rcases hr with hr | rfl
      · exact WRef.valid_mono (hvP r hr) (by omega)
      · exact WRef.valid_mono h2v (by omega)
    · intro w hw k hk
      subst hw
      show ((prev.2 ++ [r2.2]).getD k (.const false)).eval
            (evalGates (prev.1 ++ r1.1 ++ r2.1) w) = _
      set w1 := evalGates prev.1 w
      have hw1 : w1.length = w.length + prev.1.length := evalGates_length prev.1 w
      set w2 := evalGates r1.1 w1
      have hw2 : w2.length = w.length + prev.1.length + r1.1.length := by
        rw [evalGates_length, hw1]
      set w3 := evalGates r2.1 w2
      have htot : evalGates (prev.1 ++ r1.1 ++ r2.1) w = w3 := by
        simp [w3, w2, w1, evalGates_append]
      rw [htot]
      by_cases hlt : k ≤ K
      · have hpos : k < prev.2.length := by omega
        rw [getD_append_left prev.2 [r2.2] k (.const false) hpos]
        have hrk : (prev.2.getD k (.const false)).Valid w1.length := by
          rw [hw1]; exact getD_valid (.const false) hvP trivial k
        have hstep1 : (prev.2.getD k (.const false)).eval w3 = (prev.2.getD k (.const false)).eval w1 := by
          have : w3 = evalGates (r1.1 ++ r2.1) w1 := by simp [w3, w2, evalGates_append]
          rw [this, WRef.eval_evalGates _ w1 hrk]
        rw [hstep1]
        exact hevP w rfl k hlt
      · have hkeq : k = K + 1 := by omega
        subst hkeq
        rw [getD_append_right prev.2 [r2.2] (K + 1) (.const false) (by omega)]
        simp [hlenP]
        have h2e : r2.2.eval w3 = (b.eval w2 || r1.2.eval w2) := by
          have := mkOr_eval w2 b r1.2
          rwa [hw2] at this
        have h1e : r1.2.eval w2 = (a.eval w1 && x.eval w1) := by
          have := mkAnd_eval w1 a x
          rwa [hw1] at this
        rw [h2e, h1e]
        have hbw : b.eval w2 = b.eval w := by
          have : w2 = evalGates (prev.1 ++ r1.1) w := by simp [w2, w1, evalGates_append]
          rw [this, WRef.eval_evalGates _ w hbL]
        have haw : a.eval w1 = a.eval w := WRef.eval_evalGates _ w haL
        have hxw : x.eval w1 = x.eval w := WRef.eval_evalGates _ w hx
        rw [hbw, haw, hxw]
        simp [a, b]

def threshDP (L K : ℕ) : List WRef → List Gate × List WRef
  | [] => ([], .const true :: List.replicate K (.const false))
  | x :: xs =>
    let rest := threshDP L K xs
    let layer := threshLayer (L + rest.1.length) x rest.2 K
    (rest.1 ++ layer.1, layer.2)

theorem threshDP_spec (L K : ℕ) (xs : List WRef) (hxs : ∀ r ∈ xs, r.Valid L) :
    IsMono2 (threshDP L K xs).1 ∧
    (threshDP L K xs).1.length ≤ 2 * xs.length * K ∧
    (threshDP L K xs).2.length = K + 1 ∧
    (∀ r ∈ (threshDP L K xs).2, r.Valid (L + (threshDP L K xs).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ∀ k ≤ K,
        ((threshDP L K xs).2.getD k (.const false)).eval (evalGates (threshDP L K xs).1 w) =
          decide (k ≤ (xs.map (·.eval w)).count true)) := by
  induction xs with
  | nil =>
    refine ⟨isMono2_nil, by simp [threshDP], by simp [threshDP], ?_, ?_⟩
    · intro r hr
      simp [threshDP] at hr
      rcases hr with rfl | ⟨_, rfl⟩ <;> trivial
    · intro w _ k hk
      cases k with
      | zero => simp [threshDP, WRef.eval]
      | succ k' =>
        have hlt : k' < K := by omega
        simp [threshDP, List.getD, hlt, WRef.eval]
  | cons x xs ih =>
    have hxL : x.Valid L := hxs x (List.mem_cons_self ..)
    have hxsL : ∀ r ∈ xs, r.Valid L := fun r hr => hxs r (List.mem_cons_of_mem _ hr)
    rcases ih hxsL with ⟨hmR, hlR, hlenR, hvR, hevR⟩
    set rest := threshDP L K xs
    set L1 := L + rest.1.length
    have hx1 : x.Valid L1 := WRef.valid_mono hxL (Nat.le_add_right ..)
    have hlayer := threshLayer_spec L1 x rest.2 K hx1 hvR
    rcases hlayer with ⟨hmL, hlL, hlenL, hvL, hevL⟩
    refine ⟨isMono2_append hmR hmL, ?_, hlenL, ?_, ?_⟩
    · show (rest.1 ++ (threshLayer L1 x rest.2 K).1).length ≤ 2 * (xs.length + 1) * K
      simp only [List.length_append]
      have hmul : 2 * (xs.length + 1) * K = 2 * xs.length * K + 2 * K := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    · intro r hr
      show r.Valid (L + (rest.1 ++ (threshLayer L1 x rest.2 K).1).length)
      simp only [List.length_append]
      exact WRef.valid_mono (hvL r hr) (by omega)
    · intro w hw k hk
      subst hw
      show ((threshLayer (w.length + rest.1.length) x rest.2 K).2.getD k (.const false)).eval
            (evalGates (rest.1 ++ (threshLayer (w.length + rest.1.length) x rest.2 K).1) w) = _
      rw [evalGates_append]
      set w1 := evalGates rest.1 w
      have hw1 : w1.length = w.length + rest.1.length := evalGates_length rest.1 w
      have hstep := hevL w1 hw1 k hk
      rw [hstep]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hevR w rfl (k' + 1) hk, hevR w rfl k' (by omega)]
        rw [WRef.eval_evalGates rest.1 w hxL]
        simp only [List.map_cons, List.count_cons]
        cases hxv : x.eval w <;> (simp; try omega)

def omitWire (n i : ℕ) : List WRef :=
  ((List.range n).filter (fun k => decide (k ≠ i))).map WRef.wire

theorem omitWire_length_le (n i : ℕ) : (omitWire n i).length ≤ n := by
  unfold omitWire
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem omitWire_valid (n L i : ℕ) (hn : n ≤ L) :
    ∀ r ∈ omitWire n i, r.Valid L := by
  intro r hr
  unfold omitWire at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩
  rw [List.mem_filter, List.mem_range] at hk
  show k < L
  omega

def omitThreshLoop (n L l : ℕ) : ℕ → List Gate × List WRef
  | 0 => ([], [])
  | m + 1 =>
    let prev := omitThreshLoop n L l m
    let td := threshDP (L + prev.1.length) l (omitWire n m)
    (prev.1 ++ td.1, prev.2 ++ [td.2.getD l (.const false)])

theorem omitThreshLoop_spec (n L l m : ℕ) (hn : n ≤ L) :
    IsMono2 (omitThreshLoop n L l m).1 ∧
    (omitThreshLoop n L l m).1.length ≤ m * (2 * n * l) ∧
    (omitThreshLoop n L l m).2.length = m ∧
    (∀ r ∈ (omitThreshLoop n L l m).2, r.Valid (L + (omitThreshLoop n L l m).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ∀ i < m,
        ((omitThreshLoop n L l m).2.getD i (.const false)).eval
            (evalGates (omitThreshLoop n L l m).1 w) =
          decide (l ≤ ((omitWire n i).map (·.eval w)).count true)) := by
  induction m with
  | zero =>
    refine ⟨isMono2_nil, by simp [omitThreshLoop], by simp [omitThreshLoop], ?_, ?_⟩
    · intro r hr; simp [omitThreshLoop] at hr
    · intro _ _ i hi; omega
  | succ m ih =>
    rcases ih with ⟨hmP, hlP, hlenP, hvP, hevP⟩
    set prev := omitThreshLoop n L l m
    set L1 := L + prev.1.length
    have how : ∀ r ∈ omitWire n m, r.Valid L1 := omitWire_valid n L1 m (by omega)
    have htd := threshDP_spec L1 l (omitWire n m) how
    rcases htd with ⟨hmT, hlT, _, hvT, hevT⟩
    set td := threshDP L1 l (omitWire n m)
    refine ⟨isMono2_append hmP hmT, ?_, ?_, ?_, ?_⟩
    · show (prev.1 ++ td.1).length ≤ (m + 1) * (2 * n * l)
      rw [List.length_append]
      have hlen_om : (omitWire n m).length ≤ n := omitWire_length_le n m
      have htd_bound : td.1.length ≤ 2 * n * l := by
        have h1 : 2 * (omitWire n m).length * l ≤ 2 * n * l :=
          Nat.mul_le_mul_right l (Nat.mul_le_mul_left 2 hlen_om)
        omega
      have hmul : (m + 1) * (2 * n * l) = m * (2 * n * l) + 2 * n * l := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · show (prev.2 ++ [td.2.getD l (.const false)]).length = m + 1
      simp [hlenP]
    · intro r hr
      show r.Valid (L + (prev.1 ++ td.1).length)
      simp only [omitThreshLoop, List.mem_append, List.mem_singleton] at hr
      rw [List.length_append]
      rcases hr with hr | rfl
      · exact WRef.valid_mono (hvP r hr) (by omega)
      · exact WRef.valid_mono (getD_valid (.const false) hvT trivial l) (by omega)
    · intro w hw i hi
      subst hw
      show ((prev.2 ++ [td.2.getD l (.const false)]).getD i (.const false)).eval
            (evalGates (prev.1 ++ td.1) w) = _
      rw [evalGates_append]
      set w1 := evalGates prev.1 w
      have hw1 : w1.length = w.length + prev.1.length := evalGates_length prev.1 w
      by_cases hlt : i < m
      · rw [getD_append_left prev.2 _ i (.const false) (by omega)]
        have hvi : (prev.2.getD i (.const false)).Valid w1.length := by
          rw [hw1]; exact getD_valid (.const false) hvP trivial i
        rw [WRef.eval_evalGates td.1 w1 hvi]
        exact hevP w rfl i hlt
      · have him : i = m := by omega
        subst him
        rw [getD_append_right prev.2 _ i (.const false) (by omega)]
        simp only [hlenP, Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
        have hte := hevT w1 hw1 l (le_refl l)
        simp only [List.getD] at hte
        rw [hte]
        have hmap : (omitWire n i).map (·.eval w1) = (omitWire n i).map (·.eval w) := by
          apply List.map_congr_left
          intro r hr
          exact WRef.eval_evalGates prev.1 w (omitWire_valid n w.length i hn r hr)
        rw [hmap]

def zipAndLoop (L : ℕ) : List WRef → List WRef → List Gate × List WRef
  | [], _ => ([], [])
  | _, [] => ([], [])
  | a :: as, b :: bs =>
    let r := mkAnd L a b
    let rest := zipAndLoop (L + r.1.length) as bs
    (r.1 ++ rest.1, r.2 :: rest.2)

theorem zipAndLoop_spec (L : ℕ) (as bs : List WRef)
    (has : ∀ r ∈ as, r.Valid L) (hbs : ∀ r ∈ bs, r.Valid L) :
    IsMono2 (zipAndLoop L as bs).1 ∧
    (zipAndLoop L as bs).1.length ≤ as.length ∧
    (zipAndLoop L as bs).2.length = min as.length bs.length ∧
    (∀ r ∈ (zipAndLoop L as bs).2, r.Valid (L + (zipAndLoop L as bs).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ∀ i < min as.length bs.length,
        ((zipAndLoop L as bs).2.getD i (.const false)).eval (evalGates (zipAndLoop L as bs).1 w) =
          ((as.getD i (.const false)).eval w && (bs.getD i (.const false)).eval w)) := by
  induction as generalizing L bs with
  | nil =>
    refine ⟨isMono2_nil, by simp [zipAndLoop], by simp [zipAndLoop], ?_, ?_⟩
    · intro r hr; simp [zipAndLoop] at hr
    · intro _ _ i hi; simp at hi
  | cons a as ih =>
    cases bs with
    | nil =>
      refine ⟨isMono2_nil, by simp [zipAndLoop], by simp [zipAndLoop], ?_, ?_⟩
      · intro r hr; simp [zipAndLoop] at hr
      · intro _ _ i hi; simp at hi
    | cons b bs =>
      have haL : a.Valid L := has a (List.mem_cons_self ..)
      have hbL : b.Valid L := hbs b (List.mem_cons_self ..)
      have hasL : ∀ r ∈ as, r.Valid L := fun r hr => has r (List.mem_cons_of_mem _ hr)
      have hbsL : ∀ r ∈ bs, r.Valid L := fun r hr => hbs r (List.mem_cons_of_mem _ hr)
      set r := mkAnd L a b
      have hrl : r.1.length ≤ 1 := mkAnd_length L a b
      have hrm : IsMono2 r.1 := mkAnd_mono L a b
      have hrv : r.2.Valid (L + r.1.length) := mkAnd_valid haL hbL
      have hrest := ih (L + r.1.length) bs
        (fun x hx => WRef.valid_mono (hasL x hx) (Nat.le_add_right ..))
        (fun x hx => WRef.valid_mono (hbsL x hx) (Nat.le_add_right ..))
      rcases hrest with ⟨hRm, hRl, hRlen, hRv, hRev⟩
      set rest := zipAndLoop (L + r.1.length) as bs
      refine ⟨isMono2_append hrm hRm, ?_, ?_, ?_, ?_⟩
      · show (r.1 ++ rest.1).length ≤ (a :: as).length
        simp only [List.length_append, List.length_cons]
        omega
      · show (r.2 :: rest.2).length = min (a :: as).length (b :: bs).length
        simp only [List.length_cons, hRlen]
        omega
      · intro x hx
        show x.Valid (L + (r.1 ++ rest.1).length)
        simp only [zipAndLoop, List.mem_cons] at hx
        rw [List.length_append]
        rcases hx with rfl | hx
        · exact WRef.valid_mono hrv (by omega)
        · exact WRef.valid_mono (hRv x hx) (by omega)
      · intro w hw i hi
        subst hw
        show ((r.2 :: rest.2).getD i (.const false)).eval (evalGates (r.1 ++ rest.1) w) = _
        rw [evalGates_append]
        set w1 := evalGates r.1 w
        have hw1 : w1.length = w.length + r.1.length := evalGates_length r.1 w
        cases i with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          have hv1 : r.2.Valid w1.length := by rw [hw1]; exact hrv
          rw [WRef.eval_evalGates rest.1 w1 hv1]
          exact mkAnd_eval w a b
        | succ i' =>
          simp only [List.getD, List.getElem?_cons_succ]
          have hi' : i' < min as.length bs.length := by
            simp only [List.length_cons] at hi
            omega
          have hsub := hRev w1 hw1 i' hi'
          simp only [List.getD] at hsub
          rw [hsub]
          have ha' : (as.getD i' (.const false)).Valid w.length := getD_valid (.const false) hasL trivial i'
          have hb' : (bs.getD i' (.const false)).Valid w.length := getD_valid (.const false) hbsL trivial i'
          have hea := WRef.eval_evalGates r.1 w ha'
          have heb := WRef.eval_evalGates r.1 w hb'
          simp only [List.getD] at hea heb
          rw [hea, heb]

theorem list_count_true_range {n : ℕ} (p : ℕ → Bool) :
    ((List.range n).map p).count true =
      (Finset.univ.filter (fun i : Fin n => p i.1 = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, List.map_singleton, List.count_singleton]
    rw [ih]
    have hsplit : (Finset.univ.filter (fun i : Fin (n + 1) => p i.1 = true)).card =
        (Finset.univ.filter (fun i : Fin n => p i.1 = true)).card +
          if p n = true then 1 else 0 := by
      simp only [Finset.card_filter]
      exact Fin.sum_univ_castSucc (fun i : Fin (n + 1) => if p i.1 = true then 1 else 0)
    rw [hsplit]
    cases hp : p n <;> simp

theorem count_allWires {n : ℕ} (x : Fin n → Bool) (w : List Bool)
    (hw : ∀ k < n, w.getD k false = (List.ofFn x).getD k false) :
    (((List.range n).map WRef.wire).map (·.eval w)).count true =
      (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  rw [List.map_map]
  have heq : (List.range n).map (WRef.eval w ∘ WRef.wire) =
      (List.range n).map (fun k => if h : k < n then x ⟨k, h⟩ else false) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_apply, WRef.eval, hk, ↓reduceDIte]
    rw [hw k hk]
    simp [List.getD, hk]
  rw [heq, list_count_true_range]
  congr 1
  ext i
  simp

theorem count_omitWire {n : ℕ} (x : Fin n → Bool) (w : List Bool)
    (hw : ∀ k < n, w.getD k false = (List.ofFn x).getD k false) (i : Fin n) :
    ((omitWire n i.1).map (·.eval w)).count true =
      (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)).card := by
  unfold omitWire
  rw [List.map_map]
  have h1 : ∀ (l : List ℕ) (f : ℕ → Bool) (q : ℕ → Bool),
      ((l.filter q).map f).count true = (l.map (fun k => q k && f k)).count true := by
    intro l f q
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons]
      cases hq : q a <;> simp [List.count_cons, ih]
  rw [h1]
  have heq : (List.range n).map (fun k => decide (k ≠ i.1) && (WRef.eval w ∘ WRef.wire) k) =
      (List.range n).map (fun k => if h : k < n then decide (k ≠ i.1) && x ⟨k, h⟩ else false) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_apply, WRef.eval, hk, ↓reduceDIte]
    rw [hw k hk]
    simp [List.getD, hk]
  rw [heq, list_count_true_range]
  congr 1
  ext p
  simp [Fin.ext_iff]

theorem card_omit_eq {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)).card +
      (if x i = true then 1 else 0) =
    (Finset.univ.filter (fun p : Fin n => x p = true)).card := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true))
      (Finset.univ.filter (fun p : Fin n => p = i ∧ x p = true)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact h1.1 h2.1
  have hunion :
      (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)) ∪
      (Finset.univ.filter (fun p : Fin n => p = i ∧ x p = true)) =
      Finset.univ.filter (fun p : Fin n => x p = true) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : p = i <;> simp [h]
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  cases hxi : x i
  · have : Finset.univ.filter (fun p : Fin n => p = i ∧ x p = true) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; rw [hxi] at h; exact Bool.false_ne_true h
    simp [this]
  · have : Finset.univ.filter (fun p : Fin n => p = i ∧ x p = true) = {i} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hxi⟩
    simp [this]

def andAll (L : ℕ) : List WRef → List Gate × WRef
  | [] => ([], .const true)
  | r :: rs =>
    let rest := andAll L rs
    let m := mkAnd (L + rest.1.length) r rest.2
    (rest.1 ++ m.1, m.2)

theorem andAll_spec (L : ℕ) (rs : List WRef) (hrs : ∀ r ∈ rs, r.Valid L) :
    IsMono2 (andAll L rs).1 ∧
    (andAll L rs).1.length ≤ rs.length ∧
    (andAll L rs).2.Valid (L + (andAll L rs).1.length) ∧
    (∀ w : List Bool, w.length = L →
      (andAll L rs).2.eval (evalGates (andAll L rs).1 w) = (rs.map (·.eval w)).all id) := by
  induction rs with
  | nil =>
    refine ⟨isMono2_nil, by simp [andAll], by simp [andAll, WRef.Valid], ?_⟩
    intro w _; simp [andAll, WRef.eval, evalGates_nil]
  | cons r rs ih =>
    have hrL : r.Valid L := hrs r (List.mem_cons_self ..)
    have hrsL : ∀ x ∈ rs, x.Valid L := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    rcases ih hrsL with ⟨hmR, hlR, hvR, hevR⟩
    set rest := andAll L rs
    set m := mkAnd (L + rest.1.length) r rest.2
    have hml : m.1.length ≤ 1 := mkAnd_length (L + rest.1.length) r rest.2
    have hmv : m.2.Valid (L + rest.1.length + m.1.length) :=
      mkAnd_valid (WRef.valid_mono hrL (Nat.le_add_right ..)) hvR
    refine ⟨isMono2_append hmR (mkAnd_mono (L + rest.1.length) r rest.2), ?_, ?_, ?_⟩
    · show (rest.1 ++ m.1).length ≤ rs.length + 1
      rw [List.length_append]; omega
    · show m.2.Valid (L + (rest.1 ++ m.1).length)
      rw [List.length_append]
      exact WRef.valid_mono hmv (by omega)
    · intro w hw
      subst hw
      show m.2.eval (evalGates (rest.1 ++ m.1) w) = _
      rw [evalGates_append]
      set w1 := evalGates rest.1 w
      have hw1 : w1.length = w.length + rest.1.length := evalGates_length rest.1 w
      have hm := mkAnd_eval w1 r rest.2
      rw [hw1] at hm
      rw [hm, WRef.eval_evalGates rest.1 w hrL, hevR w rfl]
      simp

def orAll (L : ℕ) : List WRef → List Gate × WRef
  | [] => ([], .const false)
  | r :: rs =>
    let rest := orAll L rs
    let m := mkOr (L + rest.1.length) r rest.2
    (rest.1 ++ m.1, m.2)

theorem orAll_spec (L : ℕ) (rs : List WRef) (hrs : ∀ r ∈ rs, r.Valid L) :
    IsMono2 (orAll L rs).1 ∧
    (orAll L rs).1.length ≤ rs.length ∧
    (orAll L rs).2.Valid (L + (orAll L rs).1.length) ∧
    (∀ w : List Bool, w.length = L →
      (orAll L rs).2.eval (evalGates (orAll L rs).1 w) = (rs.map (·.eval w)).any id) := by
  induction rs with
  | nil =>
    refine ⟨isMono2_nil, by simp [orAll], by simp [orAll, WRef.Valid], ?_⟩
    intro w _; simp [orAll, WRef.eval, evalGates_nil]
  | cons r rs ih =>
    have hrL : r.Valid L := hrs r (List.mem_cons_self ..)
    have hrsL : ∀ x ∈ rs, x.Valid L := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    rcases ih hrsL with ⟨hmR, hlR, hvR, hevR⟩
    set rest := orAll L rs
    set m := mkOr (L + rest.1.length) r rest.2
    have hml : m.1.length ≤ 1 := mkOr_length (L + rest.1.length) r rest.2
    have hmv : m.2.Valid (L + rest.1.length + m.1.length) :=
      mkOr_valid (WRef.valid_mono hrL (Nat.le_add_right ..)) hvR
    refine ⟨isMono2_append hmR (mkOr_mono (L + rest.1.length) r rest.2), ?_, ?_, ?_⟩
    · show (rest.1 ++ m.1).length ≤ rs.length + 1
      rw [List.length_append]; omega
    · show m.2.Valid (L + (rest.1 ++ m.1).length)
      rw [List.length_append]
      exact WRef.valid_mono hmv (by omega)
    · intro w hw
      subst hw
      show m.2.eval (evalGates (rest.1 ++ m.1) w) = _
      rw [evalGates_append]
      set w1 := evalGates rest.1 w
      have hw1 : w1.length = w.length + rest.1.length := evalGates_length rest.1 w
      have hm := mkOr_eval w1 r rest.2
      rw [hw1] at hm
      rw [hm, WRef.eval_evalGates rest.1 w hrL, hevR w rfl]
      simp

theorem le_of_testBit_imp (t : ℕ) :
    ∀ a b : ℕ, a < 2 ^ t → (∀ r < t, a.testBit r = true → b.testBit r = true) → a ≤ b := by
  induction t with
  | zero =>
    intro a b ha _
    simp at ha
    omega
  | succ t ih =>
    intro a b ha himp
    have ha2 : a / 2 < 2 ^ t := by
      have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdiv : a / 2 ≤ b / 2 := by
      apply ih (a / 2) (b / 2) ha2
      intro r hr hbit
      have h1 : a.testBit (r + 1) = true := by simpa [Nat.testBit_succ] using hbit
      have h2 := himp (r + 1) (by omega) h1
      simpa [Nat.testBit_succ] using h2
    have h0 : a % 2 ≤ b % 2 := by
      by_cases hmod : a % 2 = 0
      · omega
      · have ha0 : a.testBit 0 = true := by
          rw [Nat.testBit_zero]; simp [show a % 2 = 1 by omega]
        have hb0 := himp 0 (by omega) ha0
        rw [Nat.testBit_zero] at hb0
        have hb1 : b % 2 = 1 := by simpa using hb0
        omega
    omega

theorem testBit_div_two_pow (m s r : ℕ) :
    (m / 2 ^ s).testBit r = m.testBit (s + r) := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

theorem ge_pow_of_testBit_true (m j : ℕ) (h : m.testBit j = true) :
    2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j ≤ m := by
  have hbit : m / 2 ^ j % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h
    have hne : m / 2 ^ j % 2 ≠ 0 := by simpa using h
    omega
  have hdiv : m / 2 ^ j = 2 * (m / 2 ^ (j + 1)) + 1 := by
    have hq : (m / 2 ^ j) / 2 = m / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    omega
  have hle : (m / 2 ^ j) * 2 ^ j ≤ m := Nat.div_mul_le_self m (2 ^ j)
  rw [hdiv] at hle
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmul : (2 * (m / 2 ^ (j + 1)) + 1) * 2 ^ j = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j := by
    rw [Nat.add_mul, Nat.one_mul, hpow]; ring
  omega

theorem testBit_true_of_mod_ge (m j : ℕ)
    (h : 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j ≤ m) :
    m.testBit j = true := by
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod : m % 2 ^ (j + 1) ≥ 2 ^ j := by
    have := Nat.div_add_mod m (2 ^ (j + 1))
    omega
  have hlt : m % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt m (Nat.two_pow_pos _)
  have hq : m / 2 ^ j = 2 * (m / 2 ^ (j + 1)) + 1 := by
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have h1 : (2 * (m / 2 ^ (j + 1)) + 1) * 2 ^ j ≤ m := by
      rw [Nat.add_mul, Nat.one_mul]; nlinarith
    have h2 : m < (2 * (m / 2 ^ (j + 1)) + 2) * 2 ^ j := by
      have := Nat.div_add_mod m (2 ^ (j + 1))
      rw [Nat.add_mul]; nlinarith
    have hdiv1 : 2 * (m / 2 ^ (j + 1)) + 1 ≤ m / 2 ^ j := (Nat.le_div_iff_mul_le hpos).mpr h1
    have hdiv2 : m / 2 ^ j < 2 * (m / 2 ^ (j + 1)) + 2 := (Nat.div_lt_iff_lt_mul hpos).mpr h2
    omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, hq]
  simp

def maskRefs (negBits : List WRef) (t p : ℕ) : List WRef :=
  ((List.range t).filter (fun r => !(p.testBit r))).map (fun r => negBits.getD r (.const false))

theorem maskRefs_length_le (negBits : List WRef) (t p : ℕ) :
    (maskRefs negBits t p).length ≤ t := by
  unfold maskRefs
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem maskRefs_valid {L : ℕ} {negBits : List WRef} (hnb : ∀ r ∈ negBits, r.Valid L) (t p : ℕ) :
    ∀ r ∈ maskRefs negBits t p, r.Valid L := by
  intro r hr
  unfold maskRefs at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨k, _, rfl⟩
  exact getD_valid (.const false) hnb trivial k

theorem maskRefs_all_eval (w : List Bool) (negBits : List WRef) (t p : ℕ) :
    ((maskRefs negBits t p).map (·.eval w)).all id = true ↔
      ∀ r < t, p.testBit r = false → (negBits.getD r (.const false)).eval w = true := by
  unfold maskRefs
  rw [List.map_map, List.all_eq_true]
  constructor
  · intro h r hr hp
    have hmem : (negBits.getD r (.const false)).eval w ∈
        List.map (WRef.eval w ∘ fun r => negBits.getD r (.const false))
          ((List.range t).filter (fun r => !p.testBit r)) := by
      rw [List.mem_map]
      refine ⟨r, ?_, rfl⟩
      rw [List.mem_filter, List.mem_range]
      exact ⟨hr, by simp [hp]⟩
    simpa using h _ hmem
  · intro h b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨r, hr, rfl⟩
    rw [List.mem_filter, List.mem_range] at hr
    have hp : p.testBit r = false := by cases hpr : p.testBit r <;> simp [hpr] at hr ⊢
    simpa using h r hr.1 hp

def maskList (L : ℕ) (negBits : List WRef) (t : ℕ) : ℕ → List Gate × List WRef
  | 0 => ([], [])
  | m + 1 =>
    let prev := maskList L negBits t m
    let a := andAll (L + prev.1.length) (maskRefs negBits t m)
    (prev.1 ++ a.1, prev.2 ++ [a.2])

theorem maskList_spec (L : ℕ) (negBits : List WRef) (t M : ℕ)
    (hnb : ∀ r ∈ negBits, r.Valid L) :
    IsMono2 (maskList L negBits t M).1 ∧
    (maskList L negBits t M).1.length ≤ M * t ∧
    (maskList L negBits t M).2.length = M ∧
    (∀ r ∈ (maskList L negBits t M).2, r.Valid (L + (maskList L negBits t M).1.length)) ∧
    (∀ w : List Bool, w.length = L →
      ∀ p < M,
        ((maskList L negBits t M).2.getD p (.const false)).eval
            (evalGates (maskList L negBits t M).1 w) = true ↔
          ∀ r < t, p.testBit r = false → (negBits.getD r (.const false)).eval w = true) := by
  induction M with
  | zero =>
    refine ⟨isMono2_nil, by simp [maskList], by simp [maskList], ?_, ?_⟩
    · intro r hr; simp [maskList] at hr
    · intro _ _ p hp; omega
  | succ M ih =>
    rcases ih with ⟨hmP, hlP, hlenP, hvP, hevP⟩
    set prev := maskList L negBits t M
    set L1 := L + prev.1.length
    have hmr : ∀ r ∈ maskRefs negBits t M, r.Valid L1 :=
      maskRefs_valid (fun r hr => WRef.valid_mono (hnb r hr) (Nat.le_add_right ..)) t M
    have ha := andAll_spec L1 (maskRefs negBits t M) hmr
    set a := andAll L1 (maskRefs negBits t M)
    refine ⟨isMono2_append hmP ha.1, ?_, ?_, ?_, ?_⟩
    · show (prev.1 ++ a.1).length ≤ (M + 1) * t
      rw [List.length_append]
      have hml := maskRefs_length_le negBits t M
      have hmul : (M + 1) * t = M * t + t := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · show (prev.2 ++ [a.2]).length = M + 1
      simp [hlenP]
    · intro r hr
      show r.Valid (L + (prev.1 ++ a.1).length)
      simp only [maskList, List.mem_append, List.mem_singleton] at hr
      rw [List.length_append]
      rcases hr with hr | rfl
      · exact WRef.valid_mono (hvP r hr) (by omega)
      · exact WRef.valid_mono ha.2.2.1 (by omega)
    · intro w hw p hp
      subst hw
      show ((prev.2 ++ [a.2]).getD p (.const false)).eval (evalGates (prev.1 ++ a.1) w) = true ↔ _
      rw [evalGates_append]
      set w1 := evalGates prev.1 w
      have hw1 : w1.length = w.length + prev.1.length := evalGates_length prev.1 w
      by_cases hlt : p < M
      · rw [getD_append_left prev.2 _ p (.const false) (by omega)]
        have hvp : (prev.2.getD p (.const false)).Valid w1.length := by
          rw [hw1]; exact getD_valid (.const false) hvP trivial p
        rw [WRef.eval_evalGates a.1 w1 hvp]
        exact hevP w rfl p hlt
      · have hpM : p = M := by omega
        subst hpM
        rw [getD_append_right prev.2 _ p (.const false) (by omega)]
        simp only [hlenP, Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [ha.2.2.2 w1 hw1, maskRefs_all_eval]
        constructor <;> intro hall r hr hpr
        · have h1 := hall r hr hpr
          rwa [WRef.eval_evalGates prev.1 w (getD_valid (.const false) hnb trivial r)] at h1
        · rw [WRef.eval_evalGates prev.1 w (getD_valid (.const false) hnb trivial r)]
          exact hall r hr hpr

def bitStep (L j t : ℕ) (tRefs negBits : List WRef) : List Gate × WRef :=
  let ml := maskList L negBits t (2 ^ t)
  let L1 := L + ml.1.length
  let tSel := (List.range (2 ^ t)).map (fun p => tRefs.getD (2 ^ (j + 1) * p + 2 ^ j) (.const false))
  let z := zipAndLoop L1 ml.2 tSel
  let L2 := L1 + z.1.length
  let dBit := orAll L2 z.2
  let L3 := L2 + dBit.1.length
  let nBit := mkNot L3 dBit.2
  (ml.1 ++ z.1 ++ dBit.1 ++ nBit.1, nBit.2)

theorem bitStep_spec (L j t : ℕ) (tRefs negBits : List WRef)
    (htr : ∀ r ∈ tRefs, r.Valid L) (hnb : ∀ r ∈ negBits, r.Valid L) :
    IsFanInTwo (bitStep L j t tRefs negBits).1 ∧
    ((bitStep L j t tRefs negBits).1.filter (fun g => g.op.eval [true] = false)).length ≤ 1 ∧
    (bitStep L j t tRefs negBits).1.length ≤ 2 ^ t * (t + 2) + 1 ∧
    (bitStep L j t tRefs negBits).2.Valid (L + (bitStep L j t tRefs negBits).1.length) ∧
    (∀ (w : List Bool) (c : ℕ), w.length = L →
      c < 2 ^ (j + 1 + t) →
      (∀ k, (tRefs.getD k (.const false)).eval w = decide (k ≤ c)) →
      (∀ r < t, (negBits.getD r (.const false)).eval w = !(c.testBit (j + 1 + r))) →
      (bitStep L j t tRefs negBits).2.eval (evalGates (bitStep L j t tRefs negBits).1 w) =
        !(c.testBit j)) := by
  have hml := maskList_spec L negBits t (2 ^ t) hnb
  set ml := maskList L negBits t (2 ^ t)
  set L1 := L + ml.1.length
  set tSel := (List.range (2 ^ t)).map (fun p => tRefs.getD (2 ^ (j + 1) * p + 2 ^ j) (.const false))
  have htSelV : ∀ r ∈ tSel, r.Valid L1 := by
    intro r hr; rw [List.mem_map] at hr; rcases hr with ⟨p, _, rfl⟩
    exact WRef.valid_mono (getD_valid (.const false) htr trivial _) (Nat.le_add_right ..)
  have hz := zipAndLoop_spec L1 ml.2 tSel hml.2.2.2.1 htSelV
  set z := zipAndLoop L1 ml.2 tSel
  set L2 := L1 + z.1.length
  have hd := orAll_spec L2 z.2 hz.2.2.2.1
  set dBit := orAll L2 z.2
  set L3 := L2 + dBit.1.length
  set nBit := mkNot L3 dBit.2
  have hmono_pre : IsMono2 (ml.1 ++ z.1 ++ dBit.1) :=
    isMono2_append (isMono2_append hml.1 hz.1) hd.1
  refine ⟨isFanInTwo_append (isMono2_to_fanInTwo hmono_pre) (mkNot_fanInTwo L3 dBit.2), ?_, ?_, ?_, ?_⟩
  · show ((ml.1 ++ z.1 ++ dBit.1 ++ nBit.1).filter (fun g => g.op.eval [true] = false)).length ≤ 1
    rw [List.filter_append, List.length_append, isMono2_notCount_zero hmono_pre, Nat.zero_add]
    exact mkNot_notCount L3 dBit.2
  · show (ml.1 ++ z.1 ++ dBit.1 ++ nBit.1).length ≤ 2 ^ t * (t + 2) + 1
    simp only [List.length_append]
    have h1 : ml.1.length ≤ 2 ^ t * t := hml.2.1
    have h2 : z.1.length ≤ 2 ^ t := by rw [← hml.2.2.1]; exact hz.2.1
    have h3 : dBit.1.length ≤ 2 ^ t := by
      have := hd.2.1; rw [hz.2.2.1, hml.2.2.1] at this; simp [tSel] at this; exact this
    have h4 : nBit.1.length ≤ 1 := mkNot_length L3 dBit.2
    have hmul : 2 ^ t * (t + 2) = 2 ^ t * t + 2 ^ t + 2 ^ t := by ring
    omega
  · show nBit.2.Valid (L + (ml.1 ++ z.1 ++ dBit.1 ++ nBit.1).length)
    simp only [List.length_append]
    have hnv : nBit.2.Valid (L3 + nBit.1.length) := mkNot_valid
    exact WRef.valid_mono hnv (by omega)
  · intro w c hw hc htEval hnbEval
    subst hw
    show nBit.2.eval (evalGates (ml.1 ++ z.1 ++ dBit.1 ++ nBit.1) w) = !(c.testBit j)
    set w1 := evalGates ml.1 w
    have hw1 : w1.length = L1 := evalGates_length ml.1 w
    set w2 := evalGates z.1 w1
    have hw2 : w2.length = L2 := by rw [evalGates_length, hw1]
    set w3 := evalGates dBit.1 w2
    have hw3 : w3.length = L3 := by rw [evalGates_length, hw2]
    have hfold : evalGates (ml.1 ++ z.1 ++ dBit.1 ++ nBit.1) w = evalGates nBit.1 w3 := by
      simp [w3, w2, w1, evalGates_append]
    rw [hfold]
    have hne := mkNot_eval w3 dBit.2
    rw [hw3] at hne
    rw [hne]
    congr 1
    have hde : dBit.2.eval w3 = (z.2.map (·.eval w2)).any id := hd.2.2.2 w2 hw2
    rw [hde]
    have hzlen : z.2.length = 2 ^ t := by rw [hz.2.2.1, hml.2.2.1]; simp [tSel]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨b, hb, hbt⟩
      simp only [id_eq] at hbt
      subst hbt
      rw [List.mem_map] at hb
      rcases hb with ⟨r, hr, hrt⟩
      rcases List.mem_iff_getElem.mp hr with ⟨p, hp, rfl⟩
      have hpt : p < 2 ^ t := by omega
      have hget : z.2[p] = z.2.getD p (.const false) := by
        simp [List.getD, List.getElem?_eq_getElem hp]
      rw [hget] at hrt
      have hze := hz.2.2.2.2 w1 hw1 p (by rw [hml.2.2.1]; simp [tSel, hpt])
      rw [hze] at hrt
      simp only [Bool.and_eq_true] at hrt
      rcases hrt with ⟨hmask, ht_true⟩
      have hmask_iff := (hml.2.2.2.2 w rfl p hpt).mp hmask
      have htsel_eq : tSel.getD p (.const false) = tRefs.getD (2 ^ (j + 1) * p + 2 ^ j) (.const false) := by
        simp [tSel, List.getD, hpt]
      rw [htsel_eq, WRef.eval_evalGates ml.1 w (getD_valid (.const false) htr trivial _), htEval] at ht_true
      have hge : 2 ^ (j + 1) * p + 2 ^ j ≤ c := decide_eq_true_eq.mp ht_true
      set hi := c / 2 ^ (j + 1)
      have hhi_lt : hi < 2 ^ t := by
        have hpow : 2 ^ (j + 1 + t) = 2 ^ (j + 1) * 2 ^ t := Nat.pow_add 2 (j + 1) t
        have hpos : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← hpow]; exact hc)
      have hp_le_hi : p ≤ hi := by
        have hpos : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
        exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; omega)
      have hhi_le_p : hi ≤ p := by
        apply le_of_testBit_imp t hi p hhi_lt
        intro r hr hbit
        cases hpr : p.testBit r
        · exfalso
          have hnb_true := hmask_iff r hr hpr
          rw [hnbEval r hr] at hnb_true
          rw [testBit_div_two_pow] at hbit
          rw [hbit] at hnb_true
          exact Bool.false_ne_true hnb_true
        · rfl
      have hpeq : p = hi := le_antisymm hp_le_hi hhi_le_p
      rw [hpeq] at hge
      exact testBit_true_of_mod_ge c j hge
    · intro hcbit
      set hi := c / 2 ^ (j + 1)
      have hhi_lt : hi < 2 ^ t := by
        have hpow : 2 ^ (j + 1 + t) = 2 ^ (j + 1) * 2 ^ t := Nat.pow_add 2 (j + 1) t
        have hpos : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← hpow]; exact hc)
      refine ⟨true, ?_, rfl⟩
      rw [List.mem_map]
      refine ⟨z.2.getD hi (.const false), ?_, ?_⟩
      · have hi_z : hi < z.2.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hi_z, Option.getD_some]
        exact List.getElem_mem hi_z
      · rw [hz.2.2.2.2 w1 hw1 hi (by rw [hml.2.2.1]; simp [tSel, hhi_lt])]
        have hmask : (ml.2.getD hi (.const false)).eval w1 = true := by
          rw [hml.2.2.2.2 w rfl hi hhi_lt]
          intro r hr hpr
          rw [hnbEval r hr]
          have : c.testBit (j + 1 + r) = false := by
            rw [← testBit_div_two_pow]; exact hpr
          rw [this]; rfl
        have htsel_eq : tSel.getD hi (.const false) = tRefs.getD (2 ^ (j + 1) * hi + 2 ^ j) (.const false) := by
          simp [tSel, List.getD, hhi_lt]
        have hth : (tSel.getD hi (.const false)).eval w1 = true := by
          rw [htsel_eq, WRef.eval_evalGates ml.1 w (getD_valid (.const false) htr trivial _), htEval]
          exact decide_eq_true (ge_pow_of_testBit_true c j hcbit)
        rw [hmask, hth]; rfl

def bitsLoop (L b : ℕ) (tRefs : List WRef) : ℕ → List Gate × List WRef
  | 0 => ([], [])
  | t + 1 =>
    let prev := bitsLoop L b tRefs t
    let step := bitStep (L + prev.1.length) (b - 1 - t) t tRefs prev.2
    (prev.1 ++ step.1, step.2 :: prev.2)

theorem bitsLoop_spec (L b t : ℕ) (htb : t ≤ b) (tRefs : List WRef)
    (htr : ∀ r ∈ tRefs, r.Valid L) :
    IsFanInTwo (bitsLoop L b tRefs t).1 ∧
    ((bitsLoop L b tRefs t).1.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
    (bitsLoop L b tRefs t).1.length ≤ t * (2 ^ b * (b + 2) + 1) ∧
    (bitsLoop L b tRefs t).2.length = t ∧
    (∀ r ∈ (bitsLoop L b tRefs t).2, r.Valid (L + (bitsLoop L b tRefs t).1.length)) ∧
    (∀ (w : List Bool) (c : ℕ), w.length = L → c < 2 ^ b →
      (∀ k, (tRefs.getD k (.const false)).eval w = decide (k ≤ c)) →
      ∀ r < t,
        ((bitsLoop L b tRefs t).2.getD r (.const false)).eval
            (evalGates (bitsLoop L b tRefs t).1 w) =
          !(c.testBit (b - t + r))) := by
  induction t with
  | zero =>
    refine ⟨isFanInTwo_nil, by simp [bitsLoop], by simp [bitsLoop], by simp [bitsLoop], ?_, ?_⟩
    · intro r hr; simp [bitsLoop] at hr
    · intro _ _ _ _ _ r hr; omega
  | succ t ih =>
    rcases ih (by omega) with ⟨hfitP, hnotP, hlP, hlenP, hvP, hevP⟩
    set prev := bitsLoop L b tRefs t
    set L1 := L + prev.1.length
    have htr1 : ∀ r ∈ tRefs, r.Valid L1 := fun r hr => WRef.valid_mono (htr r hr) (Nat.le_add_right ..)
    have hstep := bitStep_spec L1 (b - 1 - t) t tRefs prev.2 htr1 hvP
    set step := bitStep L1 (b - 1 - t) t tRefs prev.2
    refine ⟨isFanInTwo_append hfitP hstep.1, ?_, ?_, ?_, ?_, ?_⟩
    · show ((prev.1 ++ step.1).filter (fun g => g.op.eval [true] = false)).length ≤ t + 1
      rw [List.filter_append, List.length_append]
      have := hstep.2.1
      omega
    · show (prev.1 ++ step.1).length ≤ (t + 1) * (2 ^ b * (b + 2) + 1)
      rw [List.length_append]
      have hpow : 2 ^ t ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have hst : step.1.length ≤ 2 ^ b * (b + 2) + 1 := by
        have := hstep.2.2.1
        have hm1 : 2 ^ t * (t + 2) ≤ 2 ^ b * (b + 2) := Nat.mul_le_mul hpow (by omega)
        omega
      have hmul : (t + 1) * (2 ^ b * (b + 2) + 1) = t * (2 ^ b * (b + 2) + 1) + (2 ^ b * (b + 2) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · show (step.2 :: prev.2).length = t + 1
      simp [hlenP]
    · intro r hr
      show r.Valid (L + (prev.1 ++ step.1).length)
      simp only [bitsLoop, List.mem_cons] at hr
      rw [List.length_append]
      rcases hr with rfl | hr
      · exact WRef.valid_mono hstep.2.2.2.1 (by omega)
      · exact WRef.valid_mono (hvP r hr) (by omega)
    · intro w c hw hc htEval r hr
      subst hw
      show ((step.2 :: prev.2).getD r (.const false)).eval (evalGates (prev.1 ++ step.1) w) =
        !(c.testBit (b - (t + 1) + r))
      rw [evalGates_append]
      set w1 := evalGates prev.1 w
      have hw1 : w1.length = L1 := evalGates_length prev.1 w
      cases r with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
        have heq_idx : b - 1 - t + 1 + t = b := by omega
        have heq_j : b - 1 - t = b - (t + 1) := by omega
        rw [← heq_j]
        apply hstep.2.2.2.2 w1 c hw1 (by rw [heq_idx]; exact hc)
        · intro k
          rw [WRef.eval_evalGates prev.1 w (getD_valid (.const false) htr trivial k)]
          exact htEval k
        · intro r' hr'
          have := hevP w c rfl hc htEval r' hr'
          have hidx : b - t + r' = b - 1 - t + 1 + r' := by omega
          rwa [hidx] at this
      | succ r' =>
        simp only [List.getD, List.getElem?_cons_succ]
        have hvp : (prev.2.getD r' (.const false)).Valid w1.length := by
          rw [hw1]; exact getD_valid (.const false) hvP trivial r'
        have hst := WRef.eval_evalGates step.1 w1 hvp
        simp only [List.getD] at hst
        rw [hst]
        have hpr := hevP w c rfl hc htEval r' (by omega)
        simp only [List.getD] at hpr
        rw [hpr]
        have hidx : b - t + r' = b - (t + 1) + (r' + 1) := by omega
        rw [hidx]

def invLoop (n L : ℕ) (maskWires : List WRef) : ℕ → List Gate × List WRef
  | 0 => ([], [])
  | m + 1 =>
    let prev := invLoop n L maskWires m
    let L1 := L + prev.1.length
    let td := threshDP L1 n (omitWire n m)
    let L2 := L1 + td.1.length
    let z := zipAndLoop L2 maskWires td.2
    let L3 := L2 + z.1.length
    let o := orAll L3 z.2
    (prev.1 ++ td.1 ++ z.1 ++ o.1, prev.2 ++ [o.2])

theorem invLoop_spec (n L m : ℕ) (hn : n ≤ L) (maskWires : List WRef)
    (hmwLen : maskWires.length = n + 1) (hmwV : ∀ r ∈ maskWires, r.Valid L) :
    IsMono2 (invLoop n L maskWires m).1 ∧
    (invLoop n L maskWires m).1.length ≤ m * (2 * n * n + 2 * (n + 1)) ∧
    (invLoop n L maskWires m).2.length = m ∧
    (∀ r ∈ (invLoop n L maskWires m).2, r.Valid (L + (invLoop n L maskWires m).1.length)) ∧
    (∀ (w : List Bool) (x : Fin n → Bool), w.length = L →
      (∀ k < n, w.getD k false = (List.ofFn x).getD k false) →
      (∀ k ≤ n, (maskWires.getD k (.const false)).eval w = true →
        (Finset.univ.filter (fun p : Fin n => x p = true)).card ≤ k) →
      ((maskWires.getD (Finset.univ.filter (fun p : Fin n => x p = true)).card (.const false)).eval w = true) →
      ∀ i : Fin n, i.1 < m →
        ((invLoop n L maskWires m).2.getD i.1 (.const false)).eval
            (evalGates (invLoop n L maskWires m).1 w) = !(x i)) := by
  induction m with
  | zero =>
    refine ⟨isMono2_nil, by simp [invLoop], by simp [invLoop], ?_, ?_⟩
    · intro r hr; simp [invLoop] at hr
    · intro _ _ _ _ _ _ i hi; omega
  | succ m ih =>
    rcases ih with ⟨hmP, hlP, hlenP, hvP, hevP⟩
    set prev := invLoop n L maskWires m
    set L1 := L + prev.1.length
    have how : ∀ r ∈ omitWire n m, r.Valid L1 := omitWire_valid n L1 m (by omega)
    have htd := threshDP_spec L1 n (omitWire n m) how
    set td := threshDP L1 n (omitWire n m)
    set L2 := L1 + td.1.length
    have hmw2 : ∀ r ∈ maskWires, r.Valid L2 := fun r hr => WRef.valid_mono (hmwV r hr) (by omega)
    have hz := zipAndLoop_spec L2 maskWires td.2 hmw2 htd.2.2.2.1
    set z := zipAndLoop L2 maskWires td.2
    set L3 := L2 + z.1.length
    have ho := orAll_spec L3 z.2 hz.2.2.2.1
    set o := orAll L3 z.2
    refine ⟨isMono2_append (isMono2_append (isMono2_append hmP htd.1) hz.1) ho.1, ?_, ?_, ?_, ?_⟩
    · show (prev.1 ++ td.1 ++ z.1 ++ o.1).length ≤ (m + 1) * (2 * n * n + 2 * (n + 1))
      simp only [List.length_append]
      have h1 : td.1.length ≤ 2 * n * n :=
        htd.2.1.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (omitWire_length_le n m)))
      have h2 : z.1.length ≤ n + 1 := by rw [← hmwLen]; exact hz.2.1
      have h3 : o.1.length ≤ n + 1 := by
        have := ho.2.1; rw [hz.2.2.1, hmwLen, htd.2.2.1] at this; simpa using this
      have hmul : (m + 1) * (2 * n * n + 2 * (n + 1)) =
          m * (2 * n * n + 2 * (n + 1)) + (2 * n * n + 2 * (n + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · show (prev.2 ++ [o.2]).length = m + 1
      simp [hlenP]
    · intro r hr
      show r.Valid (L + (prev.1 ++ td.1 ++ z.1 ++ o.1).length)
      simp only [invLoop, List.mem_append, List.mem_singleton] at hr
      simp only [List.length_append]
      rcases hr with hr | rfl
      · exact WRef.valid_mono (hvP r hr) (by omega)
      · exact WRef.valid_mono ho.2.2.1 (by omega)
    · intro w x hw hwin hmaskLe hmaskHit i hi
      subst hw
      show ((prev.2 ++ [o.2]).getD i.1 (.const false)).eval
            (evalGates (prev.1 ++ td.1 ++ z.1 ++ o.1) w) = !(x i)
      set w1 := evalGates prev.1 w
      have hw1 : w1.length = L1 := evalGates_length prev.1 w
      set w2 := evalGates td.1 w1
      have hw2 : w2.length = L2 := by rw [evalGates_length, hw1]
      set w3 := evalGates z.1 w2
      have hw3 : w3.length = L3 := by rw [evalGates_length, hw2]
      have hfold : evalGates (prev.1 ++ td.1 ++ z.1 ++ o.1) w = evalGates o.1 w3 := by
        simp [w3, w2, w1, evalGates_append]
      by_cases hlt : i.1 < m
      · rw [getD_append_left prev.2 _ i.1 (.const false) (by omega)]
        have hfold1 : evalGates (prev.1 ++ td.1 ++ z.1 ++ o.1) w =
            evalGates (td.1 ++ z.1 ++ o.1) w1 := by
          simp [w1, evalGates_append]
        rw [hfold1]
        have hvi : (prev.2.getD i.1 (.const false)).Valid w1.length := by
          rw [hw1]; exact getD_valid (.const false) hvP trivial i.1
        rw [WRef.eval_evalGates _ w1 hvi]
        exact hevP w x rfl hwin hmaskLe hmaskHit i hlt
      · have him : i.1 = m := by omega
        rw [getD_append_right prev.2 _ i.1 (.const false) (by omega)]
        simp only [him, hlenP, Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hfold, ho.2.2.2 w3 hw3]
        have hzlen : z.2.length = n + 1 := by rw [hz.2.2.1, hmwLen, htd.2.2.1]; simp
        have hwin1 : ∀ k < n, w1.getD k false = (List.ofFn x).getD k false := fun k hk => by
          rw [evalGates_getD_lt prev.1 w k (by omega), hwin k hk]
        set c := (Finset.univ.filter (fun p : Fin n => x p = true)).card
        have hc_le : c ≤ n := by
          calc c ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
            _ = n := by simp
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨b, hb, hbt⟩
          simp only [id_eq] at hbt
          subst hbt
          rw [List.mem_map] at hb
          rcases hb with ⟨r, hr, hrt⟩
          rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
          have hkn : k ≤ n := by omega
          have hget : z.2[k] = z.2.getD k (.const false) := by
            simp [List.getD, List.getElem?_eq_getElem hk]
          rw [hget, hz.2.2.2.2 w2 hw2 k (by rw [hmwLen, htd.2.2.1]; omega)] at hrt
          simp only [Bool.and_eq_true] at hrt
          rcases hrt with ⟨hm_true, ht_true⟩
          have hmw_stab : (maskWires.getD k (.const false)).eval w2 =
              (maskWires.getD k (.const false)).eval w := by
            have : w2 = evalGates (prev.1 ++ td.1) w := by simp [w2, w1, evalGates_append]
            rw [this, WRef.eval_evalGates _ w (getD_valid (.const false) hmwV trivial k)]
          rw [hmw_stab] at hm_true
          have hck := hmaskLe k hkn hm_true
          rw [htd.2.2.2.2 w1 hw1 k hkn, ← him, count_omitWire x w1 hwin1 i] at ht_true
          have hko : k ≤ (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)).card :=
            decide_eq_true_eq.mp ht_true
          have hco := card_omit_eq x i
          cases hxi : x i
          · rfl
          · rw [hxi] at hco; simp only [↓reduceIte, ne_eq] at hco hko ⊢; omega
        · intro hnx
          have hxi : x i = false := by cases h : x i <;> simp [h] at hnx ⊢
          refine ⟨true, ?_, rfl⟩
          rw [List.mem_map]
          refine ⟨z.2.getD c (.const false), ?_, ?_⟩
          · have hc_z : c < z.2.length := by omega
            simp only [List.getD, List.getElem?_eq_getElem hc_z, Option.getD_some]
            exact List.getElem_mem hc_z
          · rw [hz.2.2.2.2 w2 hw2 c (by rw [hmwLen, htd.2.2.1]; omega)]
            have hmw_stab : (maskWires.getD c (.const false)).eval w2 = true := by
              have : w2 = evalGates (prev.1 ++ td.1) w := by simp [w2, w1, evalGates_append]
              rw [this, WRef.eval_evalGates _ w (getD_valid (.const false) hmwV trivial c)]
              exact hmaskHit
            have htd_true : (td.2.getD c (.const false)).eval w2 = true := by
              rw [htd.2.2.2.2 w1 hw1 c hc_le, ← him, count_omitWire x w1 hwin1 i]
              have hco := card_omit_eq x i
              rw [hxi] at hco
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hco
              rw [hco]; exact decide_eq_true (le_refl _)
            rw [hmw_stab, htd_true]; rfl

theorem clog_le_self (n : ℕ) : Nat.clog 2 (n + 1) ≤ n := by
  apply Nat.clog_le_of_le_pow
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 (n + 1) ≤ 2 * (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hpos : 0 < Nat.clog 2 (n + 2) := by
      have : 1 < n + 2 := by omega
      have hne : Nat.clog 2 (n + 2) ≠ 0 := by
        intro h0
        have := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
        rw [h0] at this; omega
      omega
    have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
      by_contra hge
      push_neg at hge
      have := Nat.clog_le_of_le_pow (b := 2) hge
      omega
    have hpow : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    show 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2)
    omega

theorem compact_few_not (n : ℕ) (C : Circuit) (hC : FanInTwo C) :
    ∃ C' : Circuit,
      FanInTwo C' ∧
      (C'.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (n + 1) ∧
      C'.size ≤ 18 * (n + 1) ^ 3 + 2 * C.size ∧
      ∀ x : List Bool, x.length = n → C'.eval x = C.eval x := by
  let b := Nat.clog 2 (n + 1)
  let inRefs := (List.range n).map WRef.wire

  let tdAll := threshDP n n inRefs
  let L1 := n + tdAll.1.length

  let bl := bitsLoop L1 b tdAll.2 b
  let L2 := L1 + bl.1.length

  let ml := maskList L2 bl.2 b (n + 1)
  let L3 := L2 + ml.1.length

  let inv := invLoop n L3 ml.2 n
  let L4 := L3 + inv.1.length

  let dRes := dualRailLoop L4 inRefs inv.2 C.gates
  let L5 := L4 + dRes.1.length
  let out := toOutput L5 (dRes.2.1.getD C.output (.const false))
  let allGates := tdAll.1 ++ bl.1 ++ ml.1 ++ inv.1 ++ dRes.1 ++ out.1
  have hinV : ∀ r ∈ inRefs, r.Valid n := by
    intro r hr; rw [List.mem_map] at hr; rcases hr with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hk
  have htd := threshDP_spec n n inRefs hinV
  have hbl := bitsLoop_spec L1 b b (le_refl b) tdAll.2 htd.2.2.2.1
  have hml := maskList_spec L2 bl.2 b (n + 1) hbl.2.2.2.2.1
  have hinv := invLoop_spec n L3 n (by omega) ml.2 hml.2.2.1 hml.2.2.2.1
  have hinV4 : ∀ r ∈ inRefs, r.Valid L4 := fun r hr => WRef.valid_mono (hinV r hr) (by omega)
  have hdRes := dualRailLoop_spec L4 inRefs inv.2 C.gates hinV4 hinv.2.2.2.1
  have hmono_rest : IsMono2 (ml.1 ++ inv.1 ++ dRes.1 ++ out.1) :=
    isMono2_append (isMono2_append (isMono2_append hml.1 hinv.1) hdRes.1) (toOutput_mono L5 _)
  have hsplit : allGates = (tdAll.1 ++ bl.1) ++ (ml.1 ++ inv.1 ++ dRes.1 ++ out.1) := by
    simp [allGates, List.append_assoc]
  refine ⟨⟨allGates, out.2⟩, ?_, ?_, ?_, ?_⟩
  ·
    show IsFanInTwo allGates
    rw [hsplit]
    exact isFanInTwo_append (isFanInTwo_append (isMono2_to_fanInTwo htd.1) hbl.1)
      (isMono2_to_fanInTwo hmono_rest)
  ·
    show (allGates.filter (fun g => g.op.eval [true] = false)).length ≤ b
    rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append]
    rw [isMono2_notCount_zero htd.1, isMono2_notCount_zero hmono_rest]
    have hbn : (bl.1.filter (fun g => g.op.eval [true] = false)).length ≤ b := hbl.2.1
    omega
  ·
    have h1 : tdAll.1.length ≤ 2 * n * n := by
      have := htd.2.1; simpa [inRefs] using this
    have hb_le : b ≤ n := clog_le_self n
    have h2b_le : 2 ^ b ≤ 2 * (n + 1) := two_pow_clog_le n
    have h2 : bl.1.length ≤ n * (2 * (n + 1) * (n + 2) + 1) := by
      have hbl1 : bl.1.length ≤ b * (2 ^ b * (b + 2) + 1) := hbl.2.2.1
      have hmul1 : 2 ^ b * (b + 2) ≤ 2 * (n + 1) * (n + 2) :=
        Nat.mul_le_mul h2b_le (by omega)
      have hmul2 : b * (2 ^ b * (b + 2) + 1) ≤ n * (2 * (n + 1) * (n + 2) + 1) :=
        Nat.mul_le_mul hb_le (by omega)
      omega
    have h3 : ml.1.length ≤ (n + 1) * n := by
      have : ml.1.length ≤ (n + 1) * b := hml.2.1
      exact this.trans (Nat.mul_le_mul_left (n + 1) hb_le)
    have h4 : inv.1.length ≤ n * (2 * n * n + 2 * (n + 1)) := hinv.2.1
    have h5 : dRes.1.length ≤ 2 * C.size := hdRes.2.1
    have h6 : out.1.length ≤ 1 := toOutput_length L5 _
    show allGates.length ≤ 18 * (n + 1) ^ 3 + 2 * C.size
    simp only [allGates, List.length_append]
    nlinarith
  ·
    intro w0 hw0
    let x : Fin n → Bool := fun i => w0.getD i.1 false
    have hw0_eq : w0 = List.ofFn x := by
      apply List.ext_getElem
      · simp [hw0]
      · intro k hk1 hk2
        simp [x, List.getD, List.getElem?_eq_getElem hk1]
    set w1 := evalGates tdAll.1 w0
    have hw1 : w1.length = L1 := by rw [evalGates_length, hw0]
    set w2 := evalGates bl.1 w1
    have hw2 : w2.length = L2 := by rw [evalGates_length, hw1]
    set w3 := evalGates ml.1 w2
    have hw3 : w3.length = L3 := by rw [evalGates_length, hw2]
    set w4 := evalGates inv.1 w3
    have hw4 : w4.length = L4 := by rw [evalGates_length, hw3]
    set w5 := evalGates dRes.1 w4
    have hw5 : w5.length = L5 := by rw [evalGates_length, hw4]
    have hfold : evalGates allGates w0 = evalGates out.1 w5 := by
      simp [allGates, w5, w4, w3, w2, w1, evalGates_append]
    change (evalGates allGates w0).getD out.2 false = C.eval w0
    rw [hfold]
    have hout := toOutput_eval w5 (dRes.2.1.getD C.output (.const false))
    rw [hw5] at hout
    rw [hout]
    set c := (Finset.univ.filter (fun p : Fin n => x p = true)).card
    have hc_le : c ≤ n := by
      calc c ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
        _ = n := by simp
    have hc_lt_2b : c < 2 ^ b := by
      have hle2 : n + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
      omega
    have hwin0 : ∀ k < n, w0.getD k false = (List.ofFn x).getD k false := fun k _ => by rw [hw0_eq]
    have htEval : ∀ k, (tdAll.2.getD k (.const false)).eval w1 = decide (k ≤ c) := by
      intro k
      by_cases hkn : k ≤ n
      · rw [htd.2.2.2.2 w0 hw0 k hkn, count_allWires x w0 hwin0]
      · rw [getD_eq_default tdAll.2 k (.const false) (by rw [htd.2.2.1]; omega)]
        simp [WRef.eval, show ¬ (k ≤ c) by omega]
    have hnbEval : ∀ r < b, (bl.2.getD r (.const false)).eval w2 = !(c.testBit r) := by
      intro r hr
      have := hbl.2.2.2.2.2 w1 c hw1 hc_lt_2b htEval r hr
      simpa [Nat.sub_self, Nat.zero_add] using this
    have hwin3 : ∀ k < n, w3.getD k false = (List.ofFn x).getD k false := fun k hk => by
      have : w3 = evalGates (tdAll.1 ++ bl.1 ++ ml.1) w0 := by simp [w3, w2, w1, evalGates_append]
      rw [this, evalGates_getD_lt _ w0 k (by omega), hwin0 k hk]
    have hwin4 : ∀ k < n, w4.getD k false = (List.ofFn x).getD k false := fun k hk => by
      rw [evalGates_getD_lt inv.1 w3 k (by omega), hwin3 k hk]
    have hmaskLe : ∀ k ≤ n, (ml.2.getD k (.const false)).eval w3 = true → c ≤ k := by
      intro k hk hmt
      have hiff := (hml.2.2.2.2 w2 hw2 k (by omega)).mp hmt
      apply le_of_testBit_imp b c k hc_lt_2b
      intro r hr hcb
      cases hkr : k.testBit r
      · exfalso
        have h1 := hiff r hr hkr
        rw [hnbEval r hr, hcb] at h1
        exact Bool.false_ne_true h1
      · rfl
    have hmaskHit : (ml.2.getD c (.const false)).eval w3 = true := by
      rw [hml.2.2.2.2 w2 hw2 c (by omega)]
      intro r hr hcr
      rw [hnbEval r hr, hcr]; rfl
    have hinvLen : inv.2.length = n := hinv.2.2.1
    have hinvEq : inv.2.map (·.eval w4) = w0.map (!·) := by
      apply List.ext_getElem
      · simp [hinvLen, hw0]
      · intro k hk1 hk2
        have hkn : k < n := by simp [hw0] at hk2; exact hk2
        simp only [List.getElem_map]
        have hget : inv.2[k] = inv.2.getD k (.const false) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : k < inv.2.length)]
        rw [hget]
        have hev := hinv.2.2.2.2 w3 x hw3 hwin3 hmaskLe hmaskHit ⟨k, hkn⟩ hkn
        rw [hev]
        simp [x, List.getD, List.getElem?_eq_getElem (by omega : k < w0.length)]
    have hinEq : inRefs.map (·.eval w4) = w0 := by
      apply List.ext_getElem
      · simp [inRefs, hw0]
      · intro k hk1 hk2
        have hkn : k < n := by simp [hw0] at hk2; exact hk2
        simp only [inRefs, List.getElem_map, List.getElem_range, WRef.eval]
        have := hwin4 k hkn
        rw [← hw0_eq] at this
        simpa [List.getD, List.getElem?_eq_getElem (by omega : k < w4.length),
               List.getElem?_eq_getElem (by omega : k < w0.length)] using this
    have hd := congrArg Prod.fst (hdRes.2.2.2.2 w4 hw4)
    have hget := congrArg (fun ll : List Bool => ll.getD C.output false) hd
    rw [map_eval_getD] at hget
    rw [hget, hinEq, hinvEq, dualSem_comp hC w0]
    rfl

theorem row784_main : ∀ L : Language Bool,
  (∀ p : Polynomial ℕ, ∃ n : ℕ, ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (n + 1) ∧
    C.size ≤ p.eval n ∧ C.Decides L n) →
  L ∉ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hLB hPP
  rcases hPP with ⟨q, hq⟩
  let p : Polynomial ℕ := Polynomial.C 18 * (Polynomial.X + 1) ^ 3 + Polynomial.C 2 * q
  rcases hLB p with ⟨n, hno⟩
  rcases hq n with ⟨C, hC_ft, hC_sz, hC_dec⟩
  have hC_fan : PEqualNP.MetaComplexity.FanInTwo C := hC_ft
  rcases compact_few_not n C hC_fan with ⟨C', hC'_fan, hC'_not, hC'_sz, hC'_eval⟩
  apply hno
  refine ⟨C', hC'_fan, hC'_not, ?_, ?_⟩
  · have hp : p.eval n = 18 * (n + 1) ^ 3 + 2 * q.eval n := by
      simp [p]
    rw [hp]
    exact hC'_sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hC_sz) _)
  · intro x hx
    rw [hC'_eval x hx]
    exact hC_dec x hx

end PEqualNP.Outside.L_clb_784_aux

theorem PEqualNP.Outside.L_clb_784 : ∀ L : Language Bool,
  (∀ p : Polynomial ℕ, ∃ n : ℕ, ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 (n + 1) ∧
    C.size ≤ p.eval n ∧ C.Decides L n) →
  L ∉ PEqualNP.CircuitLowerBounds.PPoly := by
  exact PEqualNP.Outside.L_clb_784_aux.row784_main
