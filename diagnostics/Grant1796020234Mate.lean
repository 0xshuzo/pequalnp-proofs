import PEqualNP.Defs

namespace RawArm18213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.ReadTwo

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

lemma wval_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    wval C x i.val = x i := by
  change val C (List.ofFn x) i.val = x i
  rw [val_input List.length_ofFn i.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma wval_gate {n : ℕ} {C : Circuit} (h : ReadsBack n C)
    (x : Fin n → Bool) {g : ℕ} (hg : g < C.size) :
    wval C x (n + g) = (gateAt C g).op.eval ((gateAt C g).inputs.map (wval C x)) := by
  change val C (List.ofFn x) (n + g) = _
  rw [val_gate List.length_ofFn hg]
  congr 1
  apply List.map_congr_left
  intro u hu
  exact ite_eq_left (h g hg u hu)

abbrev G := edgeGraph 11 [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7), (4, 8), (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]


def singleton (p : Fin 11) (a : Fin 11) := decide (a=p)
def pair (p q : Fin 11) (a : Fin 11) := decide (a=p ∨ a=q)
theorem hole : ∀ q : Fin 11, q≠2 →
  (graphFun G ∅ (pair 5 q)=false ∨ graphFun G ∅ (pair 10 q)=false) := by decide +kernel

theorem monotone_wires {n : Nat} {C : Circuit} (h : IsAO2 n C)
    {x y : Fin n → Bool} (incl : ∀ p, x p=true → y p=true) :
    ∀ w, wval C x w=true → wval C y w=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro on
    by_cases hw : w<n
    · let a : Fin n := ⟨w,hw⟩
      exact (wval_input C y a).trans (incl a ((wval_input C x a).symm.trans on))
    by_cases valid : w<n+C.size
    · let j:=w-n
      have hj : j<C.size := by dsimp [j]; omega
      have eq : w=n+j := by dsimp [j]; omega
      obtain ⟨a,b,ab⟩ := List.length_eq_two.mp (h.2.2 _ (gateAt_mem hj))
      have ha : a<w := by have := h.2.1 j hj a (by simp [ab]); omega
      have hb : b<w := by have := h.2.1 j hj b (by simp [ab]); omega
      rw [eq,wval_gate h.2.1 x hj] at on
      rw [eq,wval_gate h.2.1 y hj]
      rcases h.1 _ (gateAt_mem hj) with op|op
      · simp [op,ab,GateOp.eval] at on ⊢
        exact ⟨ih a ha on.1,ih b hb on.2⟩
      · simp [op,ab,GateOp.eval] at on ⊢
        exact on.elim (fun z => Or.inl (ih a ha z)) (fun z => Or.inr (ih b hb z))
    · have zz := val_ge (C:=C) (x:=List.ofFn x) List.length_ofFn (Nat.le_of_not_gt valid)
      change wval C x w=false at zz
      rw [on] at zz
      contradiction

theorem clean_mate_vanishes {C : Circuit} (h : IsAO2 11 C) {a b : Nat}
    (p : wval C (singleton 5) a=true) (q : wval C (singleton 10) a=true)
    (safe : ∀ x : Fin 11→Bool, x 2=false → wval C x a=true → wval C x b=true → graphFun G ∅ x=true) :
    ∀ t : Fin 11, t≠2 → wval C (singleton t) b=false := by
  intro t ht
  cases hb : wval C (singleton t) b with
  | false => rfl
  | true =>
    have lifts (i : Fin 11) (hi : i≠2) (pos : wval C (singleton i) a=true) :
          graphFun G ∅ (pair i t)=true := by
      apply safe
      · simp [pair,Ne.symm hi,Ne.symm ht]
      · apply monotone_wires h (x:=singleton i) _ a pos
        intro k hk
        have e : k=i := by simpa [singleton] using hk
        simp [pair,e]
      · apply monotone_wires h (x:=singleton t) _ b hb
        intro k hk
        have e : k=t := by simpa [singleton] using hk
        simp [pair,e]
    have a5 := lifts 5 (by decide) p
    have a10 := lifts 10 (by decide) q
    rcases hole t ht with bad|bad
    · rw [a5] at bad; contradiction
    · rw [a10] at bad; contradiction
end RawArm18213
