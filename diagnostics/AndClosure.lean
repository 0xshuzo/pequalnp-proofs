import PEqualNP.Defs

namespace G11Closure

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

def Terminal (n : Nat) (C : Circuit) (u : Nat) : Prop :=
  u<n ∨ ∃ g<C.size, u=n+g ∧ (gateAt C g).op=GateOp.or

theorem andClosure {n : Nat} {C : Circuit} (ao : IsAO2 n C) (w : Nat) :
    w<n+C.size → ∃ S : Finset Nat, S.Nonempty ∧
      (∀ u∈S, u≤w ∧ Terminal n C u) ∧
      ∀ x : Fin n → Bool, wval C x w=true ↔ ∀ u∈S, wval C x u=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases done : Terminal n C w
    · exact ⟨{w}, Finset.singleton_nonempty _, by simpa using And.intro (Nat.le_refl w) done,
        fun x => by simp⟩
    have above : n≤w := by
      by_contra h
      exact done (Or.inl (by omega))
    let g := w-n
    have gw : w=n+g := by dsimp [g]; omega
    have hg : g<C.size := by omega
    have hand : (gateAt C g).op = GateOp.and := by
      rcases ao.1 _ (gateAt_mem hg) with ha|ho
      · exact ha
      · exact False.elim (done (Or.inr ⟨g,hg,gw,ho⟩))
    obtain ⟨a,b,eq⟩ := List.length_eq_two.mp (ao.2.2 _ (gateAt_mem hg))
    have lta : a<w := by rw [gw]; exact ao.2.1 g hg _ (by simp [eq])
    have ltb : b<w := by rw [gw]; exact ao.2.1 g hg _ (by simp [eq])
    obtain ⟨S,hs,st,se⟩ := ih a lta (by omega)
    obtain ⟨T,ht,tt,te⟩ := ih b ltb (by omega)
    refine ⟨S∪T,?_,?_,?_⟩
    · obtain ⟨u,h⟩ := hs
      exact ⟨u,Finset.mem_union_left _ h⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with h|h
      · exact ⟨(st u h).1.trans (Nat.le_of_lt lta),(st u h).2⟩
      · exact ⟨(tt u h).1.trans (Nat.le_of_lt ltb),(tt u h).2⟩
    · intro x
      rw [gw,wval_gate ao.2.1 x hg,hand,eq]
      simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,
        Bool.and_true,Bool.and_eq_true]
      rw [se x,te x]
      constructor
      · rintro ⟨hh,gg⟩ u hu
        exact (Finset.mem_union.mp hu).elim (hh u) (gg u)
      · intro h
        exact ⟨fun u hu => h _ (Finset.mem_union_left _ hu),
          fun u hu => h _ (Finset.mem_union_right _ hu)⟩
end G11Closure
