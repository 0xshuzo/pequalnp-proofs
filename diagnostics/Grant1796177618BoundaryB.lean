import Mathlib
import PEqualNP.Defs

namespace Grant1796177618Boundary

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.ReadK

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
lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl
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
lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [ite_eq_right hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩
lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
    · rw [ite_eq_right hlt] at h'; cases h'
  · intro h i hi
    rw [ite_eq_left (h i hi).1]; exact (h i hi).2
lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]
lemma gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

abbrev V {n : Nat} (C : Circuit) (x : Fin n → Bool) (w : Nat) := val C (List.ofFn x) w

theorem transfer {n : Nat} {C : Circuit} (ao : IsAO2 n C)
    (x y : Fin n → Bool) (R : Nat → Prop)
    (raw : ∀ i : Fin n, R i.val → x i=true → y i=true)
    (boundary : ∀ j, j<C.gates.length → R (n+j) → ∀ u ∈ (gateAt C j).inputs,
        ¬R u → V C x u=true → V C y u=true) :
    ∀ w, R w → V C x w=true → V C y w=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hv
    by_cases h : w<n
    · let i : Fin n := ⟨w,h⟩
      change V C x i.val=true at hv
      change V C y i.val=true
      exact (val_ofFn C y i).trans (raw i hw ((val_ofFn C x i).symm.trans hv))
    by_cases late : n+C.gates.length≤w
    · have off := val_ge (C:=C) (x:=List.ofFn x) List.length_ofFn late
      exact False.elim (Bool.noConfusion (off.symm.trans hv))
    obtain ⟨j,hj,rfl⟩ : ∃ j<C.gates.length, w=n+j := ⟨w-n,by omega,by omega⟩
    have step (u) (hu : u∈(gateAt C j).inputs) (hv : V C x u=true) : V C y u=true := by
      by_cases reg : R u
      · exact ih u (ao.2.1 j hj u hu) reg hv
      · exact boundary j hj hw u hu reg hv
    rcases ao.1 _ (gateAt_mem hj) with op|op
    · apply (val_and List.length_ofFn hj op).mpr
      intro u hu
      obtain ⟨lt,hit⟩ := (val_and List.length_ofFn hj op).mp hv u hu
      exact ⟨lt,step u hu hit⟩
    · obtain ⟨u,hu,lt,hit⟩ := (val_or List.length_ofFn hj op).mp hv
      exact (val_or List.length_ofFn hj op).mpr ⟨u,hu,lt,step u hu hit⟩

/-- All input references crossing into the block occur on the named imported wires.
All references leaving it, including a direct circuit output, use the same return wire. -/
structure Cut (n : Nat) (C : Circuit) where
  region : Nat → Prop
  ports : Finset Nat
  ret : Nat
  returned : region ret
  early : ∀ p∈ports, p≤ret
  external : ∀ p∈ports, ¬region p
  visible : region C.output → C.output=ret
  enter : ∀ j, j<C.gates.length → region (n+j) →
    ∀ w∈(gateAt C j).inputs, ¬region w → w∈ports
  leave : ∀ j, j<C.gates.length → ¬region (n+j) →
    ∀ w∈(gateAt C j).inputs, region w → w=ret

variable {n : Nat} {C : Circuit}
theorem at_port (ao : IsAO2 n C) (D : Cut n C) (x y : Fin n → Bool)
    (raw : ∀ i : Fin n, ¬D.region i.val → x i=true → y i=true)
    {p} (hp : p∈D.ports) : V C x p=true → V C y p=true := by
  apply transfer ao x y (fun w => ¬D.region w ∧ w≤D.ret) (fun i hi => raw i hi.1) _ p
    ⟨D.external p hp,D.early p hp⟩
  intro j hj hreg u hu hnu
  have lt := ao.2.1 j hj u hu
  have bound := hreg.2
  have hur : D.region u := by
    by_contra hn
    exact hnu ⟨hn,by omega⟩
  have eq := D.leave j hj hreg.1 u hu hur
  omega

theorem at_return (ao : IsAO2 n C) (D : Cut n C) (x y : Fin n → Bool)
    (raw : ∀ i : Fin n, D.region i.val → x i=true → y i=true)
    (ports : ∀ p∈D.ports, V C x p=true → V C y p=true) :
    V C x D.ret=true → V C y D.ret=true :=
  transfer ao x y D.region raw (fun j hj hreg u hu hnu => ports u (D.enter j hj hreg u hu hnu))
    D.ret D.returned

theorem at_output (ao : IsAO2 n C) (D : Cut n C) (x y : Fin n → Bool)
    (raw : ∀ i : Fin n, ¬D.region i.val → x i=true → y i=true)
    (ret : V C x D.ret=true → V C y D.ret=true) :
    V C x C.output=true → V C y C.output=true := by
  classical
  by_cases inn : D.region C.output
  · rw [D.visible inn]
    exact ret
  apply transfer ao x y (fun w => ¬D.region w) raw _ C.output inn
  intro j hj hreg u hu hnu
  have eq := D.leave j hj hreg u hu (not_not.mp hnu)
  simpa only [eq] using ret

theorem sameOutside (D : Cut n C) {a b q : Fin n} (ha : D.region a.val)
    (hb : D.region b.val ∨ b=q) (i : Fin n) (hi : ¬D.region i.val) :
    pairInput a q i=true → pairInput b q i=true := by
  simp only [pairInput,decide_eq_true_eq]
  rintro (rfl|rfl)
  · contradiction
  · exact Or.inr rfl

theorem singleOutside (D : Cut n C) {q b : Fin n} (i : Fin n) :
    pairInput q q i=true → pairInput b q i=true := by
  simp only [pairInput,decide_eq_true_eq]
  rintro (rfl|rfl) <;> exact Or.inr rfl

theorem at_pair {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (correct : circuitFun n C = graphFun G ∅) (r q : Fin n) :
    V C (pairInput r q) C.output=true ↔ G.Adj r q := by
  change circuitFun n C (pairInput r q)=true ↔ _
  rw [correct]
  have form (x : Fin n → Bool) : graphFun G ∅ x=true ↔ ∃ a b,G.Adj a b ∧ x a=true ∧ x b=true := by simp [graphFun]
  rw [form]
  simp only [pairInput,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,adj,hu,hv⟩
    rcases hu with rfl|rfl <;> rcases hv with a|a <;> subst v
    · exact False.elim (adj.ne rfl)
    · exact adj
    · exact adj.symm
    · exact False.elim (adj.ne rfl)
  · exact fun adj => ⟨r,q,adj,Or.inl rfl,Or.inr rfl⟩

def code (D : Cut n C) (q : Fin n) : Finset Nat :=
  D.ports.filter (fun p => V C (pairInput q q) p)

theorem return_on_edge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ao : IsAO2 n C) (correct : circuitFun n C = graphFun G ∅) (D : Cut n C)
    {r q : Fin n} (hr : D.region r.val) (adj : G.Adj r q) :
    V C (pairInput r q) D.ret=true := by
  by_contra h
  have hit := at_output ao D (pairInput r q) (pairInput q q)
    (sameOutside D hr (Or.inr rfl)) (fun hret => (h hret).elim) ((at_pair correct r q).mpr adj)
  exact ((at_pair correct q q).mp hit).ne rfl

theorem nested {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ao : IsAO2 n C) (correct : circuitFun n C = graphFun G ∅) (D : Cut n C)
    {r s q t : Fin n} (hr : D.region r.val) (hs : D.region s.val)
    (hq : ¬D.region q.val) (ht : ¬D.region t.val)
    (incl : code D q ⊆ code D t) (rq : G.Adj r q) (st : G.Adj s t) : G.Adj r t := by
  have inraw (i : Fin n) (hi : D.region i.val) :
      pairInput r q i=true → pairInput r t i=true := by
    simp only [pairInput,decide_eq_true_eq]
    rintro (rfl|rfl)
    · exact Or.inl rfl
    · contradiction
  have ports (p : Nat) (hp : p∈D.ports) (hit : V C (pairInput r q) p=true) :
      V C (pairInput r t) p=true := by
    have qhit := at_port ao D (pairInput r q) (pairInput q q) (sameOutside D hr (Or.inr rfl)) hp hit
    have mem : p∈code D q := Finset.mem_filter.mpr ⟨hp,qhit⟩
    have thit := (Finset.mem_filter.mp (incl mem)).2
    exact at_port ao D (pairInput t t) (pairInput r t) (fun i _ => singleOutside D i) hp thit
  have ret := at_return ao D (pairInput r q) (pairInput r t) inraw ports
    (return_on_edge ao correct D hr rq)
  exact (at_pair correct r t).mp (at_output ao D (pairInput s t) (pairInput r t)
    (sameOutside D hs (Or.inl hr)) (fun _ => ret) ((at_pair correct s t).mpr st))

def Heavy (D : Cut n C) (G : SimpleGraph (Fin n)) (q : Fin n) : Prop :=
  ¬D.region q.val ∧ ∃ a b : Fin n, a≠b ∧ D.region a.val ∧ D.region b.val ∧ G.Adj a q ∧ G.Adj b q

theorem antichain {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ao : IsAO2 n C) (correct : circuitFun n C = graphFun G ∅) (sq : NoFourCycle G) (D : Cut n C)
    {q t : Fin n} (qh : Heavy D G q) (th : Heavy D G t) (incl : code D q ⊆ code D t) : q=t := by
  obtain ⟨hq,a,b,ab,ha,hb,aq,bq⟩ := qh
  obtain ⟨ht,s,_,_,hs,_,st,_⟩ := th
  have at' := nested ao correct D ha hs hq ht incl aq st
  have bt := nested ao correct D hb hs hq ht incl bq st
  apply Finset.card_le_one.mp (sq a b ab) q _ t _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,aq,bq⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,at',bt⟩

end Grant1796177618Boundary
