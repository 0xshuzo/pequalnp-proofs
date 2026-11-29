-- Physical separation proof adapted from pinned L_meta_60342.
import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60338

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- Gate extension and input wires adapted from lean/PEqualNP/Outside/L_meta_53206.lean
-- at 095fa8dec1444d5b50e91d85c7cf237b531e4911.
def val (x : List Bool) (g : List Gate) (w : ℕ) : Bool :=
  ((⟨g, 0⟩ : Circuit).wires x).getD w false

def Ok (n : ℕ) (g : List Gate) : Prop :=
  (∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) ∧
  (∀ j (hj : j < g.length), ∀ i ∈ (g[j]).inputs, i < n + j)

def Ext (n : ℕ) (g g' : List Gate) : Prop :=
  Ok n g' ∧ g.length ≤ g'.length ∧ ∀ x : List Bool, x.length = n → ∀ w < n + g.length, val x g' w = val x g w

lemma wires_snoc (x : List Bool) (g : List Gate) (h : Gate) :
    (⟨g ++ [h], 0⟩ : Circuit).wires x =
      (⟨g, 0⟩ : Circuit).wires x ++ [h.op.eval (h.inputs.map fun i => val x g i)] := by
  simp [Circuit.wires, val, List.foldl_append]

lemma wires_length (x : List Bool) (g : List Gate) : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := by
  induction g using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton g h ih => rw [wires_snoc]; simp [ih]; omega

lemma Ext.refl {n g} (h : Ok n g) : Ext n g g := ⟨h, le_rfl, fun _ _ _ _ => rfl⟩

lemma Ext.trans {n g g' g''} (a : Ext n g g') (b : Ext n g' g'') : Ext n g g'' :=
  ⟨b.1, a.2.1.trans b.2.1, fun x hx w hw => by
    rw [b.2.2 x hx w (by have := a.2.1; omega), a.2.2 x hx w hw]⟩

lemma add_gate {n g} (hg : Ok n g) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ)
    (ha : a < n + g.length) (hb : b < n + g.length) :
    Ext n g (g ++ [⟨op, [a, b]⟩]) ∧ n + g.length < n + (g ++ [(⟨op, [a, b]⟩ : Gate)]).length ∧
      ∀ x : List Bool, x.length = n → val x (g ++ [⟨op, [a, b]⟩]) (n + g.length) = op.eval [val x g a, val x g b] := by
  refine ⟨⟨⟨?_, ?_⟩, by simp, ?_⟩, by simp, ?_⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact hg.1 h hh
    · rw [List.mem_singleton.1 hh]; exact ⟨hop, by simp⟩
  · intro j hj i hi
    by_cases hlt : j < g.length
    · rw [List.getElem_append_left hlt] at hi
      exact hg.2 j hlt i hi
    · have : j = g.length := by simp at hj; omega
      subst this
      simp at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x hx w hw
    unfold val
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length, hx]; exact hw)]
  · intro x hx
    have hl : ((⟨g, 0⟩ : Circuit).wires x).length = n + g.length := by rw [wires_length, hx]
    unfold val
    rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [hl])]
    simp [hl, val]


lemma val_input (x : List Bool) (g : List Gate) (i : ℕ) (hi : i < x.length) : val x g i = x.getD i false := by
  induction g using List.reverseRecOn with
  | nil => simp [val, Circuit.wires]
  | append_singleton g h ih =>
    unfold val at ih ⊢
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih


lemma reads_of_ok' {n : ℕ} {g : List Gate} (h : Ok n g) (o : ℕ) : ReadsBack n ⟨g, o⟩ := by
  intro j hj i hi
  have e : gateAt ⟨g, o⟩ j = g[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at hi
  exact h.2 j hj i hi

open Finset

lemma wire_of {α : Type} [DecidableEq (α → Bool)] (L : List (α → Bool)) (g : α → Bool) (hg : g ∈ L) (x : α) :
    L.idxOf g < L.length ∧ (L.map (fun h => h x)).getD (L.idxOf g) false = g x := by
  have lt := List.idxOf_lt_length_iff.2 hg
  refine ⟨lt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt]
  simp

/-- El circuito de entradas L tiene un cable que calcula f en todas las asignaciones. -/
def Has {α : Type} (L : List (α → Bool)) (g : List Gate) (f : α → Bool) : Prop :=
  ∃ w, w < L.length + g.length ∧ ∀ x : α, val (L.map (fun h => h x)) g w = f x

lemma Has.mono {α : Type} {L : List (α → Bool)} {g g' : List Gate} {f : α → Bool}
    (e : Ext L.length g g') (h : Has L g f) : Has L g' f := by
  obtain ⟨w, hw, hv⟩ := h
  refine ⟨w, by have := e.2.1; omega, fun x => ?_⟩
  rw [e.2.2 _ (List.length_map _) w hw]
  exact hv x

lemma Has.input {α : Type} [DecidableEq (α → Bool)] {L : List (α → Bool)} (g : List Gate) {f : α → Bool}
    (h : f ∈ L) : Has L g f := by
  refine ⟨L.idxOf f, by have := List.idxOf_lt_length_iff.2 h; omega, fun x => ?_⟩
  have w := wire_of L f h x
  rw [val_input _ g _ (by rw [List.length_map]; exact w.1)]
  exact w.2

lemma Has.gate {α : Type} {L : List (α → Bool)} {g : List Gate} (ok : Ok L.length g) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) {a b f : α → Bool} (ha : Has L g a) (hb : Has L g b)
    (hf : ∀ x, op.eval [a x, b x] = f x) :
    ∃ g', Ext L.length g g' ∧ g'.length = g.length + 1 ∧ Has L g' f := by
  obtain ⟨i, hi, vi⟩ := ha
  obtain ⟨j, hj, vj⟩ := hb
  obtain ⟨e, hw, hv⟩ := add_gate ok op hop i j hi hj
  refine ⟨_, e, by simp, L.length + g.length, hw, fun x => ?_⟩
  rw [hv _ (List.length_map _), vi, vj]
  exact hf x


-- Boolean wire monotonicity adapted from lean/PEqualNP/Outside/L_meta_53189.lean
-- at 095fa8dec1444d5b50e91d85c7cf237b531e4911.
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Wr (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x
theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) : Wr (gs ++ [g]) x = stp (Wr gs x) g := by
  simp [Wr, List.foldl_append]
theorem W_len (gs : List Gate) (x : List Bool) : (Wr gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Wr]
  | append_singleton gs g ih => rw [W_snoc]; simp [stp, ih]; omega
theorem getD_app_l (l l' : List Bool) (i : ℕ) (h : i < l.length) : (l ++ l').getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_m (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD_eq_getElem?_getD]
theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem eval_mono (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (hle : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (hv : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases h with h | h <;> rw [h] at hv ⊢
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, id] at hv ⊢
    intro i hi; exact hle i hi (hv i hi)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id] at hv ⊢
    obtain ⟨v, ⟨i, hi, rfl⟩, hv⟩ := hv
    exact ⟨true, ⟨i, hi, hle i hi hv⟩, rfl⟩

theorem W_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (X Y : List Bool)
    (hl : X.length = Y.length)
    (hle : ∀ i, X.getD i false = true → Y.getD i false = true) :
    ∀ i, (Wr gs X).getD i false = true → (Wr gs Y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa [Wr] using hle
  | append_singleton gs g ih =>
    have ih' := ih (fun g' hg' => hm g' (by simp [hg']))
    intro i
    rw [W_snoc, W_snoc]
    unfold stp
    have e1 : (Wr gs X).length = X.length + gs.length := W_len _ _
    have e2 : (Wr gs Y).length = X.length + gs.length := by rw [W_len, hl]
    rcases lt_trichotomy i (X.length + gs.length) with h | h | h
    · rw [getD_app_l _ _ _ (by omega), getD_app_l _ _ _ (by omega)]; exact ih' i
    · subst h
      have a1 := getD_app_m (Wr gs X) (g.op.eval (g.inputs.map fun i => (Wr gs X).getD i false))
      have a2 := getD_app_m (Wr gs Y) (g.op.eval (g.inputs.map fun i => (Wr gs Y).getD i false))
      rw [e1] at a1
      rw [e2] at a2
      rw [a1, a2]
      exact eval_mono g (hm g (by simp)) _ _ (fun k _ => ih' k)
    · rw [getD_big _ _ (by simp [e1]; omega)]
      intro hf
      exact absurd hf (by decide)


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Keys (n : ℕ × ℕ × ℕ) := Fin n.1 ⊕ (Fin n.2.1 ⊕ Fin n.2.2)
abbrev V (n : ℕ × ℕ × ℕ) := Keys n × Bool
abbrev X (n : ℕ × ℕ × ℕ) := Finset (V n)

def bit {n} (v : V n) (x : X n) : Bool := decide (v ∈ x)
def neg {n} (v : V n) (x : X n) : Bool := !(bit v x)
def same {n} (i : Keys n) (x : X n) : Bool := bit (i,false) x == bit (i,true) x
def mixed {n} (i : Keys n) (x : X n) : Bool := !(same i x)
def zeroPair {n} (i : Keys n) (x : X n) : Bool := neg (i,false) x && neg (i,true) x
def arrow {n} (v : V n) (x : X n) : Bool := bit v x && neg (v.1,!v.2) x

def raw {n} [DecidableEq (X n → Bool)] : Finset (X n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image mixed

def need {n} [DecidableEq (X n → Bool)] : Finset (X n → Bool) :=
  Finset.univ.image neg ∪ Finset.univ.image zeroPair ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)

def Fits {α : Type} (A : Finset α) (L : List (α → Bool)) (N : Finset (α → Bool)) (g : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length+C.size ∧ C.size ≤ g ∧
    ∀ target ∈ N, ∃ t < L.length+C.size, ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x

def Keeps {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) : Prop :=
  ∀ (S : Finset (V n)) (g : ℕ), Fits A (raw ∪ S.image neg).toList need g ↔
    Fits Finset.univ (raw ∪ S.image neg).toList need g

def star {n} (i : Keys n) : X n := Finset.univ.filter (fun v => v.1 ≠ i)

def pureRows {n} : Finset (X n) := insert Finset.univ (Finset.univ.image star)

lemma mem_raw_const {n} [DecidableEq (X n → Bool)] (c : Bool) : (fun _ => c : X n → Bool) ∈ raw := by
  cases c <;> simp [raw]

lemma mem_raw_bit {n} [DecidableEq (X n → Bool)] (v : V n) : bit v ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_raw_same {n} [DecidableEq (X n → Bool)] (i : Keys n) : same i ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

lemma mem_raw_mixed {n} [DecidableEq (X n → Bool)] (i : Keys n) : mixed i ∈ raw := by
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma mem_need_neg {n} [DecidableEq (X n → Bool)] (v : V n) : neg v ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_need_zeroPair {n} [DecidableEq (X n → Bool)] (i : Keys n) : zeroPair i ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma arrow_true {n} (i : Keys n) : arrow (i,true) = (fun x => neg (i,false) x && bit (i,true) x) := by
  funext x
  exact Bool.and_comm _ _

lemma mem_need_arrow {n} [DecidableEq (X n → Bool)] (v : V n) : arrow v ∈ need := by
  rcases v with ⟨i,b⟩
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · rw [arrow_true]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma need_cases {n} [DecidableEq (X n → Bool)] {f : X n → Bool} (h : f ∈ need) :
    (∃ v, f = neg v) ∨ (∃ i, f = zeroPair i) ∨ (∃ v, f = arrow v) := by
  simp only [need,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at h
  rcases h with (((⟨v,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · exact Or.inl ⟨v,rfl⟩
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inr (Or.inr ⟨(i,false),rfl⟩)
  · exact Or.inr (Or.inr ⟨(i,true),(arrow_true i).symm⟩)

lemma fits_mono {α : Type} {A B : Finset α} {L : List (α → Bool)} {N : Finset (α → Bool)} {g : ℕ}
    (inc : A ⊆ B) (h : Fits B L N g) : Fits A L N g := by
  obtain ⟨C,hM,hR,hO,hG,hT⟩ := h
  refine ⟨C,hM,hR,hO,hG,fun f hf => ?_⟩
  obtain ⟨t,ht,he⟩ := hT f hf
  exact ⟨t,ht,fun x hx => he x (inc hx)⟩

lemma bit_star {n} (i : Keys n) (v : V n) : bit v (star i) = decide (v.1 ≠ i) := by
  simp [bit,star]

lemma bit_top {n} (v : V n) : bit v Finset.univ = true := by simp [bit]

lemma fits_seed {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} {S : Finset (V n)} {g : ℕ}
    (hs : pureRows ⊆ A) (h : Fits A (raw ∪ S.image neg).toList need g) (i : Keys n) :
    ∃ b : Bool, (i,b) ∈ S := by
  by_contra H
  have topA : Finset.univ ∈ A := hs (Finset.mem_insert_self _ _)
  have starA : star i ∈ A := hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨C, hm, _, _, _, ht⟩ := h
  obtain ⟨t, _, hval⟩ := ht _ (mem_need_neg (i,false))
  let L := (raw ∪ S.image neg).toList
  have hcol : ∀ f ∈ L, f (star i) = true → f Finset.univ = true := by
    intro f hf
    simp only [L,Finset.mem_toList,Finset.mem_union,raw,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hf
    rcases hf with (((((rfl | rfl) | ⟨v,rfl⟩) | ⟨j,rfl⟩) | ⟨j,rfl⟩) | ⟨⟨j,b⟩,hj,rfl⟩)
    · simp
    · simp
    · simp [bit_top]
    · simp [same,bit_top]
    · simp [mixed,same,bit_star]
    · have hji : j ≠ i := fun e => H ⟨b,e ▸ hj⟩
      simp [neg,bit_star,hji]
  have hle : ∀ k, (L.map (fun f => f (star i))).getD k false = true →
      (L.map (fun f => f Finset.univ)).getD k false = true := by
    intro k
    by_cases hk : k < L.length
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk] using
        hcol L[k] (List.getElem_mem hk)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt hk)]
  have hw := W_mono C.gates (fun a ha => by simpa using (hm a ha).1) (L.map (fun f => f (star i)))
    (L.map (fun f => f Finset.univ)) (by simp) hle t
  change (C.wires (L.map (fun f => f (star i)))).getD t false = true →
    (C.wires (L.map (fun f => f Finset.univ))).getD t false = true at hw
  rw [hval _ starA,hval _ topA] at hw
  simp [neg,bit_top,bit_star] at hw


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

lemma fits_of_has {α : Type} {A : Finset α} {N : Finset (α → Bool)} {L : List (α → Bool)}
    {gs : List Gate} {g : ℕ} (hL : 0 < L.length) (ok : Ok L.length gs) (budget : gs.length ≤ g)
    (col : ∀ f ∈ N, Has L gs f) : Fits A L N g := by
  refine ⟨⟨gs,0⟩,?_,reads_of_ok' ok 0,?_,budget,?_⟩
  · intro a ha
    exact ⟨by simpa using (ok.1 a ha).1,(ok.1 a ha).2⟩
  · change 0 < L.length + gs.length
    omega
  · intro f hf
    obtain ⟨t,ht,hval⟩ := col f hf
    exact ⟨t,ht,fun x _ => hval x⟩

lemma fit_bound {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (S : Finset (V n)) (p : ℕ)
    (seeds : ∀ i, ∃ b : Bool, (i,b) ∈ S) (budget : 5*(Fintype.card (Keys n))-S.card ≤ p) :
    Fits A (raw ∪ S.image neg).toList need p := by
  let L := (raw ∪ S.image neg).toList
  have rawHas (gs) (f) (h : f ∈ raw) : Has L gs f :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_left _ h))
  have seedHas (gs) (v) (h : v ∈ S) : Has L gs (neg v) :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have localG (gs : List Gate) (ok : Ok L.length gs) (i : Keys n) :
      ∃ gt, Ext L.length gs gt ∧
        gt.length + (S.filter (fun v => v.1 = i)).card = gs.length + 5 ∧
        Has L gt (zeroPair i) ∧ ∀ b : Bool, Has L gt (arrow (i,b)) ∧ Has L gt (neg (i,b)) := by
    obtain ⟨b,hb⟩ := seeds i
    have atom0 : ∀ x, GateOp.and.eval [neg (i,b) x,same i x] = zeroPair i x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, neg, same, zeroPair] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have atom1 : ∀ x, GateOp.and.eval [bit (i,b) x,mixed i x] = arrow (i,b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, arrow, neg, mixed, same, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have atom2 : ∀ x, GateOp.and.eval [neg (i,b) x,mixed i x] = arrow (i,!b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, arrow, neg, mixed, same, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have neg2 : ∀ x, GateOp.or.eval [zeroPair i x,arrow (i,b) x] = neg (i,!b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id, arrow, neg, zeroPair, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    obtain ⟨g1,e1,l1,a0⟩ := Has.gate ok .and (Or.inl rfl) (seedHas gs (i,b) hb) (rawHas gs _ (mem_raw_same i)) atom0
    obtain ⟨g2,e2,l2,a1⟩ := Has.gate e1.1 .and (Or.inl rfl) (rawHas g1 _ (mem_raw_bit (i,b))) (rawHas g1 _ (mem_raw_mixed i)) atom1
    obtain ⟨g3,e3,l3,a2⟩ := Has.gate e2.1 .and (Or.inl rfl) (seedHas g2 (i,b) hb) (rawHas g2 _ (mem_raw_mixed i)) atom2
    have E := (e1.trans e2).trans e3
    have ar (c : Bool) : Has L g3 (arrow (i,c)) := by
      cases b <;> cases c <;> first | exact (a1.mono e3) | exact a2
    have sf : S.filter (fun v => v.1 = i) = if (i,!b) ∈ S then {(i,b),(i,!b)} else {(i,b)} := by
      ext ⟨j,c⟩
      by_cases hj : j = i
      · subst j
        by_cases h : (i,!b) ∈ S <;> cases b <;> cases c <;> simp_all
      · simp [hj,Finset.mem_filter]
        split <;> simp [hj]
    by_cases hh : (i,!b) ∈ S
    · have card : (S.filter (fun v => v.1 = i)).card = 2 := by rw [sf,if_pos hh]; cases b <;> simp
      refine ⟨g3,E,by omega,(a0.mono e2).mono e3,fun c => ⟨ar c,seedHas _ _ ?_⟩⟩
      cases b <;> cases c <;> assumption
    · have card : (S.filter (fun v => v.1 = i)).card = 1 := by rw [sf,if_neg hh]; simp
      obtain ⟨g4,e4,l4,n2⟩ := Has.gate e3.1 .or (Or.inr rfl) ((a0.mono e2).mono e3) (a1.mono e3) neg2
      refine ⟨g4,E.trans e4,by omega,((a0.mono e2).mono e3).mono e4,fun c => ⟨(ar c).mono e4,?_⟩⟩
      cases b <;> cases c <;> first | exact seedHas _ _ hb | exact n2
  have batch (s : Finset (Keys n)) :
      ∃ gs, Ok L.length gs ∧
        gs.length + (S.filter (fun v => v.1 ∈ s)).card = 5*s.card ∧
        ∀ i ∈ s, Has L gs (zeroPair i) ∧ ∀ b : Bool, Has L gs (arrow (i,b)) ∧ Has L gs (neg (i,b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],⟨by simp,by simp⟩,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨gs,ok,len,hgs⟩ := ih
      obtain ⟨gt,e,l,hgt⟩ := localG gs ok i
      have eq : S.filter (fun v => v.1 ∈ insert i s) = S.filter (fun v => v.1 = i) ∪ S.filter (fun v => v.1 ∈ s) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
        tauto
      have dj : Disjoint (S.filter (fun v => v.1 = i)) (S.filter (fun v => v.1 ∈ s)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hi ((Finset.mem_filter.1 h1).2 ▸ (Finset.mem_filter.1 h2).2)
      refine ⟨gt,e.1,?_,?_⟩
      · rw [eq,Finset.card_union_of_disjoint dj,Finset.card_insert_of_notMem hi]
        omega
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hgt
        · exact ⟨(hgs j hj).1.mono e,fun b => ⟨((hgs j hj).2 b).1.mono e,((hgs j hj).2 b).2.mono e⟩⟩
  obtain ⟨gs,ok,len,cols⟩ := batch Finset.univ
  simp at len
  have hsize : Fintype.card (Keys n) = n.1 + (n.2.1 + n.2.2) := by simp [Keys]
  have hL : 0 < L.length := by have := rawHas [] _ (mem_raw_const (n := n) false); obtain ⟨t,ht,_⟩ := this; simpa using (Nat.zero_lt_of_lt ht)
  refine fits_of_has hL ok (by omega) (fun f hf => ?_)
  rcases need_cases hf with ⟨v,rfl⟩ | ⟨i,rfl⟩ | ⟨v,rfl⟩
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).2
  · exact (cols i (Finset.mem_univ _)).1
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).1


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Tag (n : ℕ × ℕ × ℕ) := V n ⊕ (Keys n ⊕ V n)

def signal {n} : Tag n → X n → Bool
  | .inl v => neg v
  | .inr (.inl i) => zeroPair i
  | .inr (.inr v) => arrow v

def Agree {α : Type} (A : Finset α) (f g : α → Bool) : Prop := ∀ x ∈ A, f x = g x

def Separates {n} (A : Finset (X n)) : Prop :=
  (∀ v, ¬ Agree A (arrow v) (fun _ => false)) ∧
  (∀ v u, v ≠ u → ¬ Agree A (arrow v) (arrow u)) ∧
  (∀ v i, ¬ Agree A (arrow v) (mixed i))

lemma arrow_on {n} (v : V n) (x : X n) (h : arrow v x = true) : bit v x = true ∧ bit (v.1,!v.2) x = false := by
  simpa [arrow,neg] using h

lemma signal_top {n} (t : Tag n) : signal t Finset.univ = false := by
  rcases t with v | i | v <;> simp [signal, neg, zeroPair, arrow, bit_top]

lemma neg_star {n} (v : V n) (i : Keys n) : neg v (star i) = decide (v.1 = i) := by
  simp [neg,bit_star]

lemma zeroPair_star {n} (i j : Keys n) : zeroPair i (star j) = decide (i = j) := by
  simp [zeroPair,neg_star]

lemma arrow_star {n} (v : V n) (i : Keys n) : arrow v (star i) = false := by
  simp [arrow,neg_star,bit_star]

lemma mixed_star {n} (i j : Keys n) : mixed i (star j) = false := by
  simp [mixed,same,bit_star]

lemma signal_inj {n} {A : Finset (X n)} (pure : pureRows ⊆ A) (sep : Separates A) :
    ∀ t u : Tag n, Agree A (signal t) (signal u) → t = u := by
  classical
  have hstar (i : Keys n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have ha (v : V n) : ∃ x ∈ A, arrow v x = true := by
    simpa [Agree,not_forall,Bool.not_eq_false] using sep.1 v
  have nz (v : V n) : ¬ Agree A (neg v) (zeroPair v.1) := by
    intro H
    obtain ⟨x,hx,h⟩ := ha (v.1,!v.2)
    obtain ⟨h1,h2⟩ := arrow_on _ _ h
    have eq := H x hx
    rcases v with ⟨i,b⟩
    cases b <;> simp only [Prod.fst,Prod.snd,Bool.not_false,Bool.not_true] at h1 h2 <;>
      simp [zeroPair,neg,h1,h2] at eq
  have nn (v : V n) : ¬ Agree A (neg v) (neg (v.1,!v.2)) := by
    intro H
    obtain ⟨x,hx,h⟩ := ha v
    obtain ⟨h1,h2⟩ := arrow_on _ _ h
    simpa [neg,h1,h2] using H x hx
  intro t u H
  rcases t with v | i | v <;> rcases u with w | j | w
  · have F := H (star v.1) (hstar _)
    simp [signal,neg_star] at F
    have eq1 : v.1 = w.1 := F.symm
    have eq2 : v.2 = w.2 := by
      by_contra diseq
      have eq : w = (v.1,!v.2) := Prod.ext eq1.symm (by
        revert diseq
        change ¬v.2 = w.2 → w.2 = !v.2
        cases v.2 <;> cases w.2 <;> decide)
      exact nn v (eq ▸ H)
    exact congrArg Sum.inl (Prod.ext eq1 eq2)
  · have F := H (star v.1) (hstar _)
    simp [signal,neg_star,zeroPair_star] at F
    exact False.elim (nz v (F ▸ H))
  · simpa [signal,neg_star,arrow_star] using H (star v.1) (hstar _)
  · have F := H (star i) (hstar _)
    simp [signal,neg_star,zeroPair_star] at F
    exact False.elim (nz w (fun x hx => by simpa [signal,F] using (H x hx).symm))
  · have F := H (star i) (hstar _)
    simp [signal,zeroPair_star] at F
    simp [F]
  · simpa [signal,zeroPair_star,arrow_star] using H (star i) (hstar _)
  · simpa [signal,neg_star,arrow_star] using H (star w.1) (hstar _)
  · simpa [signal,zeroPair_star,arrow_star] using H (star j) (hstar _)
  · by_contra h
    exact sep.2.1 v w (fun e => h (congrArg (fun q => Sum.inr (Sum.inr q)) e)) H

lemma signal_raw {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} (pure : pureRows ⊆ A) (sep : Separates A)
    (t : Tag n) (f : X n → Bool) (hf : f ∈ raw) : ¬ Agree A (signal t) f := by
  have htop : Finset.univ ∈ A := pure (Finset.mem_insert_self _ _)
  have hstar (i : Keys n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with ((((rfl | rfl) | ⟨v,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · intro H
    rcases t with v | j | v
    · simpa [signal,neg_star] using H (star v.1) (hstar _)
    · simpa [signal,zeroPair_star] using H (star j) (hstar _)
    · exact sep.1 v H
  · intro H; simpa [signal_top] using H Finset.univ htop
  · intro H; simpa [signal_top,bit_top] using H Finset.univ htop
  · intro H; simpa [signal_top,same,bit_top] using H Finset.univ htop
  · intro H
    rcases t with v | j | v
    · simpa [signal,neg_star,mixed_star] using H (star v.1) (hstar _)
    · simpa [signal,zeroPair_star,mixed_star] using H (star j) (hstar _)
    · exact sep.2.2 v i H

lemma bound_from_separation {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} {S : Finset (V n)} {p : ℕ}
    (pure : pureRows ⊆ A) (sep : Separates A) (h : Fits A (raw ∪ S.image neg).toList need p) :
    5*(Fintype.card (Keys n))-S.card ≤ p := by
  classical
  let L := (raw ∪ S.image neg).toList
  let keys : Finset (Tag n) := Finset.univ \ S.image Sum.inl
  obtain ⟨C,_,_,_,hsize,targets⟩ := h
  have has (t : ↥keys) : ∃ k < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun f => f x))).getD k false = signal t x := by
    apply targets
    rcases t.val with v | i | v
    · exact mem_need_neg v
    · exact mem_need_zeroPair i
    · exact mem_need_arrow v
  choose wire hwire hval using has
  have generated (t : ↥keys) : L.length ≤ wire t := by
    by_contra H
    have hi : wire t < L.length := Nat.lt_of_not_ge H
    let f := L[wire t]
    have hAgree : Agree A (signal t) f := by
      intro x hx
      have h := hval t x hx
      change val (L.map (fun f => f x)) C.gates (wire t) = signal t x at h
      rw [val_input _ _ _ (by simpa using hi)] at h
      simpa [f,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi] using h.symm
    have hf : f ∈ raw ∪ S.image neg := Finset.mem_toList.1 (List.getElem_mem hi)
    rcases Finset.mem_union.1 hf with hr | hs
    · exact signal_raw pure sep t f hr hAgree
    · obtain ⟨v,hv,he⟩ := Finset.mem_image.1 hs
      have eAgr : Agree A (signal t) (neg v) := by rw [he]; exact hAgree
      have eq := signal_inj pure sep (t : Tag n) (.inl v) eAgr
      exact (Finset.mem_sdiff.1 t.property).2 (eq ▸ Finset.mem_image_of_mem _ hv)
  let map : ↥keys → Fin C.size := fun t => ⟨wire t-L.length, by
    change wire t - (raw ∪ S.image neg).toList.length < C.size
    have h : wire t < (raw ∪ S.image neg).toList.length + C.size := hwire t
    have hh : (raw ∪ S.image neg).toList.length ≤ wire t := generated t
    omega⟩
  have hinj : Function.Injective map := by
    intro t u h
    have he := congrArg Fin.val h
    have eq : wire t = wire u := by
      have ht := generated t
      have hu := generated u
      change wire t-L.length = wire u-L.length at he
      omega
    apply Subtype.ext
    apply signal_inj pure sep
    intro x hx
    rw [← hval t x hx,← hval u x hx,eq]
  have cnt := Fintype.card_le_of_injective map hinj
  have hk : keys.card = 5*(Fintype.card (Keys n))-S.card := by
    dsimp [keys]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ Sum.inl_injective]
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  simpa [hk] using (by simpa using cnt : keys.card ≤ C.size).trans hsize


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Atom (n : ℕ × ℕ × ℕ) := Keys n ⊕ V n

def atom {n} : Atom n → X n → Bool
  | .inl i => zeroPair i
  | .inr v => arrow v

lemma fullSeparates {n} : Separates (Finset.univ : Finset (X n)) := by
  classical
  have singleton (v u : V n) : arrow v {u} = decide (v = u) := by
    rcases v with ⟨i,b⟩
    rcases u with ⟨j,c⟩
    cases b <;> cases c <;> simp [arrow,bit,neg]
  refine ⟨?_,?_,?_⟩
  · intro v h
    simpa [singleton] using h {v} (Finset.mem_univ _)
  · intro v u hne h
    simpa [singleton,hne.symm] using h {v} (Finset.mem_univ _)
  · intro v i h
    rcases v with ⟨j,b⟩
    by_cases eq : j = i
    · subst j
      have r := h {(i,!b)} (Finset.mem_univ _)
      cases b <;> simp [singleton,mixed,same,bit] at r
    · have r := h {(j,b)} (Finset.mem_univ _)
      cases b <;> simp [singleton,mixed,same,bit,Ne.symm eq] at r

lemma collision {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (skip : V n)
    (replace : (∃ f ∈ raw, Agree A (arrow skip) f) ∨ ∃ v, v ≠ skip ∧ Agree A (arrow skip) (arrow v)) :
    Fits A (raw ∪ (Finset.univ : Finset (V n)).image neg).toList need (3*(Fintype.card (Keys n))-1) := by
  classical
  let L := (raw ∪ (Finset.univ : Finset (V n)).image neg).toList
  let lift (f : X n → Bool) : ↥A → Bool := fun x => f x
  let L' := L.map lift
  have len : L'.length = L.length := List.length_map _
  have inRaw (f) (h : f ∈ raw) : f ∈ L := Finset.mem_toList.2 (Finset.mem_union_left _ h)
  have inNeg (v) : neg v ∈ L := Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hL : 0 < L.length := List.length_pos_of_mem (inRaw _ (mem_raw_const false))
  have input (gs : List Gate) (f) (hf : f ∈ L) : Has L' gs (lift f) := Has.input _ (List.mem_map.2 ⟨f,hf,rfl⟩)
  have push (gs : List Gate) (ok : Ok L'.length gs) (t : Atom n) :
      ∃ gt, Ext L'.length gs gt ∧ gt.length = gs.length+1 ∧ Has L' gt (lift (atom t)) := by
    cases t with
    | inl i => exact Has.gate ok .and (Or.inl rfl) (input _ _ (inNeg (i,false))) (input _ _ (inNeg (i,true))) (by intro x; simp [lift,atom,zeroPair,GateOp.eval])
    | inr v => exact Has.gate ok .and (Or.inl rfl) (input _ _ (inRaw _ (mem_raw_bit v))) (input _ _ (inNeg (v.1,!v.2))) (by intro x; simp [lift,atom,arrow,GateOp.eval])
  have batch (T : Finset (Atom n)) : ∃ gs, Ok L'.length gs ∧ gs.length = T.card ∧ ∀ t ∈ T, Has L' gs (lift (atom t)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],⟨by simp,by simp⟩,by simp,by simp⟩
    | @insert t T ht ih =>
      obtain ⟨gs,ok,lg,hs⟩ := ih
      obtain ⟨gt,e,lt,ha⟩ := push gs ok t
      refine ⟨gt,e.1,by rw [lt,lg,Finset.card_insert_of_notMem ht],fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ha
      · exact (hs _ hu).mono e
  obtain ⟨gs,ok,sz,hs⟩ := batch (Finset.univ.erase (.inr skip))
  have allAr (v : V n) : Has L' gs (lift (arrow v)) := by
    by_cases h : v = skip
    · subst v
      rcases replace with ⟨f,hf,heq⟩ | ⟨v,hv,heq⟩
      · have eq : lift (arrow skip) = lift f := funext (fun x => heq x x.property)
        rw [eq]; exact input _ _ (inRaw _ hf)
      · have eq : lift (arrow skip) = lift (arrow v) := funext (fun x => heq x x.property)
        rw [eq]; exact hs (.inr v) (by simp [hv])
    · exact hs (.inr v) (by simp [h])
  have hsz : gs.length = 3*(Fintype.card (Keys n))-1 := by
    rw [sz,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  rw [len] at ok
  refine ⟨⟨gs,0⟩,fun a ha => ⟨by simpa using (ok.1 a ha).1,(ok.1 a ha).2⟩,reads_of_ok' ok 0,?_,hsz.le,?_⟩
  · change 0 < L.length + gs.length; omega
  · intro f hf
    have out : Has L' gs (lift f) := by
      rcases need_cases hf with ⟨v,rfl⟩ | ⟨i,rfl⟩ | ⟨v,rfl⟩
      · exact input _ _ (inNeg v)
      · exact hs (.inl i) (by simp)
      · exact allAr v
    obtain ⟨t,ht,hval⟩ := out
    have ht' : t < L.length + gs.length := by simpa only [len] using ht
    refine ⟨t,ht',fun x hx => ?_⟩
    simpa [L',lift,List.map_map,val,Function.comp_def,Circuit.wires] using hval ⟨x,hx⟩

lemma keeps_iff {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (pure : pureRows ⊆ A) :
    Keeps A ↔ Separates A := by
  classical
  constructor
  · intro H
    have bad (v : V n) (q : (∃ f ∈ raw, Agree A (arrow v) f) ∨ ∃ u, u ≠ v ∧ Agree A (arrow v) (arrow u)) : False := by
      have C := (H Finset.univ (3*(Fintype.card (Keys n))-1)).1 (collision A v q)
      have B := bound_from_separation (Finset.subset_univ _) fullSeparates C
      have hn : 0 < Fintype.card (Keys n) := Fintype.card_pos_iff.mpr ⟨v.1⟩
      simp [Fintype.card_prod] at B
      simp [Keys] at hn
      omega
    refine ⟨fun v h => bad v (Or.inl ⟨_,mem_raw_const false,h⟩),?_,fun v i h => bad v (Or.inl ⟨_,mem_raw_mixed i,h⟩)⟩
    intro v u hne H'
    exact bad v (Or.inr ⟨u,hne.symm,H'⟩)
  · intro H S g
    exact ⟨fun h => fit_bound _ _ _ (fits_seed pure h) (bound_from_separation pure H h),fits_mono (Finset.subset_univ _)⟩


open Finset

def Dist {α : Type} [Fintype α] (w : α → ℕ) (f g : α → Bool) : ℕ :=
  ∑ x, if f x ≠ g x then w x else 0

def Valid {n} [DecidableEq (X n → Bool)] (D : ℕ) (w : X n → ℕ) : Prop :=
  ∀ loss : X n → ℕ, (∑ x, loss x) < D → Keeps (Finset.univ.filter (fun x => loss x < w x))

lemma dist_add {α : Type} [Fintype α] (w e : α → ℕ) (f g : α → Bool) :
    Dist (fun x => w x + e x) f g = Dist w f g + Dist e f g := by
  simp only [Dist,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x ≠ g x <;> simp [h]

lemma dist_char {α : Type} [Fintype α] (D : ℕ) (w : α → ℕ) (f g : α → Bool) :
    (∀ loss : α → ℕ, (∑ x, loss x) < D →
      ¬ Agree (Finset.univ.filter (fun x => loss x < w x)) f g) ↔ D ≤ Dist w f g := by
  classical
  constructor
  · intro H
    by_contra h
    have bad := H (fun x => if f x ≠ g x then w x else 0) (Nat.lt_of_not_ge h)
    apply bad
    intro x hx
    by_contra he
    simpa [he] using (Finset.mem_filter.1 hx).2
  · intro H loss hl eq
    have bound : Dist w f g ≤ ∑ x, loss x := by
      apply Finset.sum_le_sum
      intro x hx
      split
      · rename_i neq
        by_contra hh
        exact neq (eq x (Finset.mem_filter.2 ⟨hx,Nat.lt_of_not_ge hh⟩))
      · exact Nat.zero_le _
    omega

lemma valid_dist {n} [DecidableEq (X n → Bool)] (D : ℕ) (w : X n → ℕ)
    (pure : ∀ x ∈ (pureRows : Finset (X n)), D ≤ w x) :
    Valid D w ↔
      (∀ v, D ≤ Dist w (arrow v) (fun _ => false)) ∧
      (∀ v u, v ≠ u → D ≤ Dist w (arrow v) (arrow u)) ∧
      (∀ v i, D ≤ Dist w (arrow v) (mixed i)) := by
  have sub (loss : X n → ℕ) (hl : (∑ x, loss x) < D) :
      pureRows ⊆ Finset.univ.filter (fun x => loss x < w x) := by
    intro x hx
    have h := Finset.single_le_sum (f := loss) (fun a _ => Nat.zero_le (loss a)) (Finset.mem_univ x)
    have hp := pure x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x,by omega⟩
  constructor
  · intro H
    refine ⟨fun v => (dist_char D w _ _).1 (fun loss hl => ?_),
      fun v u hv => (dist_char D w _ _).1 (fun loss hl => ?_),
      fun v i => (dist_char D w _ _).1 (fun loss hl => ?_)⟩
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).1 v
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).2.1 v u hv
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).2.2 v i
  · intro H loss hl
    apply (keeps_iff _ (sub loss hl)).2
    exact ⟨fun v => (dist_char D w _ _).2 (H.1 v) loss hl,
      fun v u h => (dist_char D w _ _).2 (H.2.1 v u h) loss hl,
      fun v i => (dist_char D w _ _).2 (H.2.2 v i) loss hl⟩




noncomputable section
open Finset
open scoped BigOperators

private lemma splitBool60338 (b : Bool) : b=false ∨ b=true := by cases b <;> simp

def tally {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) := ∑ x, if f x then w x else 0

lemma twoDisjoint {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) (D : ℕ)
    (hfg : ∀ x, ¬(f x = true ∧ g x = true))
    (hD : (∑ x, w x) ≤ 2*D) (hf : D ≤ tally w f) (hg : D ≤ tally w g) :
    (∑ x, w x) = 2*D ∧ tally w f = D ∧ tally w g = D ∧
      ∀ x, 0 < w x → g x = !(f x) := by
  classical
  let both := fun x => (if f x then w x else 0)+(if g x then w x else 0)
  have hpoint (x : X) : both x ≤ w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have hs : tally w f + tally w g = ∑ x, both x := by
    simp only [tally,both,Finset.sum_add_distrib]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ => hpoint x)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x hx
  by_contra ne
  have hlt : both x < w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have strict : (∑ x, both x) < ∑ x, w x :=
    Finset.sum_lt_sum (fun y _ => hpoint y) ⟨x,Finset.mem_univ _,hlt⟩
  omega

lemma tallyPair {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) :
    tally w (fun x => xor (f x) (g x)) + 2*tally w (fun x => f x && g x) =
      tally w f+tally w g := by
  classical
  simp only [tally, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hf | hf <;>
    rcases splitBool60338 (g x) with hg | hg <;> simp [hf,hg] <;> omega

lemma weightedCongr {X : Type*} [Fintype X] (w : X → ℕ) {f g : X → Bool}
    (agree : ∀ x, 0 < w x → f x = g x) : tally w f = tally w g := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0 < w x
  · rw [agree x h]
  · have z : w x = 0 := by omega
    simp [z]

lemma doubleOverlap {X : Type*} [Fintype X] (w : X → ℕ) (f g ng : X → Bool) (D : ℕ)
    (total : (∑ x, w x) = 2*D) (hf : tally w f = D) (hg : tally w g = D)
    (hn : ∀ x, 0 < w x → ng x = !(g x))
    (dl : D ≤ tally w (fun x => xor (f x) (g x)))
    (dr : D ≤ tally w (fun x => xor (f x) (ng x))) :
    2*tally w (fun x => f x && g x) = D := by
  classical
  have eq : tally w (fun x => xor (f x) (ng x)) =
      tally w (fun x => !(xor (f x) (g x))) := by
    apply weightedCongr
    intro x hx
    rw [hn x hx]
    cases f x <;> cases g x <;> rfl
  have part : tally w (fun x => xor (f x) (g x)) + tally w (fun x => !(xor (f x) (g x))) = ∑ x, w x := by
    simp only [tally, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases splitBool60338 (xor (f x) (g x)) with hh | hh <;> simp [hh]
  have ident := tallyPair w f g
  omega

lemma tallyNot {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) :
    tally w f + tally w (fun x => !(f x)) = ∑ x, w x := by
  classical
  simp only [tally,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hh | hh <;> simp [hh]

def law {I X : Type*} [Fintype X] (w : X → ℕ) (port : I → Bool → X → Bool) (D : ℕ) :=
  (∑ x, w x) = 2*D ∧
  (∀ x, 0<w x → ∀ i, port i false x = !(port i true x)) ∧
  (∀ i, tally w (port i true) = D) ∧
  (∀ i j, i≠j → 2*tally w (fun x => port i true x && port j true x)=D)

private lemma opposite_same (b c x : Bool) (h : b≠c) :
    xor (if b then x else !x) (if c then x else !x) = true := by
  cases b <;> cases c <;> cases x <;> simp_all

private lemma equal_xor (b x y : Bool) :
    xor (if b then x else !x) (if b then y else !y) = xor x y := by
  cases b <;> cases x <;> cases y <;> rfl

private lemma unequal_xor (b c x y : Bool) (h : b≠c) :
    xor (if b then x else !x) (if c then y else !y) = !(xor x y) := by
  cases b <;> cases c <;> cases x <;> cases y <;> simp_all

lemma lawCriteria {I X : Type*} [Fintype X] (i0 : I) (w : X → ℕ)
    (p : I → Bool → X → Bool) (D : ℕ)
    (disjoint : ∀ i x, ¬(p i true x=true ∧ p i false x=true))
    (bound : (∑ x, w x) ≤ 2*D) :
    law w p D ↔
      (∀ i b, D ≤ tally w (p i b)) ∧
      (∀ i j b c, (i,b) ≠ (j,c) → D ≤ tally w (fun x => xor (p i b x) (p j c x))) ∧
      (∀ i j b, D ≤ tally w (fun x => xor (p i b x) (p j false x || p j true x))) := by
  classical
  constructor
  · rintro ⟨total,pol,one,two⟩
    have allOne (i : I) (b : Bool) : tally w (p i b)=D := by
      cases b with
      | true => exact one i
      | false =>
        have eq := weightedCongr w (f := p i false) (g := fun x => !(p i true x)) (fun x hx => pol x hx i)
        have on := one i
        have nt := tallyNot w (p i true)
        omega
    have val (i : I) (b : Bool) {x : X} (hx : 0<w x) :
        p i b x = (if b then p i true x else !(p i true x)) := by
      cases b with
      | false => exact pol x hx i
      | true => rfl
    refine ⟨fun i b => (allOne i b).ge,?_,?_⟩
    · intro i j b c diff
      by_cases ij : i=j
      · subst j
        have bc : b≠c := fun e => diff (e ▸ rfl)
        have ee : tally w (fun x => xor (p i b x) (p i c x)) = tally w (fun _ => true) := by
          apply weightedCongr
          intro x hx
          rw [val i b hx,val i c hx]
          exact opposite_same b c _ bc
        have et : tally w (fun _ => true) = ∑ x, w x := by simp [tally]
        rw [et] at ee
        change D ≤ tally w (fun x => xor (p i b x) (p i c x))
        omega
      · have hbase := tallyPair w (p i true) (p j true)
        rw [one i,one j,two i j ij] at hbase
        let g := fun x => xor (p i true x) (p j true x)
        have hg : tally w g=D := by dsimp [g]; omega
        have ng := tallyNot w g
        have hng : tally w (fun x => !(g x))=D := by omega
        have hconvert : tally w (fun x => xor (p i b x) (p j c x)) =
            (if b=c then tally w g else tally w (fun x => !(g x))) := by
          split <;> rename_i hh
          · subst c
            apply weightedCongr
            intro x hx
            rw [val i b hx,val j b hx]
            exact equal_xor b _ _
          · apply weightedCongr
            intro x hx
            rw [val i b hx,val j c hx]
            exact unequal_xor b c _ _ hh
        rw [hconvert,hg,hng]; simp
    · intro i j b
      have eq : tally w (fun x => xor (p i b x) (p j false x || p j true x)) =
          tally w (fun x => !(p i b x)) := by
        apply weightedCongr
        intro x hx
        rw [pol x hx j]
        cases p j true x <;> cases p i b x <;> rfl
      rw [eq]
      have nt := tallyNot w (p i b)
      have on := allOne i b
      omega
  · rintro ⟨single,pair,_⟩
    have sat (i : I) := twoDisjoint w (p i true) (p i false) D (disjoint i) bound (single i true) (single i false)
    refine ⟨(sat i0).1,fun x hx i => (sat i).2.2.2 x hx,fun i => (sat i).2.1,?_⟩
    intro i j ne
    apply doubleOverlap w (p i true) (p j true) (p j false) D (sat i0).1 (sat i).2.1 (sat j).2.1
      (fun x hx => (sat j).2.2.2 x hx)
    · exact pair i j true true (fun eq => ne (congrArg Prod.fst eq))
    · exact pair i j true false (fun eq => ne (congrArg Prod.fst eq))

end
lemma pureRows_card {n} : (pureRows : Finset (X n)).card = Fintype.card (Keys n)+1 := by
  have inj : Function.Injective (@star n) := by
    intro i j h
    have F := congrArg (bit (i,false)) h
    simpa [bit_star] using F
  have notTop : (Finset.univ : X n) ∉ Finset.univ.image star := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.1 h
    have F := congrArg (bit (i,false)) he
    simp [bit_star,bit_top] at F
  simp [pureRows,Finset.card_insert_of_notMem notTop,Finset.card_image_of_injective _ inj]

lemma same_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (i : Keys n) : same i x = true := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩ <;> simp [same,bit_top,bit_star]

lemma arrow_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (v : V n) : arrow v x = false := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩
  · simp [arrow,neg,bit_top]
  · exact arrow_star _ _


lemma arrow_mixed_or {n} (i : Keys n) (x : X n) :
    mixed i x = (arrow (i,false) x || arrow (i,true) x) := by
  simp only [mixed,same,arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> rfl

lemma arrows_disjoint {n} (i : Keys n) (x : X n) :
    ¬ (arrow (i,false) x = true ∧ arrow (i,true) x = true) := by
  simp only [arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> decide


noncomputable section
open Finset

def anchors {n} (D : ℕ) (x : X n) := if x ∈ pureRows then D else 0

lemma anchorsMass {n} (D : ℕ) : (∑ x : X n, anchors D x) = (Fintype.card (Keys n)+1)*D := by
  classical
  simp [anchors,Finset.sum_ite_mem,pureRows_card]

lemma physicalEq {n} (i : Keys n) (x : X n) : mixed i x = (arrow (i,false) x || arrow (i,true) x) := by
  exact arrow_mixed_or i x

lemma anchorDrop {n} (w : X n → ℕ) (D : ℕ) (f g : X n → Bool)
    (agree : ∀ x ∈ (pureRows : Finset (X n)), f x=g x) :
    Dist (fun x => anchors D x+w x) f g = tally w (fun x => xor (f x) (g x)) := by
  classical
  unfold Dist tally
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈(pureRows : Finset (X n))
  · simp [agree x hx]
  · simp only [anchors,if_neg hx,Nat.zero_add]
    rcases splitBool60338 (f x) with hf | hf <;> rcases splitBool60338 (g x) with hg | hg <;> simp [hf,hg]

lemma anchoredLaw {n} [DecidableEq (X n → Bool)] (i0 : Keys n) (w : X n → ℕ)
    (D : ℕ) (budget : (∑ x,w x) ≤ 2*D) :
    Valid D (fun x => anchors D x+w x) ↔ law w (fun i b => arrow (i,b)) D := by
  classical
  have pure (x : X n) (hx : x∈pureRows) : D ≤ anchors D x + w x := by simp [anchors,hx]
  rw [valid_dist _ _ pure,lawCriteria i0 _ _ _ (fun i x h => arrows_disjoint i x ⟨h.2,h.1⟩) budget]
  have h0 (v : V n) : Dist (fun x => anchors D x+w x) (arrow v) (fun _ => false) = tally w (arrow v) := by
    rw [anchorDrop w D _ _ (fun x hx => arrow_on_pureRows x hx v)]
    simp
  have h1 (v u : V n) : Dist (fun x => anchors D x+w x) (arrow v) (arrow u) =
      tally w (fun x => xor (arrow v x) (arrow u x)) := anchorDrop w D _ _ (fun x hx =>
    (arrow_on_pureRows x hx v).trans (arrow_on_pureRows x hx u).symm)
  have h2 (v : V n) (i : Keys n) : Dist (fun x => anchors D x+w x) (arrow v) (mixed i) =
      tally w (fun x => xor (arrow v x) (arrow (i,false) x || arrow (i,true) x)) := by
    rw [anchorDrop w D _ _ (fun x hx => by simp [arrow_on_pureRows x hx v,mixed,same_on_pureRows x hx i])]
    simp only [physicalEq]
  simp_rw [h0,h1,h2]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun i t => a (i,t),fun i j t u h => b (i,t) (j,u) h,fun i j t => c (i,t) j⟩
  · rintro ⟨a,b,c⟩
    exact ⟨fun v => a v.1 v.2,fun v u h => b v.1 u.1 v.2 u.2 h,fun v i => c v.1 i v.2⟩

end
end PEqualNP.Outside.L_meta_60338
