import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_7870.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]

private lemma foldl_step_len (gs : List Gate) (init : List Bool) :
    (gs.foldl stepWire init).length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    simp [ih]
    omega

private lemma foldl_step_getD_lt (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (gs.foldl stepWire init).getD w Bool.false = init.getD w Bool.false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    have hlen : w < (gs.foldl stepWire init).length := by rw [foldl_step_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepWire inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  foldl_step_len C.gates inp

private lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : ℕ) (hw : w < inp.length) :
    (C.wires inp).getD w Bool.false = inp.getD w Bool.false :=
  foldl_step_getD_lt C.gates inp w hw

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((C.gates.take j).foldl stepWire inp).getD i Bool.false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set pref := (C.gates.take j).foldl stepWire inp
  have hplen : pref.length = inp.length + j := by
    simp only [pref, foldl_step_len, List.length_take]
    omega
  have hlt : inp.length + j < (stepWire pref C.gates[j]).length := by
    simp only [stepWire, List.length_append, List.length_singleton, hplen]; omega
  rw [foldl_step_getD_lt _ _ _ hlt]
  simp only [stepWire, List.getD_eq_getElem?_getD]
  rw [← hplen, List.getElem?_append_right (le_refl _)]
  simp

private lemma wires_getD_take_eq (C : Circuit) (inp : List Bool) (j i : ℕ)
    (hj : j ≤ C.gates.length) (hi : i < inp.length + j) :
    ((C.gates.take j).foldl stepWire inp).getD i Bool.false =
      (C.wires inp).getD i Bool.false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  rw [wires_eq_foldl]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  have hplen : ((C.gates.take j).foldl stepWire inp).length = inp.length + j := by
    rw [foldl_step_len, List.length_take]; omega
  exact (foldl_step_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire inp) i (by omega)).symm

private lemma wires_getD_gate_full (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (C.gates[j]).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires inp).getD i Bool.false) := by
  rw [wires_getD_gate C inp j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C inp j i (le_of_lt hj) (hrb i hi)

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w Bool.false = Bool.false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires inp).length ≤ w := by rw [wires_len]; exact hw
  rw [List.getElem?_eq_none hlen]
  rfl

abbrev V := Fin 26
abbrev X := V → Bool
def inp (x : X) := List.ofFn x ++ [true,false]
def wire (C : Circuit) (i : ℕ) (x : X) := (C.wires (inp x)).getD i false
def ors (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  (gateAt C j).op.eval [false,true]).image (28 + ·)
def ands (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  ¬(gateAt C j).op.eval [false,true]=true).image (28 + ·)
def Shape (W : ℕ → X → Bool) (O A : Finset ℕ) := ∀ w,
  (∃ b : Bool, ∀ x, W w x = b) ∨ (∃ i : V, ∀ x, W w x = x i) ∨
  ∃ a < w, ∃ b < w, (w ∈ A ∧ ∀ x, W w x = (W a x && W b x)) ∨
    w ∈ O ∧ ∀ x, W w x = (W a x || W b x)

private theorem inplen (x : X) : (inp x).length = 28 := by simp [inp]
private theorem base (C : Circuit) (w : ℕ) (hw : w < 28) (x : X) :
    wire C w x = (inp x).getD w false := wires_getD_input _ _ _ (by rw [inplen]; exact hw)
private theorem at26 (C : Circuit) (x : X) : wire C 26 x = true := by
  rw [base C 26 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
private theorem at27 (C : Circuit) (x : X) : wire C 27 x = false := by
  rw [base C 27 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
theorem shape (C : Circuit) (hm : Monotone2 C) : Shape (wire C) (ors C) (ands C) := by
  intro w
  by_cases hw : w < 26
  · refine Or.inr (Or.inl ⟨⟨w,hw⟩, fun x => ?_⟩)
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 28
  · rcases (show w = 26 ∨ w = 27 by omega) with rfl | rfl
    · exact Or.inl ⟨_, at26 C⟩
    · exact Or.inl ⟨_, at27 C⟩
  by_cases htop : w < 28 + C.gates.length
  · right; right
    let j := w - 28
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 28 + j := by dsimp [j]; omega
    let g := C.gates[j]
    obtain ⟨hg,hlen⟩ := hm g (List.getElem_mem hj)
    change g.op = GateOp.and ∨ g.op = GateOp.or at hg
    let idx := fun k : ℕ => if k < w then k else 27
    have idxlt (k : ℕ) : idx k < w := by dsimp [idx]; split <;> omega
    have get (x : X) (k : ℕ) :
        ((C.gates.take j).foldl stepWire (inp x)).getD k false = wire C (idx k) x := by
      by_cases h : k < w
      · simp only [idx, ite_eq_left h, wire]
        exact wires_getD_take_eq C (inp x) j k (by omega) (by rw [inplen]; omega)
      · simp only [idx, ite_eq_right h, at27]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        · rfl
        · rw [foldl_step_len, inplen, List.length_take, Nat.min_eq_left (by omega)]
          omega
    have eval (x : X) : wire C w x = g.op.eval (g.inputs.map fun k => wire C (idx k) x) := by
      have hh := wires_getD_gate C (inp x) j hj
      rw [inplen, ← eqw] at hh
      rw [wire, hh]
      congr 1
      exact List.map_congr_left fun k _ => get x k
    have memO (op : g.op = GateOp.or) : w ∈ ors C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    have memA (op : g.op = GateOp.and) : w ∈ ands C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    match hin : g.inputs with
    | [] =>
      rcases hg with op | op
      · exact ⟨26,by omega,26,by omega, Or.inl ⟨memA op,fun x => by simp [eval x, hin, op, GateOp.eval, at26]⟩⟩
      · exact ⟨27,by omega,27,by omega, Or.inr ⟨memO op,fun x => by simp [eval x, hin, op, GateOp.eval, at27]⟩⟩
    | [a] =>
      refine ⟨idx a, idxlt _, idx a, idxlt _, ?_⟩
      rcases hg with op | op
      · exact Or.inl ⟨memA op,fun x => by simp [eval x, hin,op,GateOp.eval]⟩
      · exact Or.inr ⟨memO op, fun x => by simp [eval x,hin,op,GateOp.eval]⟩
    | [a,b] =>
      refine ⟨idx a, idxlt _, idx b, idxlt _, ?_⟩
      rcases hg with op | op
      · exact Or.inl ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩
      · exact Or.inr ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩
    | _ :: _ :: _ :: _ => simp [hin] at hlen
  · exact Or.inl ⟨false, fun x => wires_getD_ge C (inp x) w (by rw [inplen]; omega)⟩



def firstAnd (W : ℕ → X → Bool) (w a : ℕ) : Prop :=
  a < w ∧ ∃ b < w, ∀ x, W w x = (W a x && W b x)
noncomputable def first (W : ℕ → X → Bool) (w : ℕ) : ℕ := by
  classical
  exact if e : ∃ a, firstAnd W w a then e.choose else 0
theorem first_ok {W : ℕ → X → Bool} {w : ℕ} (e : ∃ a, firstAnd W w a) :
    firstAnd W w (first W w)  := by
  classical
  simpa [first,e] using e.choose_spec

noncomputable def signature (W : ℕ → X → Bool) (A : Finset ℕ) (x : X) : Finset ℕ :=
  A.filter fun w => W (first W w) x = true
noncomputable section
theorem join_exact {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A) (x y : X)
    (same : signature W A x = signature W A y) (w : ℕ) :
    W w (fun i => x i || y i) = (W w x || W w y) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases sh w with ⟨c,h⟩|⟨i,h⟩|⟨a,ha,b,hb,⟨hw,h⟩|⟨_,h⟩⟩
    · simp [h]
    · simp only [h]
    · have ex : ∃ a, firstAnd W w a := ⟨a,ha,b,hb,h⟩
      obtain ⟨lt,bb,ltb,eq⟩ := first_ok ex
      have mem : w∈signature W A x ↔ w∈signature W A y := by rw [same]
      simp only [signature,Finset.mem_filter,hw,true_and] at mem
      have head : W (first W w) x = W (first W w) y := by
        cases hx : W (first W w) x <;> cases hy : W (first W w) y <;> simp_all
      simp only [eq,ih _ lt,ih _ ltb,head]
      cases W (first W w) y <;> simp
    · simp only [h,ih a ha,ih b hb]
      grind

theorem monoW {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A) {x y : X}
    (xy : ∀ i, x i = true → y i = true) (w : ℕ) : W w x = true → W w y = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases sh w with ⟨c,h⟩|⟨i,h⟩|⟨a,ha,b,hb,⟨_,h⟩|⟨_,h⟩⟩
    · simp only [h];exact id
    · simpa only [h] using xy i
    · simp only [h,Bool.and_eq_true];exact fun p => ⟨ih a ha p.1,ih b hb p.2⟩
    · simp only [h,Bool.or_eq_true];exact Or.imp (ih a ha) (ih b hb)

theorem row_capacity {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A)
    {R : Type} [Fintype R] (neg : R → X) (S : Finset (ℕ×ℕ))
    (rejects : ∀ r, ∃ z ∈ S, W z.1 (neg r)=false ∧ W z.2 (neg r)=false)
    (collision : ∀ r s : R, r≠s → ∀ z∈S, ∃ x : X, (∀ i, x i=true → (neg r i || neg s i)=true) ∧
       (W z.1 x=true ∨ W z.2 x=true)) :
    Fintype.card R ≤ S.card * 2^A.card := by
  classical
  choose f hf fo using rejects
  let code (r : R) : ↥S × ↥(A.powerset) :=
    (⟨f r,hf r⟩,⟨signature W A (neg r),Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩)
  have hin : Function.Injective code := by
    intro r s e
    by_contra hne
    have e1 : f r = f s := congrArg (fun t : ↥S × ↥(A.powerset) => t.1.val) e
    have ex : signature W A (neg r) = signature W A (neg s) :=
      congrArg (fun t : ↥S × ↥(A.powerset) => t.2.val) e
    obtain ⟨x,hx,h⟩ := collision r s hne (f r) (hf r)
    have hr := fo r
    have hs := fo s
    rw [← e1] at hs
    rcases h with h|h
    · have hit := monoW sh hx _ h
      rw [join_exact sh _ _ ex,hr.1,hs.1] at hit
      contradiction
    · have hit := monoW sh hx _ h
      rw [join_exact sh _ _ ex,hr.2,hs.2] at hit
      contradiction
  simpa using Fintype.card_le_of_injective code hin

theorem classified (C : Circuit) : (ors C).card + (ands C).card = C.size := by
  classical
  let q (j : ℕ) := (gateAt C j).op.eval [false,true] = true
  have inj : Function.Injective ((28+·) : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  unfold ors ands
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) q).trans (by simp)
end

inductive Rule (W : ℕ → X → Bool) (O A : Finset ℕ) (w : ℕ) : Type
  | const (c : Bool) (eqn : ∀ v, W w v=c)
  | var (i : V) (eqn : ∀ v, W w v=v i)
  | disj (a b : ℕ) (ha : a<w) (hb : b<w) (charged : w∈O)
      (eqn : ∀ v, W w v=(W a v || W b v))
  | conj (b : ℕ) (ha : first W w<w) (hb : b<w) (inA : w∈A)
      (eqn : ∀ v, W w v=(W (first W w) v && W b v))
noncomputable def rule {W O A} (sh : Shape W O A) (w : ℕ) : Rule W O A w := by
  apply Classical.choice
  rcases sh w with ⟨c,h⟩|⟨i,h⟩|⟨a,ha,b,hb,⟨hw,h⟩|⟨hw,h⟩⟩
  · exact ⟨.const c h⟩
  · exact ⟨.var i h⟩
  · have ex : ∃ i, firstAnd W w i := ⟨a,ha,b,hb,h⟩
    obtain ⟨hlt,b',h',eq⟩ := first_ok ex
    exact ⟨.conj b' hlt h' hw eq⟩
  · exact ⟨.disj a b ha hb hw h⟩

abbrev Atom := Option V
def atomVal (v : X) : Atom → Bool := fun i => i.elim true v
def active (S : Finset Atom) (v : X) : Prop := ∃ i∈S, atomVal v i=true
noncomputable def support {W O A} (sh : Shape W O A) (row : X) (w : ℕ) : Finset Atom :=
  match rule sh w with
  | .const c _ => if c then {none} else ∅
  | .var i _ => {some i}
  | .disj a b _ _ _ _ => support sh row a ∪ support sh row b
  | .conj b _ _ _ _ => if W (first W w) row then support sh row b else support sh row (first W w)
termination_by w

theorem behavior {W O A} (sh : Shape W O A) (r : X) :
    ∀ w, (∀ v, W w v=true → active (support sh r w) v) ∧
      ∀ v, signature W A r=signature W A v → (W w v=true ↔ active (support sh r w) v) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [support]
    cases e : rule sh w with
    | const c eq =>
      cases c <;> simp [eq,active,atomVal]
    | var i eq => simp [eq,active,atomVal]
    | disj a b ha hb _ eq =>
      have join (v : X) : active (support sh r a ∪ support sh r b) v ↔
          active (support sh r a) v ∨ active (support sh r b) v := by
        constructor
        · rintro ⟨i,hi,vv⟩
          rcases Finset.mem_union.mp hi with hs|hs
          · exact Or.inl ⟨i,hs,vv⟩
          · exact Or.inr ⟨i,hs,vv⟩
        · rintro (⟨i,hi,vv⟩|⟨i,hi,vv⟩)
          · exact ⟨i,Finset.mem_union_left _ hi,vv⟩
          · exact ⟨i,Finset.mem_union_right _ hi,vv⟩
      constructor
      · intro v nice
        rw [eq,Bool.or_eq_true] at nice
        exact (join v).mpr (nice.imp ((ih a ha).1 v) ((ih b hb).1 v))
      · intro v key
        rw [eq,Bool.or_eq_true,join,(ih a ha).2 v key,(ih b hb).2 v key]
    | conj b ha hb hw eq =>
      have head (v : X) (key : signature W A r=signature W A v) :
          W (first W w) r = W (first W w) v := by
        have mem : w∈signature W A r ↔ w∈signature W A v := by rw [key]
        simp only [signature,Finset.mem_filter,hw,true_and] at mem
        cases h₁ : W (first W w) r <;> cases h₂ : W (first W w) v <;> simp_all
      cases one : W (first W w) r with
      | true =>
        simp only [if_true]
        constructor
        · intro v t
          rw [eq,Bool.and_eq_true] at t
          exact (ih b hb).1 v t.2
        · intro v key
          have hz : W (first W w) v=true := (head v key).symm.trans one
          simpa only [eq,hz,Bool.true_and] using (ih b hb).2 v key
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        constructor
        · intro v t
          rw [eq,Bool.and_eq_true] at t
          exact (ih _ ha).1 v t.1
        · intro v key
          have hz : W (first W w) v=false := (head v key).symm.trans one
          simpa only [eq,hz,Bool.false_and] using (ih _ ha).2 v key

theorem path {W O A} (sh : Shape W O A) (r : X) (w : ℕ) :
    (support sh r w).card ≤ 1 ∨ (∃ i < w, support sh r w ⊆ support sh r i) ∨
    (w∈O ∧ ∃ a < w, ∃ b < w, support sh r w ⊆ support sh r a ∪ support sh r b) := by
  rw [support]
  cases h : rule sh w with
  | const c _ => left;cases c <;> simp
  | var i _ => left;simp
  | disj a b ha hb cell _ => exact Or.inr (Or.inr ⟨cell,a,ha,b,hb,Finset.Subset.refl _⟩)
  | conj b ha hb _ _ =>
    by_cases one : W (first W w) r=true
    · refine Or.inr (Or.inl ⟨b,hb,?_⟩)
      change (if W (first W w) r=true then _ else _) ⊆ support sh r b
      simp only [one,ite_true,Finset.Subset.refl]
    · refine Or.inr (Or.inl ⟨_,ha,?_⟩)
      change (if W (first W w) r=true then _ else _) ⊆ support sh r (first W w)
      simp only [one,Bool.false_eq_true,ite_false,Finset.Subset.refl]
end PEqualNP.Outside.L_meta_7870.Switch
namespace PEqualNP.Outside.L_meta_7870.Balanced
abbrev V := Fin 13
abbrev W := Fin 26
abbrev pt (p : V) : W := Fin.castAdd 13 p
abbrev ln (l : V) : W := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : W) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : W) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : W, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance

abbrev E := Fin 52
abbrev X := W → Bool
abbrev pidx (e : E) : Fin 13 := Fin.ofNat 13 (e.val % 13 + ([0,1,3,9] : List ℕ).getD (e.val / 13) 0)
abbrev lidx (e : E) : Fin 13 := Fin.ofNat 13 e.val
abbrev lv (e : E) : W := Fin.castAdd 13 (pidx e)
abbrev rv (e : E) : W := Fin.natAdd 13 (lidx e)
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
def dm (m : E) : X := fun v => ([42074634,17056265,1147395,6815755,17048596,34112530,2294790,13631510,34097192,1124388,4589580,27263020,1093712,2248776,9179160,54526040,2179233,4489361,18350129,41951408,4358466,8978722,36700258,16802144,8716932,17957444,6299844,33604288,17433864,35914888,12599688,107904,34867728,4729104,25199376,215808,2634784,9458208,50398752,431616,5261377,18908225,33696832,855041,10522754,37816450,292992,1710082,21037317,8532228,577793,3411973] : List ℕ).getD m.val 0 |>.testBit v.val
def flipped (x : X) (v : W) : X := fun j => x j || decide (j = v)
def pts (m : E) : Finset (Fin 13) := Finset.univ.filter fun p => dm m (Fin.castAdd 13 p)

def white (m : E) := (Finset.univ.filter fun i : W => dm m i=false).image (some : W → Option W)
end PEqualNP.Outside.L_meta_7870.Balanced
namespace PEqualNP.Outside.L_meta_7870.Frost
open Switch
abbrev E := Balanced.E
def lit (u : Atom) : Finset E := Finset.univ.filter fun m=>atomVal (Balanced.dm m) u=true
def live (W : ℕ→X→Bool) (i : ℕ) : Finset E := Finset.univ.filter fun m=>W i (Balanced.dm m)=true
def rich (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) := O.filter fun i=>p≤(live W i).card
def frozen (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) (r : E) := (rich W O p).filter fun i=>W i (Balanced.dm r)=false
def Price (k p : ℕ) := ∀Z : Finset Atom,k<Z.card → p≤(Z.biUnion lit).card
def protected (W : ℕ→X→Bool) (i : ℕ) (Z : Finset Atom) :=
  ∀u∈Z,lit u⊆live W i
end PEqualNP.Outside.L_meta_7870.Frost
namespace PEqualNP.Outside.L_meta_7870.Frost
open Switch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem two_atoms : ∀u v : Atom,u≠v → 20≤(lit u ∪ lit v).card := by decide +kernel
theorem price_one : Price 1 20 := by
  intro Z h
  obtain ⟨u,hu,v,hv,ne⟩:=Finset.one_lt_card.mp h
  exact (two_atoms u v ne).trans (Finset.card_le_card (Finset.union_subset
    (Finset.subset_biUnion_of_mem lit hu) (Finset.subset_biUnion_of_mem lit hv)))
private theorem triple0 : ∀ v w : V,((some (0:V)):Atom)≠some v → some (0:V)≠some w → v≠w → 27≤(lit (some (0:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple1 : ∀ v w : V,((some (1:V)):Atom)≠some v → some (1:V)≠some w → v≠w → 27≤(lit (some (1:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple2 : ∀ v w : V,((some (2:V)):Atom)≠some v → some (2:V)≠some w → v≠w → 27≤(lit (some (2:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple3 : ∀ v w : V,((some (3:V)):Atom)≠some v → some (3:V)≠some w → v≠w → 27≤(lit (some (3:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple4 : ∀ v w : V,((some (4:V)):Atom)≠some v → some (4:V)≠some w → v≠w → 27≤(lit (some (4:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple5 : ∀ v w : V,((some (5:V)):Atom)≠some v → some (5:V)≠some w → v≠w → 27≤(lit (some (5:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple6 : ∀ v w : V,((some (6:V)):Atom)≠some v → some (6:V)≠some w → v≠w → 27≤(lit (some (6:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple7 : ∀ v w : V,((some (7:V)):Atom)≠some v → some (7:V)≠some w → v≠w → 27≤(lit (some (7:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple8 : ∀ v w : V,((some (8:V)):Atom)≠some v → some (8:V)≠some w → v≠w → 27≤(lit (some (8:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple9 : ∀ v w : V,((some (9:V)):Atom)≠some v → some (9:V)≠some w → v≠w → 27≤(lit (some (9:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple10 : ∀ v w : V,((some (10:V)):Atom)≠some v → some (10:V)≠some w → v≠w → 27≤(lit (some (10:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple11 : ∀ v w : V,((some (11:V)):Atom)≠some v → some (11:V)≠some w → v≠w → 27≤(lit (some (11:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple12 : ∀ v w : V,((some (12:V)):Atom)≠some v → some (12:V)≠some w → v≠w → 27≤(lit (some (12:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple13 : ∀ v w : V,((some (13:V)):Atom)≠some v → some (13:V)≠some w → v≠w → 27≤(lit (some (13:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple14 : ∀ v w : V,((some (14:V)):Atom)≠some v → some (14:V)≠some w → v≠w → 27≤(lit (some (14:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple15 : ∀ v w : V,((some (15:V)):Atom)≠some v → some (15:V)≠some w → v≠w → 27≤(lit (some (15:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple16 : ∀ v w : V,((some (16:V)):Atom)≠some v → some (16:V)≠some w → v≠w → 27≤(lit (some (16:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple17 : ∀ v w : V,((some (17:V)):Atom)≠some v → some (17:V)≠some w → v≠w → 27≤(lit (some (17:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple18 : ∀ v w : V,((some (18:V)):Atom)≠some v → some (18:V)≠some w → v≠w → 27≤(lit (some (18:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple19 : ∀ v w : V,((some (19:V)):Atom)≠some v → some (19:V)≠some w → v≠w → 27≤(lit (some (19:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple20 : ∀ v w : V,((some (20:V)):Atom)≠some v → some (20:V)≠some w → v≠w → 27≤(lit (some (20:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple21 : ∀ v w : V,((some (21:V)):Atom)≠some v → some (21:V)≠some w → v≠w → 27≤(lit (some (21:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple22 : ∀ v w : V,((some (22:V)):Atom)≠some v → some (22:V)≠some w → v≠w → 27≤(lit (some (22:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple23 : ∀ v w : V,((some (23:V)):Atom)≠some v → some (23:V)≠some w → v≠w → 27≤(lit (some (23:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple24 : ∀ v w : V,((some (24:V)):Atom)≠some v → some (24:V)≠some w → v≠w → 27≤(lit (some (24:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
private theorem triple25 : ∀ v w : V,((some (25:V)):Atom)≠some v → some (25:V)≠some w → v≠w → 27≤(lit (some (25:V)) ∪ lit (some v) ∪ lit (some w)).card := by decide +kernel
theorem three_atoms (a b c : Atom) (ab : a≠b) (ac : a≠c) (bc : b≠c) : 27≤(lit a ∪ lit b ∪ lit c).card := by
  have none : lit Option.none=(Finset.univ : Finset E) := by ext m;simp [lit,atomVal]
  cases a with
  | none => simp [none]
  | some a =>
    cases b with
    | none => simp [none]
    | some b =>
      cases c with
      | none => simp [none]
      | some c =>
        have bc' : b≠c := fun eq=>bc (congrArg some eq)
        fin_cases a
        · exact triple0 b c ab ac bc'
        · exact triple1 b c ab ac bc'
        · exact triple2 b c ab ac bc'
        · exact triple3 b c ab ac bc'
        · exact triple4 b c ab ac bc'
        · exact triple5 b c ab ac bc'
        · exact triple6 b c ab ac bc'
        · exact triple7 b c ab ac bc'
        · exact triple8 b c ab ac bc'
        · exact triple9 b c ab ac bc'
        · exact triple10 b c ab ac bc'
        · exact triple11 b c ab ac bc'
        · exact triple12 b c ab ac bc'
        · exact triple13 b c ab ac bc'
        · exact triple14 b c ab ac bc'
        · exact triple15 b c ab ac bc'
        · exact triple16 b c ab ac bc'
        · exact triple17 b c ab ac bc'
        · exact triple18 b c ab ac bc'
        · exact triple19 b c ab ac bc'
        · exact triple20 b c ab ac bc'
        · exact triple21 b c ab ac bc'
        · exact triple22 b c ab ac bc'
        · exact triple23 b c ab ac bc'
        · exact triple24 b c ab ac bc'
        · exact triple25 b c ab ac bc'
theorem price_two : Price 2 27 := by
  intro Z h
  obtain ⟨D,s,hd⟩:=Finset.exists_subset_card_eq (show 3≤Z.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,e⟩:=Finset.card_eq_three.mp hd
  subst D
  have ha : a∈Z:=s (by simp)
  have hb : b∈Z:=s (by simp)
  have hc : c∈Z:=s (by simp)
  exact (three_atoms a b c ab ac bc).trans (Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (Finset.subset_biUnion_of_mem lit ha) (Finset.subset_biUnion_of_mem lit hb))
    (Finset.subset_biUnion_of_mem lit hc)))
end PEqualNP.Outside.L_meta_7870.Frost
