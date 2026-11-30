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
      simp only [one,ite_false,Finset.Subset.refl]
end PEqualNP.Outside.L_meta_7870.Switch
namespace PEqualNP.Outside.L_meta_7870.Anchor
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem pair_union (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O)
    (a b c d : ℕ) (z : α) (h₁ : z∈F a ∪ F b) (h₂ : z∈F c ∪ F d) :
    ((F a ∪ F b) ∪ (F c ∪ F d)).card ≤ O.card+3 := by
  classical
  let N := a+b+c+d+1
  obtain ⟨R,size,uncharged,tiny⟩ := thinout F O h z N
  have sz : R.card ≤ O.card := size.trans (Finset.card_filter_le ..)
  have small (i j : ℕ) (hi : i<N) (hj : j<N) (hz : z∈F i ∪ F j) :
      (((F i ∪ F j) \ R).erase z).card ≤ 1 := by
    have eq : (F i ∪ F j) \ R = (F i \ R) ∪ (F j \ R) := by ext v; simp; tauto
    have two : ((F i ∪ F j) \ R).card ≤ 2 := by
      rw [eq]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (tiny _ hi) (tiny _ hj))
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hz,uncharged⟩)]
    omega
  have ab := small a b (by dsimp [N];omega) (by dsimp [N];omega) h₁
  have cd := small c d (by dsimp [N];omega) (by dsimp [N];omega) h₂
  have sub : (F a ∪ F b) ∪ (F c ∪ F d) ⊆ insert z R ∪
      ((((F a ∪ F b) \ R).erase z) ∪ (((F c ∪ F d) \ R).erase z)) := by
    intro v
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert,Finset.mem_sdiff]
    tauto
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have more := Finset.card_union_le (s:=((F a ∪ F b) \ R).erase z) (t:=((F c ∪ F d) \ R).erase z)
  have hx := Finset.card_insert_le z R
  omega
end PEqualNP.Outside.L_meta_7870.Anchor
namespace PEqualNP.Outside.L_meta_7870.Switch

noncomputable def dark {W O A} (sh : Shape W O A) (x : X) (w : ℕ) : Finset Atom :=
  if W w x then ∅ else support sh x w

theorem darkPath {W O A} (sh : Shape W O A) (x : X) :
    Anchor.Admission (dark sh x) (O.filter (fun i => W i x=false)) := by
  classical
  intro w
  cases hw : W w x with
  | true => left;simp [dark,hw]
  | false =>
    simp only [dark,hw, Bool.false_eq_true, ite_false]
    cases eqn : rule sh w with
    | const c eq =>
      left
      rw [support,eqn]
      cases c <;> simp
    | var i eq =>
      left
      rw [support,eqn]
      simp
    | disj a b ha hb mem ev =>
      have eq := ev x
      rw [hw] at eq
      have cs := Bool.or_eq_false_iff.mp eq.symm
      right;right
      refine ⟨Finset.mem_filter.mpr ⟨mem,hw⟩,a,ha,b,hb,?_⟩
      rw [support,eqn]
      simp only [cs.1,cs.2,Bool.false_eq_true,ite_false,Finset.Subset.refl]
    | conj b ha hb mem ev =>
      right;left
      cases sel : W (first W w) x with
      | false =>
        refine ⟨_,ha,?_⟩
        rw [support,eqn]
        simp only [sel,Bool.false_eq_true,ite_false,Finset.Subset.refl]
      | true =>
        have cs : W b x=false := by simpa only [ev,sel,Bool.true_and] using hw
        refine ⟨b,hb,?_⟩
        rw [support,eqn]
        simp only [sel,cs,Bool.false_eq_true,ite_false,ite_true,Finset.Subset.refl]

theorem darkPair {W O A} (sh : Shape W O A) (x : X) (a b : ℕ)
    (ha : W a x = false) (hb : W b x = false) :
    (support sh x a ∪ support sh x b).card ≤ (O.filter fun i => W i x=false).card+2 := by
  classical
  let F := dark sh x
  let Z := O.filter fun i => W i x=false
  obtain ⟨R,hR,_,tiny⟩ := Anchor.thinout F Z (darkPath sh x) none (a+b+1)
  have hs : R.card ≤ Z.card := hR.trans (Finset.card_filter_le ..)
  have inc : F a ∪ F b ⊆ R ∪ ((F a \ R) ∪ (F b \ R)) := by
    intro w hw
    simp only [Finset.mem_union,Finset.mem_sdiff] at *
    tauto
  have u := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have v := Finset.card_union_le (F a \ R) (F b \ R)
  have al := tiny a (by omega)
  have bl := tiny b (by omega)
  have bound : (F a ∪ F b).card ≤ Z.card+2 := by omega
  simpa only [F,dark,ha,hb,Bool.false_eq_true,ite_false,Z] using bound

end PEqualNP.Outside.L_meta_7870.Switch
