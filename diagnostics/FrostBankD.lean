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
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem rows : ∀ m : E, Kind (pts m) ∧ frame (pts m) = dm m := by decide +kernel
set_option maxRecDepth 16000 in
theorem flags : ∀ e : E, Inc (pidx e) (lidx e) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem boundary : ∀ m : E, ∀ v : W, dm m v = false → ∃ e : E,
    flipped (dm m) v (lv e) = true ∧ flipped (dm m) v (rv e) = true := by decide +kernel



def cross (m n : E) := 24 ≤ (white m ∪ white n).card ∧ (white m ∩ white n).Nonempty
instance (m n : E) : Decidable (cross m n) := by unfold cross; infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h0 : ∀ n : E, (0 : E)≠n → cross 0 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h1 : ∀ n : E, (1 : E)≠n → cross 1 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h2 : ∀ n : E, (2 : E)≠n → cross 2 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h3 : ∀ n : E, (3 : E)≠n → cross 3 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h4 : ∀ n : E, (4 : E)≠n → cross 4 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h5 : ∀ n : E, (5 : E)≠n → cross 5 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h6 : ∀ n : E, (6 : E)≠n → cross 6 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h7 : ∀ n : E, (7 : E)≠n → cross 7 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h8 : ∀ n : E, (8 : E)≠n → cross 8 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h9 : ∀ n : E, (9 : E)≠n → cross 9 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h10 : ∀ n : E, (10 : E)≠n → cross 10 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h11 : ∀ n : E, (11 : E)≠n → cross 11 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h12 : ∀ n : E, (12 : E)≠n → cross 12 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h13 : ∀ n : E, (13 : E)≠n → cross 13 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h14 : ∀ n : E, (14 : E)≠n → cross 14 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h15 : ∀ n : E, (15 : E)≠n → cross 15 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h16 : ∀ n : E, (16 : E)≠n → cross 16 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h17 : ∀ n : E, (17 : E)≠n → cross 17 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h18 : ∀ n : E, (18 : E)≠n → cross 18 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h19 : ∀ n : E, (19 : E)≠n → cross 19 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h20 : ∀ n : E, (20 : E)≠n → cross 20 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h21 : ∀ n : E, (21 : E)≠n → cross 21 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h22 : ∀ n : E, (22 : E)≠n → cross 22 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h23 : ∀ n : E, (23 : E)≠n → cross 23 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h24 : ∀ n : E, (24 : E)≠n → cross 24 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h25 : ∀ n : E, (25 : E)≠n → cross 25 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h26 : ∀ n : E, (26 : E)≠n → cross 26 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h27 : ∀ n : E, (27 : E)≠n → cross 27 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h28 : ∀ n : E, (28 : E)≠n → cross 28 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h29 : ∀ n : E, (29 : E)≠n → cross 29 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h30 : ∀ n : E, (30 : E)≠n → cross 30 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h31 : ∀ n : E, (31 : E)≠n → cross 31 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h32 : ∀ n : E, (32 : E)≠n → cross 32 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h33 : ∀ n : E, (33 : E)≠n → cross 33 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h34 : ∀ n : E, (34 : E)≠n → cross 34 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h35 : ∀ n : E, (35 : E)≠n → cross 35 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h36 : ∀ n : E, (36 : E)≠n → cross 36 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h37 : ∀ n : E, (37 : E)≠n → cross 37 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h38 : ∀ n : E, (38 : E)≠n → cross 38 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h39 : ∀ n : E, (39 : E)≠n → cross 39 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h40 : ∀ n : E, (40 : E)≠n → cross 40 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h41 : ∀ n : E, (41 : E)≠n → cross 41 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h42 : ∀ n : E, (42 : E)≠n → cross 42 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h43 : ∀ n : E, (43 : E)≠n → cross 43 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h44 : ∀ n : E, (44 : E)≠n → cross 44 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h45 : ∀ n : E, (45 : E)≠n → cross 45 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h46 : ∀ n : E, (46 : E)≠n → cross 46 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h47 : ∀ n : E, (47 : E)≠n → cross 47 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h48 : ∀ n : E, (48 : E)≠n → cross 48 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h49 : ∀ n : E, (49 : E)≠n → cross 49 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h50 : ∀ n : E, (50 : E)≠n → cross 50 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h51 : ∀ n : E, (51 : E)≠n → cross 51 n := by decide +kernel
theorem separate : ∀ m n : E, m≠n → cross m n := by
  intro m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
end PEqualNP.Outside.L_meta_7870.Balanced
namespace PEqualNP.Outside.L_meta_7870.Rows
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
def points (q : ℕ) : Finset V := Finset.univ.filter fun p => q.testBit p.val
def pack (A : Finset V) : ℕ := ∑ p∈A, 2^p.val
def pool : Finset ℕ := ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 20, 22, 24, 32, 33, 34, 36, 40, 44, 48, 49, 64, 65, 66, 68, 72, 80, 88, 96, 98, 128, 129, 130, 132, 136, 144, 145, 160, 161, 176, 192, 196, 207, 256, 257, 258, 260, 261, 264, 272, 288, 290, 320, 322, 349, 352, 384, 392, 414, 467, 512, 513, 514, 515, 516, 520, 521, 522, 528, 544, 576, 580, 629, 640, 644, 698, 704, 768, 784, 828, 873, 934, 1024, 1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044, 1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258, 1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568, 1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048, 2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084, 2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266, 2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527, 2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072, 3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717, 3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098, 4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168, 4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353, 4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764, 4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163, 5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632, 5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272, 6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984, 7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668, 7692, 7837, 8014, 8191] : List ℕ).toFinset

set_option maxRecDepth 16000 in
theorem card_pool : pool.card=236 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem encode_pool : ∀ q ∈ pool, pack (points q)=q := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal0 : ∀ q ∈ ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal1 : ∀ q ∈ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal2 : ∀ q ∈ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal3 : ∀ q ∈ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal4 : ∀ q ∈ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal5 : ∀ q ∈ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal6 : ∀ q ∈ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal7 : ∀ q ∈ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal8 : ∀ q ∈ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal9 : ∀ q ∈ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal10 : ∀ q ∈ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal11 : ∀ q ∈ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal12 : ∀ q ∈ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal13 : ∀ q ∈ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal14 : ∀ q ∈ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal15 : ∀ q ∈ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal16 : ∀ q ∈ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal17 : ∀ q ∈ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal18 : ∀ q ∈ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal19 : ∀ q ∈ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal20 : ∀ q ∈ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal21 : ∀ q ∈ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal22 : ∀ q ∈ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal23 : ∀ q ∈ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal24 : ∀ q ∈ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal25 : ∀ q ∈ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal26 : ∀ q ∈ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal27 : ∀ q ∈ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal28 : ∀ q ∈ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal29 : ∀ q ∈ ([7692, 7837, 8014, 8191] : List ℕ).toFinset, Kind (points q) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem legal_pool : ∀ q ∈ pool, Kind (points q) := by
  intro q h
  have tab : pool = ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset ∪ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset ∪ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset ∪ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset ∪ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset ∪ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset ∪ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset ∪ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset ∪ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset ∪ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset ∪ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset ∪ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset ∪ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset ∪ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset ∪ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset ∪ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset ∪ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset ∪ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset ∪ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset ∪ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset ∪ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset ∪ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset ∪ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset ∪ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset ∪ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset ∪ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset ∪ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset ∪ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset ∪ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset ∪ ([7692, 7837, 8014, 8191] : List ℕ).toFinset := by decide +kernel
  rw [tab] at h
  simp only [Finset.mem_union] at h
  rcases h with h|hfinal
  case inr => exact legal29 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal28 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal27 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal26 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal25 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal24 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal23 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal22 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal21 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal20 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal19 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal18 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal17 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal16 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal15 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal14 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal13 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal12 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal11 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal10 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal9 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal8 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal7 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal6 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal5 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal4 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal3 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal2 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal1 _ hfinal
  exact legal0 _ h

theorem cross (A B : Finset V) (h : A ≠ B) (ca : Closed A) (cb : Closed B) :
    ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame A i || frame B i)=true := by
  have step (S T : Finset V) (hs : ¬ S ⊆ T) (ct : Closed T) :
      ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame S i || frame T i)=true := by
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hs
    obtain ⟨l,hl,inc⟩ := ct p hp'
    refine ⟨p,l,inc,?_⟩
    intro i hi
    rcases (of_decide_eq_true hi : i=pt p ∨ i=ln l) with rfl|rfl
    · simp [(frame_pt S p).mpr hp]
    · simp only [(frame_ln T l).mpr hl,Bool.or_true]
  by_cases sub : A ⊆ B
  · obtain ⟨p,l,inc,hh⟩ := step B A (fun ba => h (Finset.Subset.antisymm sub ba)) ca
    exact ⟨p,l,inc,fun i hi => by simpa [Bool.or_comm] using hh i hi⟩
  · exact step A B sub cb

end PEqualNP.Outside.L_meta_7870.Rows

namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Switch Rows
def covers (C : Circuit) (z : ℕ×ℕ) := ∀ p l, Inc p l →
    (wire C z.1 (pos p l) || wire C z.2 (pos p l))=true
def separates (C : Circuit) (S : Finset (ℕ×ℕ)) := ∀ u, Kind u →
    ∃ z∈S, ¬ (wire C z.1 (frame u) || wire C z.2 (frame u))=true
theorem projectiveCapacity (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (h : ∀ z∈S, covers C z) (sep : separates C S) : 236 ≤ S.card * 2^(ands C).card := by
  let mask (r : ↥pool) := points r.val
  have good (r : ↥pool) : Kind (mask r) := legal_pool r.val r.property
  have inj : Function.Injective mask := by
    intro r s hh
    apply Subtype.ext
    exact (encode_pool r.val r.property).symm.trans ((congrArg pack hh).trans (encode_pool s.val s.property))
  have res := row_capacity (shape C hm) (fun r : ↥pool => frame (mask r)) S
    (by intro r;obtain ⟨z,hz,hr⟩ := sep _ (good r);exact ⟨z,hz,Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hr)⟩)
    (by
      intro r s diff z hz
      obtain ⟨p,l,edge,sub⟩ := cross (mask r) (mask s) (fun eq => diff (inj eq)) (good r).1 (good s).1
      exact ⟨pos p l,sub,by simpa only [Bool.or_eq_true] using h z hz p l edge⟩)
  simpa only [Fintype.card_coe,card_pool] using res
theorem range_budget (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (h : ∀ z∈S, covers C z) (sep : separates C S) (cost : C.size+2*S.card≤64)
    (oc : 20 ≤ (ors C).card) : S.card≤20 ∧ 4≤(ands C).card := by
  have cap := projectiveCapacity C hm S h sep
  have cc := classified C
  have card22 : S.card≤22 := by omega
  have ca : 4≤(ands C).card := by
    by_contra! low
    have pow : (2:ℕ)^(ands C).card ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    have bound := Nat.mul_le_mul card22 pow
    norm_num at bound
    omega
  exact ⟨by omega,ca⟩

theorem allWhite (C : Circuit) (hm : Monotone2 C) (r m : Balanced.E)
    (key : signature (wire C) (ands C) (Balanced.dm r)=signature (wire C) (ands C) (Balanced.dm m))
    (z : ℕ×ℕ) (good : covers C z) (cold : (wire C z.1 (Balanced.dm m) || wire C z.2 (Balanced.dm m))=false) :
    Balanced.white m ⊆ support (shape C hm) (Balanced.dm r) z.1 ∪ support (shape C hm) (Balanced.dm r) z.2 := by
  let F := support (shape C hm) (Balanced.dm r)
  have off (i : Option Switch.V) (hi : i∈F z.1 ∪ F z.2) : atomVal (Balanced.dm m) i ≠ true := by
    obtain ⟨h0,h1⟩ := Bool.or_eq_false_iff.mp cold
    rcases Finset.mem_union.mp hi with h|h
    · exact fun v => Bool.false_ne_true (h0.symm.trans (((behavior (shape C hm) _ _).2 _ key).mpr ⟨i,h,v⟩))
    · exact fun v => Bool.false_ne_true (h1.symm.trans (((behavior (shape C hm) _ _).2 _ key).mpr ⟨i,h,v⟩))
  intro j hj
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  have miss : Balanced.dm m v=false := (Finset.mem_filter.mp hv).2
  obtain ⟨e,hl,hr⟩ := Balanced.boundary m v miss
  have hit := good (Balanced.pidx e) (Balanced.lidx e) (Balanced.flags e)
  change (wire C z.1 (Balanced.ep e) || wire C z.2 (Balanced.ep e))=true at hit
  have witness : ∃ t∈F z.1 ∪ F z.2, atomVal (Balanced.ep e) t=true := by
    rw [Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨t,ht,yes⟩ := (behavior (shape C hm) (Balanced.dm r) z.1).1 _ h
      exact ⟨t,Finset.mem_union_left _ ht,yes⟩
    · obtain ⟨t,ht,yes⟩ := (behavior (shape C hm) (Balanced.dm r) z.2).1 _ h
      exact ⟨t,Finset.mem_union_right _ ht,yes⟩
  obtain ⟨t,ht,yes⟩ := witness
  cases t with
  | none => exact (off none ht rfl).elim
  | some u =>
    change Balanced.ep e u=true at yes
    have isEnd : u=Balanced.lv e ∨ u=Balanced.rv e := of_decide_eq_true yes
    have flipped : Balanced.flipped (Balanced.dm m) v u=true :=
      isEnd.elim (fun h => h ▸ hl) (fun h => h ▸ hr)
    have no : Balanced.dm m u≠true := off (some u) ht
    have eq : u=v := by simpa [Balanced.flipped,no] using flipped
    exact eq ▸ ht

end PEqualNP.Outside.L_meta_7870
namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Switch Rows

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem white20 : ∀ m : Balanced.E, (Balanced.white m).card=20 := by decide +kernel

theorem coldEighteen (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (all : ∀ z∈S, covers C z) (sep : separates C S) (m : Balanced.E) :
    18 ≤ ((ors C).filter fun i => wire C i (Balanced.dm m)=false).card := by
  classical
  obtain ⟨q,hq,off⟩ := sep (Balanced.pts m) (Balanced.rows m).1
  change ¬(wire C q.1 (Balanced.frame (Balanced.pts m)) ||
    wire C q.2 (Balanced.frame (Balanced.pts m)))=true at off
  rw [(Balanced.rows m).2] at off
  have cold := Bool.eq_false_iff.mpr off
  obtain ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp cold
  have lo := Finset.card_le_card (allWhite C hm m m rfl q (all q hq) cold)
  have hi := darkPair (shape C hm) (Balanced.dm m) q.1 q.2 ha hb
  rw [white20] at lo
  omega

theorem litBudget (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (all : ∀ z∈S, covers C z) (sep : separates C S) :
    (∑ m : Balanced.E, ((ors C).filter fun i => wire C i (Balanced.dm m)=true).card)
       + 936 ≤ 52 * (ors C).card := by
  classical
  have localBound (m : Balanced.E) :
      ((ors C).filter fun i => wire C i (Balanced.dm m)=true).card + 18 ≤ (ors C).card := by
    have part := Finset.card_filter_add_card_filter_not (s:=ors C) (fun i => wire C i (Balanced.dm m)=true)
    simp only [Bool.not_eq_true] at part
    have := coldEighteen C hm S all sep m
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun m _ => localBound m)
  norm_num [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Balanced.E] at total ⊢ <;> exact total

end PEqualNP.Outside.L_meta_7870
namespace PEqualNP.Outside.L_meta_7870.Frost
open Switch
abbrev E := Balanced.E
def lit (u : Atom) : Finset E := Finset.univ.filter fun m=>atomVal (Balanced.dm m) u=true
def live (W : ℕ→X→Bool) (i : ℕ) : Finset E := Finset.univ.filter fun m=>W i (Balanced.dm m)=true
def rich (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) := O.filter fun i=>p≤(live W i).card
def frozen (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) (r : E) := (rich W O p).filter fun i=>W i (Balanced.dm r)=false
def Price (k p : ℕ) := ∀Z : Finset Atom,k<Z.card → p≤(Z.biUnion lit).card
def forcesRows (W : ℕ→X→Bool) (i : ℕ) (Z : Finset Atom) :=
  ∀u∈Z,lit u⊆live W i
theorem prefixCard (P : Finset ℕ) (n : ℕ) (hn : n∈P) :
    (P.filter (·<n+1)).card=(P.filter (·<n)).card+1 := by
  have eq : P.filter (·<n+1)=insert n (P.filter (·<n)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨px,l⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|q
      · exact Or.inr ⟨px,q⟩
      · exact Or.inl q
    · rintro (rfl|⟨px,l⟩)
      · exact ⟨hn,by omega⟩
      · exact ⟨px,by omega⟩
  rw [eq];simp
set_option maxHeartbeats 2000000 in
theorem thin {W O A} (sh : Shape W O A) (r : E) (k p : ℕ) (pos : 1≤k) (price : Price k p) (N : ℕ) :
    ∃R : Finset Atom, R.card≤ k*((A ∪ frozen W O p r).filter (·<N)).card ∧
    ∀i<N,W i (Balanced.dm r)=false →
      ((support sh (Balanced.dm r) i) \ R).card≤k ∧ forcesRows W i ((support sh (Balanced.dm r) i) \ R) := by
  classical
  let F:=support sh (Balanced.dm r)
  let P:=A ∪ frozen W O p r
  change ∃R : Finset Atom,R.card≤k*(P.filter (·<N)).card ∧
    ∀i<N,W i (Balanced.dm r)=false → (F i \ R).card≤k ∧ forcesRows W i (F i \ R)
  induction N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hr,past⟩:=ih
    have grow : (P.filter (·<n)).card≤(P.filter (·<n+1)).card := Finset.card_le_card (by
      intro i hi
      obtain ⟨pi,lt⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨pi,by omega⟩)
    have raise (D : Finset Atom) (ok : (R∪D).card≤k*(P.filter (·<n+1)).card)
        (head : W n (Balanced.dm r)=false → (F n \ (R∪D)).card≤k ∧ forcesRows W n (F n \ (R∪D))) :
        ∃Q : Finset Atom,Q.card≤k*(P.filter (·<n+1)).card ∧
          ∀i<n+1,W i (Balanced.dm r)=false → (F i \ Q).card≤k ∧ forcesRows W i (F i \ Q) := by
      refine ⟨R∪D,ok,?_⟩
      intro i hi cold
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with old|rfl
      · obtain ⟨sz,protect⟩:=past i old cold
        have sub : F i \ (R∪D) ⊆ F i \ R := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
        exact ⟨(Finset.card_le_card sub).trans sz,fun u hu=>protect u (sub hu)⟩
      · exact head cold
    have keep (head : W n (Balanced.dm r)=false → (F n \ R).card≤k ∧ forcesRows W n (F n \ R)) : ∃Q : Finset Atom,Q.card≤k*(P.filter (·<n+1)).card ∧
          ∀i<n+1,W i (Balanced.dm r)=false → (F i \ Q).card≤k ∧ forcesRows W i (F i \ Q) := by
      apply raise ∅
      · simpa using hr.trans (Nat.mul_le_mul_left k grow)
      · simpa using head
    by_cases cold : W n (Balanced.dm r)=false
    case neg => exact keep (fun bad=>False.elim (cold bad))
    have spend (D : Finset Atom) (sz : D.card≤k) (paid : n∈P)
        (head : (F n \ (R∪D)).card≤k ∧ forcesRows W n (F n \ (R∪D))) : ∃Q : Finset Atom,Q.card≤k*(P.filter (·<n+1)).card ∧
          ∀i<n+1,W i (Balanced.dm r)=false → (F i \ Q).card≤k ∧ forcesRows W i (F i \ Q) := by
      apply raise D _ (fun _=>head)
      rw [prefixCard P n paid,Nat.mul_succ]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add hr sz)
    have hF : F n=support sh (Balanced.dm r) n := rfl
    rw [support] at hF
    cases t : rule sh n with
    | const c eq =>
      rw [t] at hF
      have z : c=false := (eq _).symm.trans cold
      simp [z] at hF
      apply keep
      simp [hF,forcesRows]
    | var u eq =>
      rw [t] at hF
      change F n={some u} at hF
      apply keep
      intro _
      refine ⟨(Finset.card_le_card Finset.sdiff_subset).trans (by simpa [hF] using pos),?_⟩
      intro a ha m h
      have e : a=some u := by simpa [hF] using (Finset.mem_sdiff.mp ha).1
      subst a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(eq _).trans (Finset.mem_filter.mp h).2⟩
    | conj b ha hb paid eq =>
      rw [t] at hF
      have small : (F n \ R).card≤k := by
        cases e : W (first W n) (Balanced.dm r)
        · have ff : F n=F (first W n) := by simpa [e,F] using hF
          rw [ff];exact (past _ ha e).1
        · have cb : W b (Balanced.dm r)=false := by simpa [eq,e] using cold
          have ff : F n=F b := by simpa [e,F] using hF
          rw [ff];exact (past _ hb cb).1
      apply spend (F n \ R) small (Finset.mem_union_left _ paid)
      have empty : F n \ (R∪(F n \ R))=∅ := by ext a;simp;tauto
      rw [empty]
      simp [forcesRows]
    | disj a b ha hb paid eq =>
      rw [t] at hF
      change F n=F a ∪ F b at hF
      have both:=Bool.or_eq_false_iff.mp ((eq _).symm.trans cold)
      obtain ⟨sa,pa⟩:=past a ha both.1
      obtain ⟨sb,pb⟩:=past b hb both.2
      have part : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro u hu
        obtain ⟨mem,notR⟩:=Finset.mem_sdiff.mp hu
        rw [hF] at mem
        exact (Finset.mem_union.mp mem).elim (fun h=>Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,notR⟩))
          (fun h=>Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,notR⟩))
      have protect : forcesRows W n (F n \ R) := by
        intro u hu m hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [eq,Bool.or_eq_true]
        rcases Finset.mem_union.mp (part hu) with h|h
        · exact Or.inl (Finset.mem_filter.mp (pa _ h hm)).2
        · exact Or.inr (Finset.mem_filter.mp (pb _ h hm)).2
      by_cases small : (F n \ R).card≤k
      · exact keep (fun _=>⟨small,protect⟩)
      have high : p≤(live W n).card :=
        (price _ (Nat.lt_of_not_ge small)).trans (Finset.card_le_card (Finset.biUnion_subset.mpr protect))
      have charged : n∈P:=Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨paid,high⟩,cold⟩)
      have two:= (Finset.card_le_card part).trans ((Finset.card_union_le ..).trans (Nat.add_le_add sa sb))
      obtain ⟨D,sub,sz⟩:=Finset.exists_subset_card_eq (show (F n \ R).card-k≤(F n \ R).card by omega)
      apply spend D (by omega) charged
      have diff : F n \ (R∪D)=(F n \ R) \ D := by ext u;simp;tauto
      rw [diff]
      exact ⟨by rw [Finset.card_sdiff_of_subset sub];omega, fun u hu=>protect _ (Finset.mem_sdiff.mp hu).1⟩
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
namespace PEqualNP.Outside.L_meta_7870.Frost
open Switch
set_option maxHeartbeats 1500000
def zeros (W : ℕ→X→Bool) (i : ℕ) : Finset E := Finset.univ.filter fun m=>W i (Balanced.dm m)=false
theorem split (W : ℕ→X→Bool) (i : ℕ) : (live W i).card+(zeros W i).card=52 := by
  have H:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset E)) (fun m=>W i (Balanced.dm m)=true)
  simpa [live,zeros,Bool.not_eq_true] using H
theorem freezeCount (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) :
    (∑m : E,(frozen W O p m).card)=∑i∈rich W O p,(zeros W i).card := by
  classical
  simp only [frozen,zeros,Finset.card_filter]
  exact Finset.sum_comm
theorem priceCount (W : ℕ→X→Bool) (O : Finset ℕ) (p : ℕ) :
    (∑m : E,(frozen W O p m).card)+(∑i∈rich W O p,(live W i).card)=52*(rich W O p).card := by
  rw [freezeCount,←Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ rich W O p,52 := Finset.sum_congr rfl fun i _=>by have :=split W i;omega
    _ = _ := by simp [Nat.mul_comm]
theorem massFloor (W : ℕ→X→Bool) (O : Finset ℕ) :
    20*(rich W O 20).card+7*(rich W O 27).card≤∑i∈rich W O 20,(live W i).card := by
  classical
  let B:=rich W O 20
  let D:=rich W O 27
  have sub : D ⊆ B := fun i hi=>Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1,(show 20≤27 by decide).trans (Finset.mem_filter.mp hi).2⟩
  have lift := Finset.sum_le_sum (s:=B) (f:=fun i=>20 + (if i∈D then 7 else 0))
    (g:=fun i=>(live W i).card) (by
      intro i hi
      by_cases good : i∈D
      · simpa [good] using (Finset.mem_filter.mp good).2
      · simpa [good] using (Finset.mem_filter.mp hi).2)
  have f : B.filter (·∈D)=D := by ext i;simp only [Finset.mem_filter];exact ⟨And.right,fun hi=>⟨sub hi,hi⟩⟩
  simpa [B,D] using (show 20*B.card+7*D.card≤∑i∈B,(live W i).card by
    rw [Finset.sum_add_distrib,←Finset.sum_filter] at lift
    simpa [f,Nat.mul_comm] using lift)
theorem census (W : ℕ→X→Bool) (O A : Finset ℕ)
    (one : ∀m : E,18≤A.card+(frozen W O 20 m).card)
    (two : ∀m : E,8≤A.card+(frozen W O 27 m).card)
    (roof : (∑i∈O,(live W i).card)+936≤52*O.card) :
    936+20*(rich W O 20).card+7*(rich W O 27).card≤52*A.card+52*(rich W O 20).card ∧
    416+27*(rich W O 27).card≤52*A.card+52*(rich W O 27).card ∧
    20*(rich W O 20).card+7*(rich W O 27).card+936≤52*O.card := by
  classical
  have X : 936≤52*A.card+∑m : E,(frozen W O 20 m).card := by
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun m _=>one m)
    norm_num [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,E,Balanced.E] at H ⊢
    exact H
  have Y : 416≤52*A.card+∑m : E,(frozen W O 27 m).card := by
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun m _=>two m)
    norm_num [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,E,Balanced.E] at H ⊢
    exact H
  have P:=priceCount W O 20
  have Q:=priceCount W O 27
  have L:=massFloor W O
  have M : 27*(rich W O 27).card≤∑i∈rich W O 27,(live W i).card := by
    have H:=Finset.sum_le_sum (s:=rich W O 27) (f:=fun _=>27) (g:=fun i=>(live W i).card)
      (fun _ hi=>(Finset.mem_filter.mp hi).2)
    simpa [Nat.mul_comm] using H
  have U : (∑i∈rich W O 20,(live W i).card)≤∑i∈O,(live W i).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  omega
theorem atLeast33 (a o b c : ℕ) (and4 : 4≤a) (or20 : 20≤o)
    (x : 936+20*b+7*c≤52*a+52*b) (y : 416+27*c≤52*a+52*c) (z : 20*b+7*c+936≤52*o) : 33≤a+o := by
  by_contra! h
  have ha : a≤12 := by omega
  interval_cases a <;> omega
end PEqualNP.Outside.L_meta_7870.Frost
namespace PEqualNP.Outside.L_meta_7870.Frost
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
theorem perRow (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (good : ∀z∈S,covers C z) (sep : separates C S) (m : E) (k p : ℕ) (pos : 1≤k) (price : Price k p) :
    20≤k*((ands C).card+(frozen (wire C) (ors C) p m).card+2) := by
  classical
  obtain ⟨q,hq,off⟩:=sep (Balanced.pts m) (Balanced.rows m).1
  change ¬(wire C q.1 (Balanced.frame (Balanced.pts m)) || wire C q.2 (Balanced.frame (Balanced.pts m)))=true at off
  rw [(Balanced.rows m).2] at off
  have cold:=Bool.eq_false_iff.mpr off
  obtain ⟨ca,cb⟩:=Bool.or_eq_false_iff.mp cold
  have all:=allWhite C hm m m rfl q (good q hq) cold
  let F:=support (shape C hm) (Balanced.dm m)
  change Balanced.white m⊆F q.1 ∪ F q.2 at all
  let N:=q.1+q.2+1
  obtain ⟨R,cost,small⟩:=thin (shape C hm) m k p pos price N
  obtain ⟨x,_⟩:=small q.1 (by dsimp [N];omega) ca
  obtain ⟨y,_⟩:=small q.2 (by dsimp [N];omega) cb
  change (F q.1 \ R).card≤k at x
  change (F q.2 \ R).card≤k at y
  have contain : F q.1 ∪ F q.2 ⊆ R ∪ ((F q.1 \ R) ∪ (F q.2 \ R)) := by
    intro u hu
    by_cases inR : u∈R
    · exact Finset.mem_union_left _ inR
    · apply Finset.mem_union_right
      exact (Finset.mem_union.mp hu).elim (fun ha=>Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,inR⟩))
        (fun hb=>Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,inR⟩))
  have lhs:=Finset.card_le_card (all.trans contain)
  rw [white20] at lhs
  have h1:=Finset.card_union_le R ((F q.1 \ R) ∪ (F q.2 \ R))
  have h2:=Finset.card_union_le (F q.1 \ R) (F q.2 \ R)
  have pay : R.card≤k*((ands C).card+(frozen (wire C) (ors C) p m).card) := cost.trans
    (Nat.mul_le_mul_left k ((Finset.card_filter_le ..).trans (Finset.card_union_le ..)))
  calc
    20 ≤ R.card+(k+k) := by omega
    _ ≤ k*((ands C).card+(frozen (wire C) (ors C) p m).card)+(k+k) := Nat.add_le_add_right pay _
    _ = _ := by ring
theorem atMost15 (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (good : ∀z∈S,covers C z) (sep : separates C S) (budget : C.size+2*S.card≤64)
    (or20 : 20≤(ors C).card) : S.card≤15 := by
  classical
  have one (m:E) : 18≤(ands C).card+(frozen (wire C) (ors C) 20 m).card := by
    have H:=perRow C hm S good sep m 1 20 (by decide) price_one
    omega
  have two (m:E) : 8≤(ands C).card+(frozen (wire C) (ors C) 27 m).card := by
    have H:=perRow C hm S good sep m 2 27 (by decide) price_two
    omega
  have roof : (∑i∈ors C,(live (wire C) i).card)+936≤52*(ors C).card := by
    have swap : (∑i∈ors C,(live (wire C) i).card)= ∑m:E,((ors C).filter fun i=>wire C i (Balanced.dm m)=true).card := by
      simp only [live,Finset.card_filter]
      exact Finset.sum_comm
    rw [swap]
    exact litBudget C hm S good sep
  obtain ⟨x,y,z⟩:=census (wire C) (ors C) (ands C) one two roof
  have H:=atLeast33 _ _ _ _ (range_budget C hm S good sep budget or20).2 or20 x y z
  have Csize:=classified C
  omega
end PEqualNP.Outside.L_meta_7870.Frost
