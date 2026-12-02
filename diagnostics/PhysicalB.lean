import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.Generation
abbrev V (n m:ℕ) := Fin n ⊕ Fin m
end PEqualNP.Outside.L_meta_17681.Generation
namespace PEqualNP.Outside.L_meta_17681.Generation
inductive GateView (α : Type) (w : ℕ) where
  | zero
  | input (q : α)
  | meet (a b : ℕ) (ha:a<w) (hb:b<w)
  | join (a b : ℕ) (ha:a<w) (hb:b<w)
structure Tape (α : Type) where
  view : ∀w,GateView α w
  ors : Finset ℕ
  ands : Finset ℕ
  orMem : ∀w a b ha hb, view w=.join a b ha hb → w∈ors
  andMem : ∀w a b ha hb, view w=.meet a b ha hb → w∈ands
namespace Tape
variable {α : Type} [DecidableEq α]
def eval (D : Tape α) (x : α→Bool) (w : ℕ) : Bool :=
  match D.view w with
  | .zero => false
  | .input q => x q
  | .meet a b _ _ => D.eval x a && D.eval x b
  | .join a b _ _ => D.eval x a || D.eval x b
termination_by w
def raw (D : Tape α) (w : ℕ) : Finset α :=
  match D.view w with
  | .zero => ∅
  | .input q => {q}
  | .meet .. => ∅
  | .join a b _ _ => D.raw a ∪ D.raw b
termination_by w
def Meet (D : Tape α) (w : ℕ) := ∃a b, ∃ha:a<w,∃hb:b<w,D.view w=.meet a b ha hb
end Tape
end PEqualNP.Outside.L_meta_17681.Generation
namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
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

def decode {n m:ℕ} (i:Fin (n+m)) : V n m := Fin.addCases Sum.inl Sum.inr i
def word {n m:ℕ} (x:V n m→Bool) := List.ofFn (fun j:Fin (n+m)=>x (decode j))
def physical {n m} (C:Circuit) (x:V n m→Bool) (w:ℕ) := (C.wires (word x)).getD w false
def ports (n:ℕ) (C:Circuit) (b:Bool) := ((Finset.range C.size).filter fun j=>(gateAt C j).op.eval [false,true]=b).image (n+·)

theorem portSum (n:ℕ) (C:Circuit) : (ports n C false).card+(ports n C true).card=C.size := by
  classical
  have inj:Function.Injective ((n+·):ℕ→ℕ):=fun i j h=>Nat.add_left_cancel h
  unfold ports
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) (fun j=>(gateAt C j).op.eval [false,true]=false)
  simpa using h

def ViewOK {n m} (C:Circuit) (w:ℕ) : GateView (V n m) w → Prop
  | .zero => ∀x:V n m→Bool,physical C x w=false
  | .input q => ∀x:V n m→Bool,physical C x w=x q
  | .meet a b _ _ => w∈ports (n+m) C false ∧ ∀x:V n m→Bool,physical C x w=(physical C x a && physical C x b)
  | .join a b _ _ => w∈ports (n+m) C true ∧ ∀x:V n m→Bool,physical C x w=(physical C x a || physical C x b)

theorem classify {n m} (C:Circuit) (ao:IsAO2 (n+m) C) (w:ℕ) :
    ∃v:GateView (V n m) w, ViewOK C w v ∧ ∀h:w<n+m,v=.input (decode ⟨w,h⟩) := by
  by_cases raw:w<n+m
  · refine ⟨.input (decode ⟨w,raw⟩),?_,fun _=>rfl⟩
    intro x
    unfold physical
    rw [wires_getD_input _ _ _ (by simpa [word] using raw)]
    simp [word,List.getD_eq_getElem?_getD,raw]
  let j:=w-(n+m)
  have eqw : n+m+j=w := by dsimp [j];omega
  by_cases actual:j<C.gates.length
  · let g:=C.gates[j]
    have eqgate : gateAt C j=g := by simp [gateAt,g,List.getD_eq_getElem?_getD,actual]
    have hg:g∈C.gates := List.getElem_mem actual
    obtain ⟨a,b,hab⟩ : ∃a b,g.inputs=[a,b] := List.length_eq_two.mp (ao.2.2 g hg)
    have prior (i:ℕ) (hi:i∈g.inputs) : i<w := by
      rw [←eqw]
      exact ao.2.1 j actual i (eqgate ▸ hi)
    have ha:=prior a (by simp [hab])
    have hb:=prior b (by simp [hab])
    have atom (x:V n m→Bool) : physical C x w=g.op.eval [physical C x a,physical C x b] := by
      have step:=wires_getD_gate_full C (word x) j actual (fun i hi=>by
        have h:=prior i hi
        simpa only [word,List.length_ofFn,eqw] using h)
      change (C.wires (word x)).getD w false=_
      have ilen : (word x).length=n+m := by simp [word]
      have inp : (C.gates[j]).inputs=[a,b] := hab
      rw [ilen,eqw,inp,List.map_cons,List.map_cons,List.map_nil] at step
      exact step
    have pay (v:Bool) (s:g.op.eval [false,true]=v) : w∈ports (n+m) C v := by
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr actual,eqgate ▸ s⟩,eqw⟩
    rcases (show g.op=.and ∨ g.op=.or from ao.1 g hg) with hop|hop
    · exact ⟨.meet a b ha hb,⟨pay false (by simp [hop,GateOp.eval]),fun x=>by simpa [hop,GateOp.eval] using atom x⟩,fun hh=>(raw hh).elim⟩
    · exact ⟨.join a b ha hb,⟨pay true (by simp [hop,GateOp.eval]),fun x=>by simpa [hop,GateOp.eval] using atom x⟩,fun hh=>(raw hh).elim⟩
  · refine ⟨.zero,?_,fun hh=>(raw hh).elim⟩
    intro x
    apply wires_getD_ge
    simp only [word,List.length_ofFn]
    omega

theorem diagram {n m} (C:Circuit) (ao:IsAO2 (n+m) C) :
    ∃D:Tape (V n m), D.ands=ports (n+m) C false ∧ D.ors=ports (n+m) C true ∧
      (∀x w,D.eval x w=physical C x w) ∧ ∀q:V n m,∃w,D.raw w={q} := by
  classical
  choose v ok raw using classify (n:=n) (m:=m) C ao
  let D:Tape (V n m):=⟨v,ports (n+m) C true,ports (n+m) C false,
    fun w a b ha hb g=>by have h:=ok w;rw [g] at h;exact h.1,
    fun w a b ha hb g=>by have h:=ok w;rw [g] at h;exact h.1⟩
  refine ⟨D,rfl,rfl,?_,?_⟩
  · intro x w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      have h:=ok w
      rw [Tape.eval]
      cases view:D.view w with
      | zero => change v w=.zero at view;rw [view] at h;exact (h x).symm
      | input q => change v w=.input q at view;rw [view] at h;exact (h x).symm
      | meet a b ha hb =>
        change v w=.meet a b ha hb at view
        rw [view] at h
        rw [ih a ha,ih b hb]
        exact (h.2 x).symm
      | join a b ha hb =>
        change v w=.join a b ha hb at view
        rw [view] at h
        rw [ih a ha,ih b hb]
        exact (h.2 x).symm
  · intro q
    have get (i:Fin (n+m)) : D.raw i.val={decode i} := by
      rw [Tape.raw]
      have h:D.view i.val=.input (decode i):=raw i.val i.isLt
      rw [h]
    cases q with
    | inl p => exact ⟨_,by simpa [decode] using get (Fin.castAdd m p)⟩
    | inr l => exact ⟨_,by simpa [decode] using get (Fin.natAdd n l)⟩
end PEqualNP.Outside.L_meta_17681.Generation
