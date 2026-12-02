import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds
abbrev V (n m : ℕ) := Fin n ⊕ Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Flags {n m : ℕ} (E : Finset (Edge n m)) := {e : Edge n m // e∈E}

def rel {n m} (E : Finset (Edge n m)) : V n m → V n m → Prop
  | .inl p,.inr l => (p,l)∈E
  | .inr l,.inl p => (p,l)∈E
  | _,_ => False
instance {n m} (E : Finset (Edge n m)) (p q : V n m) : Decidable (rel E p q) := by
  cases p <;> cases q <;> unfold rel <;> infer_instance
def squareFree {n m} (E : Finset (Edge n m)) :=
  ∀a b : Fin n, ∀c d : Fin m, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)
def neighborhood {n m} (E : Finset (Edge n m)) (v : V n m) := Finset.univ.filter (rel E v)
theorem flipRel {n m} {E : Finset (Edge n m)} (a b : V n m) : rel E a b ↔ rel E b a := by
  cases a <;> cases b <;> rfl
theorem noLoop {n m} (E : Finset (Edge n m)) (a : V n m) : ¬rel E a a := by
  cases a <;> simp [rel]
theorem codegree {n m} {E : Finset (Edge n m)} (sq : squareFree E)
    (a b : V n m) (ab : a≠b) : (neighborhood E a ∩ neighborhood E b).card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨ac,bc⟩:=Finset.mem_inter.mp hc
  obtain ⟨ad,bd⟩:=Finset.mem_inter.mp hd
  have h₁:=(Finset.mem_filter.mp ac).2
  have h₂:=(Finset.mem_filter.mp ad).2
  have h₃:=(Finset.mem_filter.mp bc).2
  have h₄:=(Finset.mem_filter.mp bd).2
  by_contra cd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [rel, ne_eq, Sum.inl.injEq,Sum.inr.injEq, not_false_eq_true]
  · exact sq _ _ _ _ ab cd ⟨h₁,h₂,h₃,h₄⟩
  · exact sq _ _ _ _ cd ab ⟨h₁,h₃,h₂,h₄⟩

def leftEnd {n m} (e : Edge n m) : V n m := .inl e.1
def rightEnd {n m} (e : Edge n m) : V n m := .inr e.2
def flag {n m} (e : Edge n m) (q : V n m) := decide (q=leftEnd e ∨ q=rightEnd e)
def pick {n m} : V n m →Bool | .inl _=>true | .inr _=>false
def key {n m} (b:Bool) (e:Edge n m) := if b then leftEnd e else rightEnd e
def value {n m} (b:Bool) (e:Edge n m) := if b then rightEnd e else leftEnd e
theorem recover {n m} (b:Bool) (e f:Edge n m) (hk:key b e=key b f) (hv:value b e=value b f) : e=f := by
  cases b <;> apply Prod.ext <;> simp_all [key,value,leftEnd,rightEnd]
theorem own {n m} {E : Finset (Edge n m)} {c j : V n m} {e : Edge n m}
    (cj : rel E c j) (ce : flag e c=true) (je : flag e j=true) :
    key (pick c) e=c ∧ value (pick c) e=j := by
  have ne : c≠j := fun h=>noLoop E j (h ▸ cj)
  simp only [flag,decide_eq_true_eq] at ce je
  rcases ce with rfl|rfl <;> rcases je with rfl|rfl <;> simp_all [pick,key,value,leftEnd,rightEnd]

theorem narrow {n m} {E : Finset (Edge n m)} (sq : squareFree E) (A B : Finset (V n m))
    (ok : ∀a∈A,∀b∈B,rel E a b) : A.card≤1 ∨ B.card≤1 := by
  by_cases small : A.card≤1
  · exact Or.inl small
  obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
  right
  apply (Finset.card_le_card (t:=neighborhood E a ∩ neighborhood E b) _).trans (codegree sq a b ab)
  intro x hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok a ha x hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok b hb x hx⟩⟩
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
theorem firstRead (D : Tape α) (x : α→Bool) (k : ℕ) (quiet : ∀j,D.Meet j → j<k → D.eval x j=false) :
    ∀w,w<k → D.eval x w=true → ∃j∈D.raw w,x j=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro wk hit
    rw [raw]
    cases h:D.view w with
    | zero => rw [eval,h] at hit; contradiction
    | input q => exact ⟨q,by simp,by simpa only [eval,h] using hit⟩
    | meet a b ha hb => exact (by have z:=quiet w ⟨a,b,ha,hb,h⟩ wk; simp_all : False).elim
    | join a b ha hb =>
      rw [eval,h,Bool.or_eq_true] at hit
      rcases hit with x|y
      · obtain ⟨j,hj,t⟩:=ih a ha (lt_trans ha wk) x
        exact ⟨j,Finset.mem_union_left _ hj,t⟩
      · obtain ⟨j,hj,t⟩:=ih b hb (lt_trans hb wk) y
        exact ⟨j,Finset.mem_union_right _ hj,t⟩
theorem fires (D : Tape α) (x:α→Bool) (w:ℕ) : ∀q∈D.raw w, x q=true → D.eval x w=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [raw,eval]
    cases h:D.view w with
    | zero => simp
    | input q => simp
    | meet a b ha hb => simp
    | join a b ha hb =>
      intro q hq hqv
      rcases Finset.mem_union.mp hq with l|r
      · exact Bool.or_eq_true.mpr (Or.inl (ih a ha q l hqv))
      · exact Bool.or_eq_true.mpr (Or.inr (ih b hb q r hqv))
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

def decode {n m:ℕ} (i:Fin(n+m)) : V n m := Fin.addCases Sum.inl Sum.inr i
def word {n m:ℕ} (x:V n m→Bool) := List.ofFn (fun j:Fin(n+m)=>x (decode j))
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
  | .zero => ∀x,physical C x w=false
  | .input q => ∀x,physical C x w=x q
  | .meet a b _ _ => w∈ports (n+m) C false ∧ ∀x,physical C x w=(physical C x a && physical C x b)
  | .join a b _ _ => w∈ports (n+m) C true ∧ ∀x,physical C x w=(physical C x a || physical C x b)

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
      simpa only [word,List.length_ofFn,eqw,hab,List.map_cons,List.map_nil,g,physical] using step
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
    have get (i:Fin(n+m)) : D.raw i.val={decode i} := by
      rw [Tape.raw]
      have h:D.view i.val=.input (decode i):=raw i.val i.isLt
      rw [h]
    cases q with
    | inl p => exact ⟨_,by simpa [decode] using get (Fin.castAdd m p)⟩
    | inr l => exact ⟨_,by simpa [decode] using get (Fin.natAdd n l)⟩
end PEqualNP.Outside.L_meta_17681.Generation
