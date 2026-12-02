import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18950
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

end PlaneOrdered
namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
theorem isInd {z : Board} : independent z ↔ ¬hit z := by
  constructor
  · rintro h ⟨p,hp,l,hl,ed⟩
    exact h p hp l hl ed
  · intro h p hp l hl ed
    exact h ⟨p,hp,l,hl,ed⟩
theorem tapMono {C : Circuit} (hc : Monotone2 C) (i : Nat) {z w : Board} (h : z ≤ w) :
    tap C i z=true → tap C i w=true := by
  apply PlaneOrdered.cmono (⟨C.gates,i⟩ : Circuit) hc 26
  intro j
  by_cases hj : j.val<13
  · simp only [vec,hj,if_true,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.1 hx
  · simp only [vec,hj,if_false,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.2 hx
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
def exactPair (C : Circuit) (i j : Nat) := ∀ z, (tap C i z=true ∧ tap C j z=true) ↔ hit z
def dirty (C : Circuit) (i : Nat) := ∃ z, independent z ∧ tap C i z=true
def splitAt (C : Circuit) (i j : Nat) := ∃ z, Maximal independent z ∧ tap C i z=true ∧ tap C j z=false
theorem pair_exact {C : Circuit} {i j} (hc : Monotone2 C) :
    (positives C i j ∧ negatives C i j) ↔ exactPair C i j := by
  constructor
  · rintro ⟨hp,hn⟩ z
    constructor
    · rintro ⟨hi,hj⟩
      by_contra he
      obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) (isInd.mpr he)
      have a := tapMono hc i hw hi
      have b := tapMono hc j hw hj
      rcases hn w hm with h | h <;> simp_all
    · rintro ⟨p,hp',l,hl',e⟩
      have hz : (({p},{l}) : Board) ≤ z := ⟨Finset.singleton_subset_iff.mpr hp', Finset.singleton_subset_iff.mpr hl'⟩
      exact ⟨tapMono hc i hz (hp p l e).1,tapMono hc j hz (hp p l e).2⟩
  · intro e
    constructor
    · intro p l h
      exact (e _).mpr ⟨p,by simp,l,by simp,h⟩
    · intro z hm
      cases a : tap C i z
      · exact Or.inl rfl
      · right
        cases b : tap C j z
        · rfl
        · exact (isInd.mp hm.1 ((e z).mp ⟨a,b⟩)).elim
theorem split_dirty {C : Circuit} {i j} (hc : Monotone2 C) (ex : exactPair C i j) :
    splitAt C i j ↔ dirty C i := by
  constructor
  · rintro ⟨z,hz,h,_⟩
    exact ⟨z,hz.1,h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) hz
    have a := tapMono hc i hw h
    refine ⟨w,hm,a,?_⟩
    cases b : tap C j w
    · rfl
    · exact (isInd.mp hm.1 ((ex w).mp ⟨a,b⟩)).elim
theorem upperFace {C : Circuit} {i j : Nat} (ex : exactPair C i j) (hc : Monotone2 C)
    {z : Board} (hz : Maximal independent z) (hi : tap C i z=true) {w : Board} (hw : z ≤ w) :
    tap C j w=true ↔ z ≠ w := by
  have ai := tapMono hc i hw hi
  constructor
  · intro aj heq
    subst w
    exact isInd.mp hz.1 ((ex z).mp ⟨hi,aj⟩)
  · intro h
    suffices how : hit w from ((ex w).mpr how).2
    by_contra hn
    exact h (le_antisymm hw (hz.2 (isInd.mpr hn) hw))
theorem tapInRange {C : Circuit} {i : Nat} {z : Board} (h : tap C i z=true) : i<26+C.size := by
  by_contra! he
  have le : (C.wires (List.ofFn (vec z))).length ≤ i := by
    change (PlaneOrdered.wf C.gates (List.ofFn (vec z))).length ≤ i
    rw [PlaneOrdered.wf_len,List.length_ofFn]
    exact he
  have bad := List.getD_eq_default (C.wires (List.ofFn (vec z))) false le
  unfold tap at h
  rw [bad] at h
  contradiction
end Plane
namespace Control
open Plane PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I := Plane.Inc
instance (p l : V) : Decidable (I p l) := by unfold I Plane.Inc; infer_instance
abbrev Prog := List (Bool × Nat × Nat)
abbrev Dnf := Finset (Finset (Fin 26))
def gate (q:Bool×Nat×Nat):Gate := ⟨if q.1 then .and else .or,[q.2.1,q.2.2]⟩
def circ (P:Prog):Circuit := ⟨P.map gate,25+P.length⟩
def sat (x:Fin 26→Bool) (d:Dnf) : Bool := decide (∃s∈d,∀i∈s,x i=true)
def times (a b:Dnf) : Dnf := a.biUnion (fun p=>b.image (fun q=>p∪q))
theorem timesSat (x:Fin 26→Bool) (a b:Dnf) : sat x (times a b)= (sat x a && sat x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨s,h,hs⟩
    obtain ⟨p,pa,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,qb,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨p,pa,fun i hi=>hs i (Finset.mem_union_left _ hi)⟩,⟨q,qb,fun i hi=>hs i (Finset.mem_union_right _ hi)⟩⟩
  · rintro ⟨⟨p,pa,pX⟩,⟨q,qb,qX⟩⟩
    refine ⟨p∪q, Finset.mem_biUnion.mpr ⟨p,pa,Finset.mem_image.mpr ⟨q,qb,rfl⟩⟩,?_⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (pX i) (qX i)
theorem unionSat (x:Fin 26→Bool) (a b:Dnf) : sat x (a∪b)=(sat x a || sat x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,Bool.or_eq_true,Finset.mem_union]
  aesop
def atom : List Dnf := List.ofFn (fun i:Fin 26 => {{i}})
def step (w:List Dnf) (q:Bool×Nat×Nat) : List Dnf := w ++ [if q.1 then times (w.getD q.2.1 ∅) (w.getD q.2.2 ∅) else (w.getD q.2.1 ∅)∪(w.getD q.2.2 ∅)]
def readD (P:Prog) (k:Nat) := (P.foldl step atom).getD k ∅
theorem fetch (x:Fin 26→Bool) (w:List Dnf) (i:Nat) : (w.map (sat x)).getD i false=sat x (w.getD i ∅) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? with
  | none=>simp [sat]
  | some d=>rfl
theorem sound (x:Fin 26→Bool) (P:Prog) (k:Nat) : ((circ P).wires (List.ofFn x)).getD k false=sat x (readD P k) := by
  let st (w:List Bool) (g:Gate) := w++[g.op.eval (g.inputs.map (fun j=>w.getD j false))]
  have one (q:Bool×Nat×Nat) (w:List Dnf) : (step w q).map (sat x)=st (w.map (sat x)) (gate q) := by
    rcases q with ⟨b,i,j⟩
    cases b <;> simp [step,st,gate,GateOp.eval,timesSat,unionSat] <;> cases hi : w[i]? <;> cases hj : w[j]? <;> simp [hi,hj,sat]
  have many (qs:Prog) (w:List Dnf) : (qs.foldl step w).map (sat x)=(qs.map gate).foldl st (w.map (sat x)) := by
    induction qs generalizing w with
    | nil=>rfl
    | cons a as ih=>simp only [List.foldl_cons,List.map_cons,ih,one]
  have inp : atom.map (sat x)=List.ofFn x := by
    apply List.ext_getElem <;> simp [atom,sat]
  change ((P.map gate).foldl st (List.ofFn x)).getD k false = _
  rw [←inp,←many,fetch]
  rfl
def terms (drop:V→V→Bool) : Dnf := Finset.univ.biUnion fun p:V =>
  ((Finset.univ:Finset V).filter (fun l=>I p l ∧ drop p l=false)).image fun (l:V)=>({Fin.castAdd 13 p,Fin.natAdd 13 l} : Finset (Fin 26))
theorem termsSat (x:Fin 26→Bool) (drop:V→V→Bool): sat x (terms drop)=decide (∃ p l:V,
    I p l ∧ drop p l=false ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,terms,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,
    Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨s,⟨p,l,⟨ed,hd⟩,rfl⟩,h⟩
    exact ⟨p,l,ed,hd,h _ (Finset.mem_insert_self _ _),h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨p,l,ed,hd,hp,hl⟩
    refine ⟨{Fin.castAdd 13 p,Fin.natAdd 13 l},⟨p,l,⟨ed,hd⟩,rfl⟩,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hp
    · rcases Finset.mem_singleton.mp hi with rfl
      exact hl
theorem physical (P:Prog):Monotone2 (circ P) := by
  intro g hg
  obtain ⟨⟨b,i,j⟩,_,rfl⟩ := List.mem_map.mp hg
  cases b <;> simp [gate]

set_option maxHeartbeats 0
set_option maxRecDepth 20000
def full : Dnf := terms (fun _ _=>false)
theorem fullSat (z : Board) : sat (vec z) full=true ↔ hit z := by
  have P (p : V) : vec z (Fin.castAdd 13 p)=decide (p∈z.1) := by
    have t : ∀p : V,(Fin.castAdd 13 p).val<13 ∧ Fin.ofNat 13 (Fin.castAdd 13 p).val=p := by decide +kernel
    simp only [vec,(t p).1,if_true,(t p).2]
  have L (l : V) : vec z (Fin.natAdd 13 l)=decide (l∈z.2) := by
    have t : ∀l : V,¬(Fin.natAdd 13 l).val<13 ∧ Fin.ofNat 13 (Fin.natAdd 13 l).val=l := by decide +kernel
    simp only [vec,(t l).1,if_false,(t l).2]
  simp only [full,termsSat,decide_eq_true_eq,P,L,hit,true_and]
  constructor
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨p,hp,l,hl,ed⟩
  · rintro ⟨p,hp,l,hl,ed⟩
    exact ⟨p,l,ed,hp,hl⟩
def subs (F D : Dnf) := ∀a∈F,∃b∈D,b⊆a
instance (F D : Dnf) : Decidable (subs F D) := by unfold subs;infer_instance
def guard (A F : Dnf) (M : Finset (Fin 26)) := ∀a∈A,∃b∈F,b⊆a∪M
instance (A F : Dnf) (M : Finset (Fin 26)) : Decidable (guard A F M) := by unfold guard;infer_instance
theorem soundSub (F D : Dnf) (valid : subs F D) (x : Fin 26→Bool) (hot : sat x F=true) : sat x D=true := by
  obtain ⟨a,ha,all⟩:=of_decide_eq_true hot
  obtain ⟨b,hb,sub⟩:=valid a ha
  exact decide_eq_true ⟨b,hb,fun i hi=>all i (sub hi)⟩
theorem properProg (P : Prog) (a b : Nat) (A : Dnf) (M : Finset (Fin 26)) (eqA : readD P a=A)
    (eqB : readD P b=full∪{M}) (cover : subs full A) (safe : guard A full M) : exactPair (circ P) a b := by
  intro z
  have physicalRead (k) : tap (circ P) k z=sat (vec z) (readD P k) := sound _ _ _
  rw [physicalRead a,physicalRead b,eqA,eqB,unionSat,Bool.or_eq_true,←fullSat]
  constructor
  · rintro ⟨ha,hf|hm⟩
    · exact hf
    change decide (∃t∈A,∀i∈t,vec z i=true)=true at ha
    obtain ⟨a,mem,all⟩:=of_decide_eq_true ha
    have single : ∀ i∈M,vec z i=true := by
      simpa only [sat,decide_eq_true_eq,Finset.mem_singleton,exists_eq_left] using hm
    obtain ⟨w,hw,sub⟩:=safe a mem
    apply decide_eq_true
    refine ⟨w,hw,?_⟩
    intro v hv
    exact (Finset.mem_union.mp (sub hv)).elim (all v) (single v)
  · intro h
    exact ⟨soundSub _ _ cover _ h,Or.inl h⟩
def cert (A F : List (Finset (Fin 26))) (M : Finset (Fin 26)) : Bool :=
  (F.all fun f=>A.any fun a=>decide (a⊆f)) && (A.all fun a=>F.any fun f=>decide (f⊆a∪M))
theorem cert_ok (A F : List (Finset (Fin 26))) (M : Finset (Fin 26)) (ok : cert A F M=true) :
    subs F.toFinset A.toFinset ∧ guard A.toFinset F.toFinset M := by
  change (_ && _)=true at ok
  obtain ⟨left,right⟩:=(by simpa only [Bool.and_eq_true] using ok : _ ∧ _)
  constructor
  · intro f hf
    have any:=List.all_eq_true.mp left f (List.mem_toFinset.mp hf)
    obtain ⟨a,ha,yes⟩:=List.any_eq_true.mp any
    exact ⟨a,List.mem_toFinset.mpr ha,of_decide_eq_true yes⟩
  · intro a ha
    have any:=List.all_eq_true.mp right a (List.mem_toFinset.mp ha)
    obtain ⟨f,hf,yes⟩:=List.any_eq_true.mp any
    exact ⟨f,List.mem_toFinset.mpr hf,of_decide_eq_true yes⟩
def fTerms : List (Finset (Fin 26)) := [{0,13},{0,14},{0,16},{0,22},{1,13},{1,15},{1,21},{1,25},{2,14},{2,20},{2,24},{2,25},{3,13},{3,19},{3,23},{3,24},{4,18},{4,22},{4,23},{4,25},{5,17},{5,21},{5,22},{5,24},{6,16},{6,20},{6,21},{6,23},{7,15},{7,19},{7,20},{7,22},{8,14},{8,18},{8,19},{8,21},{9,13},{9,17},{9,18},{9,20},{10,16},{10,17},{10,19},{10,25},{11,15},{11,16},{11,18},{11,24},{12,14},{12,15},{12,17},{12,23}]
theorem fTerms_eq : fTerms.toFinset=full := by decide +kernel
def P37 : Prog := [(false,13,14),(false,16,26),(false,22,27),(false,15,21),(false,25,29),(false,19,23),(false,24,31),(false,17,18),(false,20,33),(false,28,30),(false,32,35),(false,34,36),(true,0,28),(false,13,30),(true,1,39),(false,24,25),(false,20,41),(false,14,42),(true,2,43),(false,13,32),(true,3,45),(false,18,25),(false,22,47),(false,23,48),(true,4,49),(false,17,24),(false,21,51),(false,22,52),(true,5,53),(false,16,20),(false,21,55),(false,23,56),(true,6,57),(false,19,20),(false,22,59),(false,15,60),(true,7,61),(false,18,19),(false,21,63),(false,14,64),(true,8,65),(false,13,34),(true,9,67),(false,16,17),(false,19,69),(false,25,70),(true,10,71),(false,16,24),(false,18,73),(false,15,74),(true,11,75),(false,17,23),(false,14,77),(false,15,78),(true,12,79),(false,38,40),(false,44,81),(false,46,82),(false,50,83),(false,54,84),(false,58,85),(false,62,86),(false,66,87),(false,68,88),(false,72,89),(false,76,90),(false,80,91),(true,0,1),(true,3,93),(true,9,94),(false,92,95)]
def A37 : Dnf := {{13},{14},{15},{16},{17},{18},{19},{20},{21},{22},{23},{24},{25}}
def M37 : Finset (Fin 26) := {0,1,3,9}
def aTerms37 : List (Finset (Fin 26)) := [{13},{14},{15},{16},{17},{18},{19},{20},{21},{22},{23},{24},{25}]
theorem aTerms37_eq : aTerms37.toFinset=A37 := by decide +kernel
theorem c37 : subs full A37 ∧ guard A37 full M37 := by
  rw [←fTerms_eq,←aTerms37_eq]
  exact cert_ok _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem joint37 : exactPair (circ P37) 37 96 := properProg P37 _ _ A37 M37 (by decide +kernel) (by decide +kernel) c37.1 c37.2
theorem strict37 : (circ P37).size=71 ∧ Monotone2 (circ P37) ∧ positives (circ P37) 37 96 ∧ negatives (circ P37) 37 96 ∧ splitAt (circ P37) 37 96 ∧ splitAt (circ P37) 96 37 := by
  have m:=physical P37
  have j:=joint37
  have p:=(pair_exact m).mpr j
  have flip : exactPair (circ P37) 96 37 := fun z=>and_comm.trans (j z)
  have a : dirty (circ P37) 37 := ⟨(∅,{0}),by simp [independent],by decide +kernel⟩
  have b : dirty (circ P37) 96 := ⟨(Finset.univ,∅),by simp [independent],by decide +kernel⟩
  exact ⟨rfl,m,p.1,p.2,(split_dirty m j).mpr a,(split_dirty m flip).mpr b⟩
def P41 : Prog := [(false,1,2),(false,3,26),(false,4,27),(false,5,28),(false,6,29),(false,7,30),(false,8,31),(false,9,32),(false,10,33),(false,11,34),(false,12,35),(false,13,14),(false,16,37),(false,22,38),(true,0,39),(false,36,40),(false,21,25),(false,13,42),(false,15,43),(true,1,44),(false,24,25),(false,20,46),(false,14,47),(true,2,48),(false,19,24),(false,13,50),(false,23,51),(true,3,52),(false,18,25),(false,22,54),(false,23,55),(true,4,56),(false,17,24),(false,21,58),(false,22,59),(true,5,60),(false,16,20),(false,21,62),(false,23,63),(true,6,64),(false,19,20),(false,22,66),(false,15,67),(true,7,68),(false,18,19),(false,21,70),(false,14,71),(true,8,72),(false,17,18),(false,20,74),(false,13,75),(true,9,76),(false,16,17),(false,19,78),(false,25,79),(true,10,80),(false,16,24),(false,18,82),(false,15,83),(true,11,84),(false,17,23),(false,14,86),(false,15,87),(true,12,88),(false,40,45),(false,49,90),(false,53,91),(false,57,92),(false,61,93),(false,65,94),(false,69,95),(false,73,96),(false,77,97),(false,81,98),(false,85,99),(false,89,100),(true,15,17),(true,18,102),(true,19,103),(true,20,104),(false,101,105)]
def A41 : Dnf := {{1},{2},{3},{4},{5},{6},{7},{8},{9},{10},{11},{12},{0,13},{0,14},{0,16},{0,22}}
def M41 : Finset (Fin 26) := {15,17,18,19,20}
def aTerms41 : List (Finset (Fin 26)) := [{1},{2},{3},{4},{5},{6},{7},{8},{9},{10},{11},{12},{0,13},{0,14},{0,16},{0,22}]
theorem aTerms41_eq : aTerms41.toFinset=A41 := by decide +kernel
theorem c41 : subs full A41 ∧ guard A41 full M41 := by
  rw [←fTerms_eq,←aTerms41_eq]
  exact cert_ok _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem joint41 : exactPair (circ P41) 41 106 := properProg P41 _ _ A41 M41 (by decide +kernel) (by decide +kernel) c41.1 c41.2
theorem strict41 : (circ P41).size=81 ∧ Monotone2 (circ P41) ∧ positives (circ P41) 41 106 ∧ negatives (circ P41) 41 106 ∧ splitAt (circ P41) 41 106 ∧ splitAt (circ P41) 106 41 := by
  have m:=physical P41
  have j:=joint41
  have p:=(pair_exact m).mpr j
  have flip : exactPair (circ P41) 106 41 := fun z=>and_comm.trans (j z)
  have a : dirty (circ P41) 41 := ⟨({1},∅),by simp [independent],by decide +kernel⟩
  have b : dirty (circ P41) 106 := ⟨(∅,Finset.univ),by simp [independent],by decide +kernel⟩
  exact ⟨rfl,m,p.1,p.2,(split_dirty m j).mpr a,(split_dirty m flip).mpr b⟩

def on (S : Finset (Fin 26)) (i : Fin 26) := decide (i∈S)
theorem nonClause41 : ¬∃S : Finset (Fin 26),∀ U : Finset (Fin 26),
    ((circ P41).wires (List.ofFn (on U))).getD 41 false=true ↔ (S∩U).Nonempty := by
  rintro ⟨S,eq⟩
  obtain ⟨i,hi⟩:=(eq {0,13}).mp (by decide +kernel)
  obtain ⟨mem,which⟩:=Finset.mem_inter.mp hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at which
  rcases which with rfl|rfl
  · have h:=(eq {0}).mpr ⟨0,Finset.mem_inter.mpr ⟨mem,by simp⟩⟩
    have n : ((circ P41).wires (List.ofFn (on {0}))).getD 41 false=false := by decide +kernel
    rw [n] at h
    contradiction
  · have h:=(eq {13}).mpr ⟨13,Finset.mem_inter.mpr ⟨mem,by simp⟩⟩
    have n : ((circ P41).wires (List.ofFn (on {13}))).getD 41 false=false := by decide +kernel
    rw [n] at h
    contradiction
end Control
end PEqualNP.Outside.L_meta_18950
