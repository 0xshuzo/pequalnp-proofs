import PEqualNP.Defs

namespace Research9755.EdBits
abbrev W := BitVec 8
abbrev M := BitVec 2
def bank (s : M) : List W :=
  match s.toNat with
  | 0 => [0,15,240,255]
  | 1 => [0,5,10,15,80,85,95,160,170,175,240,245,250,255]
  | 2 => [0,3,12,15,48,51,63,192,204,207,240,243,252,255]
  | _ => [0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,19,21,31,32,34,35,42,47,48,49,50,51,53,55,58,59,63,64,68,69,76,79,80,81,83,84,85,87,92,93,95,112,115,117,119,127,128,136,138,140,143,160,162,163,168,170,171,172,174,175,176,179,186,187,191,192,196,197,200,202,204,205,206,207,208,213,220,221,223,224,234,236,238,239,240,241,242,243,244,245,247,248,250,251,252,253,254,255]

def merge (s t : M) : Bool := s &&& t != 0 ||
  (bank s).all (fun x => (bank t).all (fun y =>
    (bank (s ||| t)).contains (x &&& y) && (bank (s ||| t)).contains (x ||| y)))
def inv (s : M) : Bool := (bank s).all fun x => (bank s).contains (~~~x)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem allMerge : ∀s t : M, merge s t=true := by decide +kernel
set_option maxRecDepth 12000 in
theorem allInv : ∀s : M, inv s=true := by decide +kernel

inductive Tree : M → W → Prop where
| context (x : W) (ok : x ∈ ([0,15,240,255] : List W)) : Tree 0 x
| first : Tree 1 170
| second : Tree 2 204
| neg {s x} (term : Tree s x) : Tree s (~~~x)
| conj {s t x y} (a : Tree s x) (b : Tree t y) (disj : s &&& t=0) :
    Tree (s ||| t) (x &&& y)
| disj {s t x y} (a : Tree s x) (b : Tree t y) (clean : s &&& t=0) :
    Tree (s ||| t) (x ||| y)

theorem member {s x} (h : Tree s x) : x∈bank s := by
  induction h with
  | context x h => exact h
  | first => decide
  | second => decide
  | neg h ih =>
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (allInv _) _ ih)
  | conj a b hd ia ib =>
    rename_i s t x y
    have h := allMerge s t
    simp only [merge,hd,bne_self_eq_false,Bool.false_or,List.all_eq_true] at h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (h x ia y ib)).1
  | disj a b hd ia ib =>
    rename_i s t x y
    have h := allMerge s t
    simp only [merge,hd,bne_self_eq_false,Bool.false_or,List.all_eq_true] at h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (h x ia y ib)).2

end Research9755.EdBits
namespace Research9755.CarrierGlue
variable {W J : Type} [DecidableEq J] [DecidableEq W]
def Good (T : Finset J → W → Prop) (S : Finset W) : Prop :=
 ∃ marks : W → Finset J, (∀ f∈S,T (marks f) f) ∧
 ∀ f∈S, ∀ g∈S, f≠g → Disjoint (marks f) (marks g)
theorem glue (T : Finset J → W → Prop) (U P : Finset W) (f : W)
 (sep : Disjoint (U.erase f) P)
 (rule : ∀ marks : W → Finset J, (∀ q∈P,T (marks q) q) →
     (∀ a∈P,∀ b∈P,a≠b → Disjoint (marks a) (marks b)) →
     ∃ m : Finset J, m ⊆ P.biUnion marks ∧ T m f)
 (old : Good T (U.erase f ∪ P)) : Good T U := by
 classical
 obtain ⟨lab,proof,dis⟩ := old
 have right (q : W) (h : q∈P) : q∈U.erase f ∪ P := Finset.mem_union_right _ h
 have left (q : W) (h : q∈U) (n : q≠f) : q∈U.erase f ∪ P :=
   Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨n,h⟩)
 obtain ⟨mark,sub,term⟩ := rule lab (fun a h=>proof _ (right a h))
    (fun a h b k n=>dis _ (right a h) _ (right b k) n)
 let newMark := Function.update lab f mark
 have center : newMark f=mark := by simp [newMark]
 have oldMark {q : W} (n : q≠f) : newMark q=lab q := by simp [newMark,n]
 refine ⟨newMark,?_,?_⟩
 · intro q qw
   by_cases n : q=f
   · subst q; simpa only [center] using term
   · rw [oldMark n]; exact proof _ (left q qw n)
 · have cross {q : W} (qw : q∈U) (n : q≠f) : Disjoint mark (lab q) := by
     apply Finset.disjoint_left.mpr
     intro x inM inQ
     obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp (sub inM)
     have ne : p≠q := by
       rintro rfl
       exact Finset.disjoint_left.mp sep (Finset.mem_erase.mpr ⟨n,qw⟩) hp
     exact Finset.disjoint_left.mp (dis _ (right p hp) _ (left q qw n) ne) hx inQ
   intro a ha b hb ab
   by_cases af : a=f
   · subst a; rw [center,oldMark (Ne.symm ab)]; exact cross hb (Ne.symm ab)
   by_cases bf : b=f
   · subst b; rw [oldMark af,center]; exact (cross ha af).symm
   rw [oldMark af,oldMark bf]
   exact dis _ (left a ha af) _ (left b hb bf) ab
end Research9755.CarrierGlue

namespace Research9755.TightPair
abbrev X := Fin 8 → Bool
abbrev Ctrl := Fin 2 → Bool
abbrev Input := X × Ctrl
abbrev W := Input → Bool
def raw (i : Fin 2) : W := fun x => x.2 i
def ctxt (f : W) := ∀ z : X,∀ t : Ctrl, f (z,t)=f (z,fun _ => false)
def base (f : W) := (∃i,f=raw i) ∨ ctxt f
abbrev KMap := Fin 10 → Sum (Fin 2) (Fin 8)
variable (kind : KMap)
def pins (a : Input) (i : Fin 10) : Bool :=
  match kind i with
  | .inl j => a.2 j
  | .inr j => a.1 j
def graph (x : Fin 10 → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
def wanted (a : Input) := graph (pins kind a)
variable (witness : Fin 5 → X)
variable (differs : ∀ i j : Fin 5,i≠j → ∃ t : Ctrl,wanted kind (witness i,t)≠wanted kind (witness j,t))
variable (depends : ∀i : Fin 2, ∃ z : X,∃ t : Ctrl,
  wanted kind (z,t) ≠ wanted kind (z,Function.update t i (!t i)))
def Agrees (S : Finset W) (a b : Input) := ∀ f∈S,f a=f b
def Determines (S T : Finset W) := ∀ a b,Agrees S a b → Agrees T a b
include witness differs depends in
theorem supportEight (S : Finset W) (ok : ∀ f∈S,base f)
    (determines : ∀ a b,Agrees S a b → wanted kind a=wanted kind b) : 5≤S.card := by
  classical
  have need (i : Fin 2) : raw i∈S := by
    by_contra miss
    obtain ⟨k,t,ne⟩ := depends i
    apply ne
    apply determines
    intro f hf
    rcases ok f hf with ⟨j,rfl⟩|ct
    · have hj : j≠i := by rintro rfl; exact miss hf
      simp [raw,Function.update_of_ne hj]
    · exact (ct _ _).trans (ct _ _).symm
  let U : Finset W := Finset.univ.image raw
  have injRaw : Function.Injective raw := by
    intro a b eq
    have h := congrFun eq ((fun _ => false), (fun j => decide (j=a)))
    have q : b=a := by simpa [raw] using h.symm
    exact q.symm
  have four : U.card=2 := by simp [U,Finset.card_image_of_injective _ injRaw]
  have sub : U⊆S := by
    intro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact need i
  let R := S \ U
  have allC (f : R) : ctxt f.val := by
    have h := Finset.mem_sdiff.mp f.property
    rcases ok _ h.1 with ⟨j,eq⟩|ct
    · exact (h.2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq.symm⟩)).elim
    · exact ct
  let code (i : Fin 5) (f : R) := f.val (witness i,fun _ => false)
  have inj : Function.Injective code := by
    intro i j eq
    by_contra neq
    obtain ⟨t,n⟩ := differs i j neq
    apply n
    apply determines
    intro f hf
    by_cases u : f∈U
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp u
      rfl
    · let w : R := ⟨f,Finset.mem_sdiff.mpr ⟨hf,u⟩⟩
      exact ((allC w) _ _).trans ((congrFun eq w).trans ((allC w) _ _).symm)
  have h := Fintype.card_le_of_injective code inj
  simp at h
  have cu : R.card=S.card-U.card := Finset.card_sdiff_of_subset sub
  by_contra! small
  have bound : R.card≤2 := by omega
  have cases' : R.card=0 ∨ R.card=1 ∨ R.card=2 := by omega
  rcases cases' with p|p|p <;> simp [p] at h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def z : W := fun _ => false
def starting : List W := List.ofFn (fun i : Fin 10 => fun x => pins kind x i)
def result (w : List W) (g : Gate) : W :=
  fun x => g.op.eval (g.inputs.map (fun i => (w.getD i z) x))
def next (w : List W) (g : Gate) := w++[result w g]
def run (w : List W) (gs : List Gate) := gs.foldl next w
noncomputable def cost (w : List W) (gs : List Gate) : Nat := by
  classical
  exact match gs with
  | [] => 0
  | g::tail => (if ctxt (result w g) then 0 else 1) + cost (next w g) tail

def prior (w : List W) (f : W) := base f ∨ f∈w

noncomputable def inputs (w : List W) (g : Gate) : Finset W := by
  classical
  exact (g.inputs.map fun i => w.getD i z).toFinset
variable (Good : Finset W → Prop)
variable (stepGood : ∀ (w : List W) (g : Gate) (U : Finset W),
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) → g.inputs.length≤2 → result w g ∈ U → ¬ctxt (result w g) →
  Disjoint (U.erase (result w g)) (inputs w g) → (inputs w g).card=2 →
  Good (U.erase (result w g) ∪ inputs w g) → Good U)
include Good stepGood in
theorem compress (T : Finset W) (w : List W) (gs : List Gate)
    (ops : ∀g∈gs,g.op=.and ∨ g.op=.or ∨ g.op=.not) (small : ∀ g∈gs, g.inputs.length≤2) (ok : ∀ f∈T, prior (run w gs) f) :
    ∃ S : Finset W, (∀ f∈S, prior w f) ∧ S.card≤T.card+cost w gs ∧ Determines S T ∧ (S.card=T.card+cost w gs → Good S → Good T) := by
  classical
  induction gs generalizing w T with
  | nil => exact ⟨T,ok,by simp [cost],(fun _ _ h => h),fun _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U,avail,count,determ,tightU⟩:=ih T (next w g) (fun a h => ops a (by simp [h])) (fun a h => small a (by simp [h])) ok
    let f := result w g
    have unpack (c : W) (m : c∈U) : prior w c ∨ c=f := by
      rcases avail c m with basec|seen
      · exact Or.inl (Or.inl basec)
      · rcases List.mem_append.mp seen with sw|sg
        · exact Or.inl (Or.inr sw)
        · exact Or.inr (by simpa [f] using sg)
    by_cases cc : ctxt f
    · refine ⟨U,?_,?_,determ,?_⟩
      · intro c m
        rcases unpack c m with h|rfl
        · exact h
        · exact Or.inl (Or.inr cc)
      · simpa [cost,f,cc] using count
      · intro eq h
        apply tightU _ h
        simpa [cost,f,cc] using eq
    by_cases inside : f∈U
    · let ps := (g.inputs.map fun i => w.getD i z).toFinset
      let S := U.erase f ∪ ps
      have b : ps.card≤2 := (List.toFinset_card_le _).trans (by simpa using small g (by simp))
      have a : ∀ s∈S, prior w s := by
        intro s h
        rcases Finset.mem_union.mp h with er|pa
        · obtain ⟨ne,mem⟩:=Finset.mem_erase.mp er
          exact (unpack s mem).resolve_right ne
        · obtain ⟨i,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp pa)
          by_cases lt : i<w.length
          · exact Or.inr (by simpa [List.getD_eq_getElem?_getD,lt] using List.getElem_mem lt)
          · left; right
            simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt lt),z,ctxt]
      refine ⟨S,a,?_,?_,?_⟩
      · have sz:=Finset.card_union_le (U.erase f) ps
        have er:=Finset.card_erase_of_mem inside
        have pos:=Finset.card_pos.mpr ⟨f,inside⟩
        change (U.erase f ∪ ps).card ≤ T.card+cost w (g::gs)
        simp only [cost,show ¬ctxt (result w g) from cc,if_false]
        omega
      · intro x y ag
        apply determ x y
        intro s h
        by_cases eq : s=f
        · subst s
          apply congrArg g.op.eval
          apply List.map_congr_left
          intro i hi
          exact ag (w.getD i z) (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
        · exact ag s (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,h⟩))
      · intro eq hs
        have pos:=Finset.card_pos.mpr ⟨f,inside⟩
        have er:=Finset.card_erase_of_mem inside
        have union:=Finset.card_union_le (U.erase f) ps
        have balance := Finset.card_union_add_card_inter (U.erase f) ps
        change (U.erase f ∪ ps).card=T.card+cost w (g::gs) at eq
        simp only [cost,show ¬ctxt (result w g) from cc,if_false] at eq
        have noOverlap : ((U.erase f) ∩ ps).card=0 := by omega
        have disj : Disjoint (U.erase f) ps :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp noOverlap)
        have twoP : ps.card=2 := by omega
        exact tightU (by omega) (stepGood w g U (ops _ (by simp)) (small _ (by simp)) inside cc disj twoP hs)
    · refine ⟨U,?_,?_,determ,?_⟩
      · intro c h
        exact (unpack c h).resolve_right (fun eq => inside (eq ▸ h))
      · simp only [cost,show ¬ctxt (result w g) from cc,if_false]
        omega
      · intro eq _
        simp only [cost,show ¬ctxt (result w g) from cc,if_false] at eq
        omega

def read (w : List W) (x : Input) := w.map (fun f => f x)
theorem read_at (w : List W) (x : Input) (i : Nat) :
    (read w x).getD i false = (w.getD i z) x := by
  induction w generalizing i with
  | nil => simp [read,List.getD_eq_getElem?_getD,z]
  | cons a w ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem read_next (w : List W) (x : Input) (g : Gate) :
    read (next w g) x=read w x++[g.op.eval (g.inputs.map fun i => (read w x).getD i false)] := by
  simp only [read,next,List.map_append,List.map_cons,List.map_nil]
  apply congrArg (fun a : List Bool => (w.map (fun f => f x))++a)
  apply congrArg (fun b : Bool => [b])
  apply congrArg g.op.eval
  exact List.map_congr_left (fun i _ => (read_at w x i).symm)
theorem read_run (w : List W) (x : Input) (gs : List Gate) :
    read (run w gs) x = gs.foldl (fun a g=>a++[g.op.eval (g.inputs.map fun i=>a.getD i false)]) (read w x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change read (run (next w g) gs) x=_
    rw [ih,read_next]; rfl
theorem base_start : ∀ f∈starting kind,base f := by
  intro f h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  cases e : kind i with
  | inl j =>
    left
    refine ⟨j,?_⟩
    funext x
    simp [pins,e,raw]
  | inr j =>
    right
    intro w t
    simp [pins,e]

include witness differs depends Good stepGood in
theorem physicalCost (C : Circuit) (leg : FanInTwo C)
    (exactly : ∀ x : Fin 10→Bool, C.eval (List.ofFn x)=graph x)
    (baseGood : ∀ S : Finset W, (∀f∈S,base f) → Good S)
    (fails : ¬Good {wanted kind}) :
    5 ≤ cost (starting kind) C.gates := by
  classical
  let w:=run (starting kind) C.gates
  have eq : w.getD C.output z=wanted kind := by
    funext x
    rw [←read_at]
    change (read (run (starting kind) C.gates) x).getD C.output false=_
    rw [read_run]
    have h : read (starting kind) x=List.ofFn (pins kind x) := by simp [read,starting,List.map_ofFn]
    rw [h]
    exact exactly (pins kind x)
  have member : prior w (wanted kind) := by
    rw [←eq]
    by_cases lt : C.output<w.length
    · exact Or.inr (by simpa [List.getD_eq_getElem?_getD,lt] using List.getElem_mem lt)
    · left; right
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt lt),z,ctxt]
  obtain ⟨S,sb,sz,det,tight⟩:=compress Good stepGood {wanted kind} (starting kind) C.gates
    (fun g hg => (leg g hg).1) (fun g hg => (leg g hg).2) (by simpa using member)
  have floor:=supportEight kind witness differs depends S (fun f hf => (sb f hf).elim id (base_start kind f))
    (fun a b h => det a b h (wanted kind) (by simp))
  have bg := baseGood S (fun f hf => (sb f hf).elim id (base_start kind f))
  by_contra! bad
  apply fails
  apply tight _ bg
  simp at sz ⊢
  omega


inductive Linear : Finset (Fin 2) → W → Prop where
 | context (f : W) (indep : ctxt f) : Linear ∅ f
 | input (i : Fin 2) : Linear {i} (raw i)
 | flip {s f} (a : Linear s f) : Linear s (fun x => !(f x))
 | prod {s t f g} (a : Linear s f) (b : Linear t g) (sep : Disjoint s t) :
     Linear (s∪t) (fun x => f x && g x)
 | join {s t f g} (a : Linear s f) (b : Linear t g) (sep : Disjoint s t) :
     Linear (s∪t) (fun x => f x || g x)

open Research9755.CarrierGlue
theorem linearBase (S : Finset W) (given : ∀f∈S,base f) : Research9755.CarrierGlue.Good Linear S := by
 classical
 let lab (f : W) := Finset.univ.filter (fun i : Fin 2 => raw i = f)
 have inj : Function.Injective raw := by
   intro a b eq
   have h := congrFun eq ((fun _ => false), (fun j => decide (j=a)))
   have q : b=a := by simpa [raw] using h.symm
   exact q.symm
 have nct (i : Fin 2) : ¬ ctxt (raw i) := by
   intro h
   have v := h (fun _ => false) (fun _ => true)
   simp [raw] at v
 refine ⟨lab,?_,?_⟩
 · intro f hf
   rcases given _ hf with ⟨i,rfl⟩|co
   · have eq : lab (raw i)={i} := by ext j; simp [lab,inj.eq_iff]
     rw [eq]; exact Linear.input i
   · have eq : lab f=∅ := by
       ext j
       constructor
       · intro hj
         have hjf := (Finset.mem_filter.mp hj).2
         exact (nct j (hjf.symm ▸ co)).elim
       · intro hj
         exact (Finset.notMem_empty _ hj).elim
     rw [eq]; exact Linear.context _ co
 · intro a _ b _ n
   apply Finset.disjoint_left.mpr
   intro x ha hb
   exact n ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem linearStep (w : List W) (g : Gate) (U : Finset W)
 (leg : g.op=.and ∨ g.op=.or ∨ g.op=.not) (len : g.inputs.length≤2)
 (_ : result w g∈U) (_ : ¬ctxt (result w g))
 (sep : Disjoint (U.erase (result w g)) (inputs w g)) (cnt : (inputs w g).card=2) :
 Research9755.CarrierGlue.Good Linear (U.erase (result w g) ∪ inputs w g) →
 Research9755.CarrierGlue.Good Linear U := by
 classical
 apply Research9755.CarrierGlue.glue Linear U (inputs w g) (result w g) sep
 intro lab terms apart
 have shape : ∃ i j : Nat,g.inputs=[i,j] := by
   cases eq : g.inputs with
   | nil => simp [inputs,eq] at cnt
   | cons i tail =>
     cases tail with
     | nil => simp [inputs,eq] at cnt
     | cons j tail =>
       cases tail with
       | nil => exact ⟨i,j,rfl⟩
       | cons a tail => simp [eq] at len
 obtain ⟨i,j,eq⟩ := shape
 let a := w.getD i z
 let b := w.getD j z
 have pa : a∈inputs w g := by simp [inputs,eq,a]
 have pb : b∈inputs w g := by simp [inputs,eq,b]
 have ne : a≠b := by
   intro same
   have pair : inputs w g = {a,b} := by simp [inputs,eq,a,b]
   have e : inputs w g={b} := by rw [pair,same]; simp
   simp [e] at cnt
 have ma : lab a ⊆ (inputs w g).biUnion lab := fun x hx => Finset.mem_biUnion.mpr ⟨a,pa,hx⟩
 have mb : lab b ⊆ (inputs w g).biUnion lab := fun x hx => Finset.mem_biUnion.mpr ⟨b,pb,hx⟩
 have dj:=apart a pa b pb ne
 rcases leg with op|op|op
 · refine ⟨lab a∪lab b,Finset.union_subset ma mb,?_⟩
   have ev : result w g = fun x => a x && b x := by
     funext x
     simp [result,eq,op,GateOp.eval,a,b]
   rw [ev]
   exact Linear.prod (terms a pa) (terms b pb) dj
 · refine ⟨lab a∪lab b,Finset.union_subset ma mb,?_⟩
   have ev : result w g = fun x => a x || b x := by
     funext x
     simp [result,eq,op,GateOp.eval,a,b]
   rw [ev]
   exact Linear.join (terms a pa) (terms b pb) dj
 · refine ⟨lab a,ma,?_⟩
   have ev : result w g = fun x => !(a x) := by
     funext x
     simp [result,eq,op,GateOp.eval,a]
   rw [ev]
   exact Linear.flip (terms a pa)

include witness differs depends in
theorem physicalFive (C : Circuit) (h : FanInTwo C) (rep : ∀x,C.eval (List.ofFn x)=graph x)
 (mixed : ∀ s,¬Linear s (wanted kind)) : 5≤cost (starting kind) C.gates := by
 apply physicalCost kind witness differs depends (Research9755.CarrierGlue.Good Linear) linearStep C h rep linearBase
 rintro ⟨l,t,_⟩
 exact mixed _ (t _ (by simp))
def maps : Fin 14 → Fin 10 → Nat := ![![8, 0, 1, 2, 9, 3, 4, 5, 6, 7], ![8, 0, 1, 2, 3, 9, 4, 5, 6, 7], ![0, 8, 9, 1, 2, 3, 4, 5, 6, 7], ![0, 8, 1, 2, 3, 4, 9, 5, 6, 7], ![0, 1, 8, 9, 2, 3, 4, 5, 6, 7], ![0, 1, 8, 2, 3, 4, 5, 9, 6, 7], ![0, 1, 2, 8, 9, 3, 4, 5, 6, 7], ![0, 1, 2, 8, 3, 4, 5, 6, 9, 7], ![0, 1, 2, 3, 8, 4, 5, 6, 7, 9], ![0, 1, 2, 3, 4, 8, 5, 9, 6, 7], ![0, 1, 2, 3, 4, 8, 5, 6, 9, 7], ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7], ![0, 1, 2, 3, 4, 5, 8, 6, 7, 9], ![0, 1, 2, 3, 4, 5, 6, 8, 7, 9]]
def wits : Fin 14 → Fin 5 → Nat := ![![0, 8, 4, 12, 3], ![0, 8, 32, 40, 3], ![0, 16, 2, 18, 5], ![0, 2, 64, 66, 6], ![0, 2, 4, 6, 5], ![0, 2, 16, 18, 9], ![0, 4, 1, 5, 6], ![0, 4, 16, 20, 6], ![0, 1, 32, 33, 6], ![0, 1, 4, 5, 6], ![0, 1, 8, 9, 6], ![0, 2, 8, 10, 6], ![0, 2, 16, 18, 6], ![0, 4, 16, 20, 6]]


def cuts (e : Fin 14) (i : Fin 10) : Sum (Fin 2) (Fin 8) :=
 let j := maps e i
 if h : j<8 then .inr ⟨j,h⟩ else .inl ⟨(j-8)%2,Nat.mod_lt _ (by decide)⟩
def fiber (e : Fin 14) (j : Fin 5) : X := fun k=>(wits e j).testBit k.val
def point (e : Fin 14) (i : Fin 8) : Input :=
 (fiber e (if i.val.testBit 2 then 3 else 0),fun k=>i.val.testBit k.val)
def mark (s : Finset (Fin 2)) : BitVec 2 :=
 (if 0∈s then 1 else 0) ||| (if 1∈s then 2 else 0)
theorem markUnion : ∀ s t : Finset (Fin 2), mark (s∪t)=mark s ||| mark t := by decide +kernel
theorem markSep : ∀ s t : Finset (Fin 2),Disjoint s t → mark s &&& mark t=0 := by decide +kernel
def contextWord (a b : Bool) : BitVec 8 :=
 (if a then 15 else 0) ||| (if b then 240 else 0)
theorem contextBits : ∀ a b : Bool, ∀ i : Fin 8, (contextWord a b).getLsbD i.val =
 (if i.val.testBit 2 then b else a) := by decide +kernel
theorem contextForm (a b : Bool) : EdBits.Tree 0 (contextWord a b) := by
 apply EdBits.Tree.context
 cases a <;> cases b <;> decide
theorem plot (e : Fin 14) {s : Finset (Fin 2)} {f : W} (term : Linear s f) :
 ∃ w : BitVec 8,EdBits.Tree (mark s) w ∧ ∀ i : Fin 8, f (point e i)=w.getLsbD i.val := by
 induction term with
 | context f co =>
   let a:=f (fiber e 0,fun _=>false)
   let b:=f (fiber e 3,fun _=>false)
   refine ⟨contextWord a b,?_,?_⟩
   · exact contextForm a b
   · intro i
     rw [contextBits]
     by_cases h : i.val.testBit 2
     · simpa [point,h,b] using co (fiber e 3) (fun k=>i.val.testBit k.val)
     · simpa [point,h,a] using co (fiber e 0) (fun k=>i.val.testBit k.val)
 | input j =>
   fin_cases j
   · refine ⟨170,EdBits.Tree.first,?_⟩
     intro i; change i.val.testBit _ = _; fin_cases i <;> decide
   · refine ⟨204,EdBits.Tree.second,?_⟩
     intro i; change i.val.testBit _ = _; fin_cases i <;> decide
 | flip _ ih =>
   obtain ⟨w,h,r⟩:=ih
   refine ⟨~~~w,EdBits.Tree.neg h,?_⟩
   intro i
   simp [r i,BitVec.getLsbD_not,i.isLt]
 | prod _ _ dis ia ib =>
   obtain ⟨a,h,wa⟩:=ia
   obtain ⟨b,j,wb⟩:=ib
   refine ⟨a &&& b,?_,?_⟩
   · rw [markUnion];exact EdBits.Tree.conj h j (markSep _ _ dis)
   · intro i; simp [wa i,wb i,BitVec.getLsbD_and]
 | join _ _ dis ia ib =>
   obtain ⟨a,h,wa⟩:=ia
   obtain ⟨b,j,wb⟩:=ib
   refine ⟨a ||| b,?_,?_⟩
   · rw [markUnion];exact EdBits.Tree.disj h j (markSep _ _ dis)
   · intro i; simp [wa i,wb i,BitVec.getLsbD_or]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem wantedBits : ∀ e : Fin 14, ∀ i : Fin 8,
 wanted (cuts e) (point e i)=(232 : BitVec 8).getLsbD i.val := by decide +kernel
theorem noLinear (e : Fin 14) (s : Finset (Fin 2)) : ¬ Linear s (wanted (cuts e)) := by
 intro h
 obtain ⟨w,t,rep⟩:=plot e h
 have eq : w=(232 : BitVec 8) := BitVec.eq_of_getLsbD_eq fun i hi =>
   (rep ⟨i,hi⟩).symm.trans (wantedBits e ⟨i,hi⟩)
 rw [eq] at t
 exact (by decide +kernel : ∀ m : BitVec 2,(232 : BitVec 8)∉EdBits.bank m) _ (EdBits.member t)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
theorem different : ∀ e : Fin 14, ∀ i j : Fin 5,i≠j → ∃ t : Ctrl,
 wanted (cuts e) (fiber e i,t) ≠ wanted (cuts e) (fiber e j,t) := by decide +kernel
theorem essential (e : Fin 14) (i : Fin 2) : ∃ x : X, ∃ t : Ctrl,
 wanted (cuts e) (x,t) ≠ wanted (cuts e) (x,Function.update t i (!t i)) := by
 refine ⟨fun _=>false,fun _=>true,?_⟩
 have all : ∀ e : Fin 14, ∀ i : Fin 2,
  wanted (cuts e) ((fun _=>false),(fun _=>true)) ≠
   wanted (cuts e) ((fun _=>false),Function.update (fun _=>true) i false) := by decide +kernel
 exact all e i

theorem allEdges (e : Fin 14) (C : Circuit) (h : FanInTwo C)
 (rep : ∀x,C.eval (List.ofFn x)=graph x) : 5≤cost (starting (cuts e)) C.gates :=
 physicalFive (cuts e) (fiber e) (different e) (essential e) C h rep (noLinear e)
end Research9755.TightPair
