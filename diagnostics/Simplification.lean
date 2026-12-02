import PEqualNP.Defs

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


end PlaneOrdered
namespace Signature18948
open PEqualNP.CircuitLowerBounds
open PlaneOrdered
variable {α β : Type}

def value (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map fun i => x.getD i false)
def next (g : Gate) (x : List Bool) := x ++ [value g x]
def More (x y : List Bool) := x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true
def good (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

def Covers (g : Gate) (P : α→List Bool) (N : β→List Bool) (i : ℕ) :=
  (∀ p, value g (P p)=true → (P p).getD i false=true) ∧
  ∀ n, value g (N n)=(N n).getD i false

def Clear : List Gate → (α→List Bool) → (β→List Bool) → Prop
  | [],_,_ => True
  | g::gs,P,N =>
    (g.op=.and → (∃ n, value g (N n)=true) → ∃ i, Covers g P N i) ∧
      Clear gs (fun p=>next g (P p)) (fun n=>next g (N n))

def Cold : List Gate → (β→List Bool) → Prop
  | [],_ => True
  | g::gs,N =>
    (g.op=.and → ∀ n, value g (N n)=false) ∧ Cold gs (fun n=>next g (N n))

theorem snocMore {x y : List Bool} (h : More x y) {a b : Bool} (v : a=true → b=true) :
    More (x++[a]) (y++[b]) := by
  obtain ⟨hl,hh⟩:=h
  refine ⟨by simp [hl],?_⟩
  intro i
  rcases Nat.lt_trichotomy i x.length with le|eq|gt
  · rw [getD_snoc_lt _ _ _ le,getD_snoc_lt _ _ _ (by omega)]
    exact hh i
  · subst i
    rw [getD_snoc_eq,hl,getD_snoc_eq]
    exact v
  · rw [getD_snoc_gt _ _ _ gt]
    simp

theorem reprogram (gs : List Gate) (legal : ∀g∈gs,good g) (P Q : α→List Bool) (N : β→List Bool)
    (pq : ∀p, More (P p) (Q p)) (clean : Clear gs P N) :
    ∃ ds : List Gate, ds.length=gs.length ∧ (∀g∈ds,good g) ∧ Cold ds N ∧
      (∀n, wf ds (N n)=wf gs (N n)) ∧ ∀p, More (wf gs (P p)) (wf ds (Q p)) := by
  classical
  induction gs generalizing P Q N with
  | nil =>
    exact ⟨[],rfl,by simp,True.intro,fun _=>rfl,pq⟩
  | cons g gs ih =>
    obtain ⟨localOk,rest⟩:=clean
    have hg:=legal g (by simp)
    have hrest := fun (t : Gate) (ht : t∈gs)=>legal t (by simp [ht])
    have choose : ∃ t : Gate, good t ∧ (t.op=.and → ∀n,value t (N n)=false) ∧
        (∀n,next t (N n)=next g (N n)) ∧ ∀p, More (next g (P p)) (next t (Q p)) := by
      by_cases hot : g.op=.and ∧ ∃ n,value g (N n)=true
      · obtain ⟨i,yes,no⟩:=localOk hot.1 hot.2
        let t : Gate := ⟨.or,[i]⟩
        have eval (x : List Bool) : value t x=x.getD i false := by simp [t,value,GateOp.eval]
        refine ⟨t,by simp [t,good],by simp [t],?_,?_⟩
        · intro n
          simp only [next,eval,no n]
        · intro p
          apply snocMore (pq p)
          rw [eval]
          exact fun hv=>(pq p).2 i (yes p hv)
      · refine ⟨g,hg,?_,fun _=>rfl,?_⟩
        · intro op n
          apply Bool.eq_false_iff.mpr
          exact fun hv=>hot ⟨op,n,hv⟩
        · intro p
          exact snocMore (pq p) (eval_mono g.op hg.1 g.inputs _ _ (pq p).2)
    obtain ⟨t,ht,tcold,tn,tp⟩:=choose
    have eqN : (fun n=>next t (N n))=(fun n=>next g (N n)) := funext tn
    obtain ⟨ds,sz,dl,dc,dn,dp⟩:=ih hrest (fun p=>next g (P p)) (fun p=>next t (Q p))
        (fun n=>next g (N n)) tp rest
    refine ⟨t::ds,by simp [sz],?_,⟨tcold,by rw [eqN]; exact dc⟩,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|u
      · exact ht
      · exact dl _ u
    · intro n
      change wf ds (next t (N n))=wf gs (next g (N n))
      rw [tn n]
      exact dn n
    · exact dp

theorem restores (gs : List Gate) (legal : ∀g∈gs,good g) (P : α→List Bool) (N : β→List Bool)
    (clear : Clear gs P N) :
    ∃ ds : List Gate, ds.length=gs.length ∧ (∀g∈ds,good g) ∧ Cold ds N ∧
      (∀n, wf ds (N n)=wf gs (N n)) ∧ ∀p, More (wf gs (P p)) (wf ds (P p)) :=
  reprogram gs legal P P N (fun _=>⟨rfl,fun _ h=>h⟩) clear

end Signature18948
