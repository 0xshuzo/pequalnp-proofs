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

end Signature18948
namespace Signature18948
open PEqualNP.CircuitLowerBounds PlaneOrdered
variable {α β : Type}

def AtWire (gs : List Gate) (P : α→List Bool) (N : β→List Bool) :=
  ∃ (pre : List Gate) (g : Gate) (post : List Gate), gs=pre++g::post ∧ g.op=.and ∧
    (∃n,value g (wf pre (N n))=true) ∧
    ∀i, ¬ Covers g (fun p=> wf pre (P p)) (fun n=>wf pre (N n)) i

theorem findGate (gs : List Gate) (P : α→List Bool) (N : β→List Bool)
    (h : ¬ Clear gs P N) : AtWire gs P N := by
  classical
  induction gs generalizing P N with
  | nil => exact (h True.intro).elim
  | cons g gs ih =>
    by_cases gate : g.op=.and → (∃n,value g (N n)=true) → ∃i,Covers g P N i
    · have tail : ¬Clear gs (fun p=>next g (P p)) (fun n=>next g (N n)) :=
        fun q=>h ⟨gate,q⟩
      obtain ⟨pre,t,post,eq,op,hot,imp⟩:=ih _ _ tail
      exact ⟨g::pre,t,post,by simp [eq],op,hot,imp⟩
    · push_neg at gate
      obtain ⟨op,hot,imp⟩:=gate
      exact ⟨[],g,gs,rfl,op,hot,imp⟩

theorem splitWire (g : Gate) (P : α→List Bool) (N : β→List Bool)
    (op : g.op=.and) (len : g.inputs.length≤2)
    (one : ∃i,(∀p,(P p).getD i false=true) ∧ (∀n,(N n).getD i false=true))
    (hot : ∃n,value g (N n)=true) (imp : ∀i,¬Covers g P N i) :
    ∃a b, g.inputs=[a,b] ∧ a≠b ∧
      (∃n,(N n).getD a false=true ∧ (N n).getD b false=true) ∧
      (∃n,(N n).getD a false=true ∧ (N n).getD b false=false) ∧
      (∃n,(N n).getD a false=false ∧ (N n).getD b false=true) := by
  classical
  cases hs : g.inputs with
  | nil =>
    obtain ⟨i,p,n⟩:=one
    exact (imp i ⟨fun j _=>p j,fun j=>by simp [value,op,hs,GateOp.eval,n j]⟩).elim
  | cons a rest =>
    cases ht : rest with
    | nil =>
      have same (x : List Bool) : value g x=x.getD a false := by simp [value,op,hs,ht,GateOp.eval]
      exact (imp a ⟨fun _ h=>by rwa [←same],fun _=>same _⟩).elim
    | cons b tail =>
      have eq : tail=[] := by
        have h:=len
        simp [hs,ht] at h
        exact List.length_eq_zero_iff.mp (by omega)
      have ins : g.inputs=[a,b] := by simp [hs,ht,eq]
      have ev (x : List Bool) : value g x=(x.getD a false && x.getD b false) := by
        simp [value,op,ins,GateOp.eval]
      obtain ⟨n,hn⟩:=hot
      rw [ev] at hn
      have both := Bool.and_eq_true_iff.mp hn
      have onlyA : ∃j,(N j).getD a false=true ∧ (N j).getD b false=false := by
        by_contra no
        apply imp a
        refine ⟨fun j h=>by rw [ev] at h; exact (Bool.and_eq_true_iff.mp h).1,?_⟩
        intro j
        rw [ev]
        cases ha : (N j).getD a false <;> cases hb : (N j).getD b false <;> try rfl
        exact (no ⟨j,ha,hb⟩).elim
      have onlyB : ∃j,(N j).getD a false=false ∧ (N j).getD b false=true := by
        by_contra no
        apply imp b
        refine ⟨fun j h=>by rw [ev] at h; exact (Bool.and_eq_true_iff.mp h).2,?_⟩
        intro j
        rw [ev]
        cases ha : (N j).getD a false <;> cases hb : (N j).getD b false <;> try rfl
        exact (no ⟨j,ha,hb⟩).elim
      refine ⟨a,b,ins,?_,⟨n,both⟩,onlyA,onlyB⟩
      rintro rfl
      obtain ⟨j,ha,hb⟩:=onlyA
      simp_all
end Signature18948
