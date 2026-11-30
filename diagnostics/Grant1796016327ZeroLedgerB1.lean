import PEqualNP.Outside.L_meta_9752
namespace FaceLedger
open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_9752.Engine
inductive Form
  | fixed (b : Bool) | wire (i : Nat) | flip (i : Nat) | two (mode : Bool) (i j : Nat)
def view (g : Gate) : Form :=
  match g.op,g.inputs with
  | .and,[] => .fixed true
  | .or,[] => .fixed false
  | .not,[] => .fixed true
  | .not,i::_ => .flip i
  | .and,[i] | .or,[i] => .wire i
  | .and,i::j::_ => .two false i j
  | .or,i::j::_ => .two true i j
  | _,_ => .fixed false
def ok (g : Gate) := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length≤2
def get {R} (w : List (Wire R)) (i : Nat) := w.getD i (fun _ => false)
def val {R} (f : Form) (w : List (Wire R)) : Wire R :=
  match f with
  | .fixed b => fun _ => b
  | .wire i => get w i
  | .flip i => inv (get w i)
  | .two mode i j => combine mode (get w i) (get w j)
def binW : Form → Nat | .two _ _ _ => 1 | _ => 0
def free {R} (f : Form) (ws : List (Wire R)) : Prop :=
  match f with
  | .two mode i j => Constant (get ws i) ∨ Constant (get ws j) ∨ Constant (val (.two mode i j) ws)
  | _ => False
noncomputable def credit {R} (f : Form) (ws : List (Wire R)) : Nat := by
  classical exact if free f ws then 1 else 0
def evals {R} (w : List (Wire R)) (r : R) := w.map (fun v => v r)
theorem get_eval {R} (w : List (Wire R)) (i : Nat) (r : R) :
    get w i r = (evals w r).getD i false := by
  simp only [get,evals,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl
theorem view_eval {R} (g : Gate) (hg : ok g) (w : List (Wire R)) (r : R) :
    val (view g) w r = g.op.eval (g.inputs.map (fun i => (evals w r).getD i false)) := by
  rcases g with ⟨op,l⟩
  obtain ⟨h,len⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at h
  change l.length ≤ 2 at len
  rcases h with rfl|rfl|rfl <;> cases l with
  | nil => rfl
  | cons i rest =>
    cases rest with
    | nil => simp [view,val,GateOp.eval,inv,get_eval]
    | cons j tail =>
      cases tail with
      | nil => simp [view,val,GateOp.eval,inv,combine,get_eval]
      | cons a tail => simp at len
def walk {R} : List Gate → List (Wire R) → List (Wire R)
  | [],w => w
  | g::gs,w => walk gs (w++[val (view g) w])
def bins (gs : List Gate) := (gs.map (fun g => binW (view g))).sum
noncomputable def saved {R} : List Gate → List (Wire R) → Nat
  | [],_ => 0
  | g::gs,w => credit (view g) w + saved gs (w++[val (view g) w])
theorem walk_eval {R} (gs : List Gate) (leg : ∀ g ∈ gs,ok g) (w : List (Wire R)) (r : R) :
    evals (walk gs w) r = ((⟨gs,0⟩ : Circuit).wires (evals w r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [walk,ih (fun z hz => leg z (by simp [hz]))]
    simp only [Circuit.wires,List.foldl_cons,evals,List.map_append,List.map_cons,List.map_nil]
    rw [view_eval g (leg g (by simp))] <;> rfl
theorem get_av {R} {w bank : List (Wire R)} (h : supply true bank w) (i : Nat) :
    Available true bank (get w i) := by
  by_cases b : i < w.length
  · have mem : get w i ∈ w := by
      simp only [get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,Option.getD_some]
      exact List.getElem_mem b
    exact h _ mem
  · right; left
    refine ⟨false,?_⟩
    simp [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt b)]
theorem one {R} {roots bank w : List (Wire R)} {p} (hr : Reach true roots p bank)
    (hw : supply true bank w) (f : Form) :
    ∃ q next, Reach true roots q next ∧ supply true next (w++[val f w]) ∧
      q+credit f w ≤ p+binW f := by
  classical
  have joinmem {next} (vv : Available true next (val f w))
      (rest : ∀ v, Available true bank v → Available true next v) :
      supply true next (w++[val f w]) := by
    intro v hv
    rcases List.mem_append.mp hv with a|a
    · exact rest _ (hw _ a)
    · exact (List.mem_singleton.mp a).symm ▸ vv
  cases f with
  | fixed b => exact ⟨_,_,hr,joinmem (Or.inr (Or.inl ⟨b,rfl⟩)) (fun _ h=>h),by simp [credit,free,binW]⟩
  | wire i => exact ⟨_,_,hr,joinmem (get_av hw i) (fun _ h=>h),by simp [credit,free,binW]⟩
  | flip i => exact ⟨_,_,hr,joinmem (avail_inv rfl (get_av hw i)) (fun _ h=>h),by simp [credit,free,binW]⟩
  | two mode i j =>
    by_cases h : free (.two mode i j) w
    · have ava : Available true bank (val (.two mode i j) w) := by
        rcases h with x|x|x
        · exact from_constant mode (Or.inl x) (get_av hw i) (get_av hw j)
        · exact from_constant mode (Or.inr x) (get_av hw i) (get_av hw j)
        · exact Or.inr (Or.inl x)
      exact ⟨_,_,hr,joinmem ava (fun _ a=>a),by simp [credit,h,binW]⟩
    · refine ⟨_,_,Reach.two mode hr (get_av hw i) (get_av hw j),?_,by simp [credit,h,binW]⟩
      exact joinmem (Or.inl (by simp [val])) (fun _ a => available_cons _ a)
theorem compile {R} (gs : List Gate) {w bank roots : List (Wire R)} {p}
    (hr : Reach true roots p bank) (hw : supply true bank w) :
    ∃ q next, Reach true roots q next ∧ supply true next (walk gs w) ∧
      q+saved gs w ≤ p+bins gs := by
  induction gs generalizing p bank w with
  | nil => exact ⟨p,bank,hr,hw,by simp [bins,saved]⟩
  | cons g gs ih =>
    obtain ⟨l,m,hl,hm,price⟩ := one hr hw (view g)
    obtain ⟨q,next,hr',hs',paid⟩ := ih hl hm
    refine ⟨q,next,hr',hs',?_⟩
    simp only [bins,List.map_cons,List.sum_cons,saved] at paid ⊢
    omega
theorem account (gs : List Gate) (out : Nat) (roots : List Sig) (raw : List (Wire Row))
    (T : Sig) (L : Nat) (lo : Lower true roots T L)
    (hs : supply true (roots.map observe) raw) (actual : get (walk gs raw) out = observe T) :
    L+saved gs raw ≤ bins gs := by
  obtain ⟨p,next,hr,sup,bill⟩ := compile gs (Reach.start (roots:=roots.map observe)) hs
  have e := get_av sup out
  rw [actual] at e
  have paid := lo p next hr e
  omega
end FaceLedger
