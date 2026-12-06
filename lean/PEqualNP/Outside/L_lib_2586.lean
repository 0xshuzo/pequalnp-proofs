import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2586_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def pinList (C : Circuit) := C.gates.flatMap (fun g => g.inputs) ++ [C.output]

def shared (N : Nat) (C : Circuit) :=
  (Finset.range C.size).filter (fun j => 2 ≤ (pinList C).count (N+j))

def excess (N : Nat) (C : Circuit) :=
  ∑ j ∈ Finset.range C.size, ((pinList C).count (N+j) - 1)

def marks (N : Nat) (C : Circuit) (a : Nat) :=
  C.gates.foldl (fun (w : List Bool) g =>
    w ++ [decide (w.length - N ∉ shared N C) &&
         g.inputs.any (fun u => w.getD u false)])
    (List.ofFn (fun u : Fin N => decide (u.val=a)))

def owners (N : Nat) (C : Circuit) (a : Nat) :=
  (shared N C).filter (fun j =>
    (gateAt C j).inputs.any (fun u => (marks N C a).getD u false))

def op : Bool → Bool → Bool → Bool
  | true, a, b => a && b
  | false, a, b => a || b

theorem op_mono (k a b c d : Bool) (ha : a≤c) (hb : b≤d) :
    op k a b≤op k c d := by
  revert k a b c d
  decide +kernel

inductive Expr
  | raw (a : Nat)
  | cut (a : Nat)
  | bin (k : Bool) (l r : Expr)

def Expr.cost (r s : Nat → Nat) : Expr → Nat
  | .raw a => r a
  | .cut a => s a
  | .bin _ l t => l.cost r s + t.cost r s

def Expr.eval (r s : Nat → Bool) : Expr → Bool
  | .raw a => r a
  | .cut a => s a
  | .bin k l t => op k (l.eval r s) (t.eval r s)

def Expr.raws : Expr → List Nat
  | .raw a => [a]
  | .cut _ => []
  | .bin _ l r => l.raws ++ r.raws

def Expr.cuts : Expr → List Nat
  | .raw _ => []
  | .cut a => [a]
  | .bin _ l r => l.cuts ++ r.cuts

def occ (a : Nat) (T : Expr) := T.cost (fun w => if w=a then 1 else 0) (fun _ => 0)
def mass (T : Expr) := T.cost (fun _ => 0) (fun _ => 1)

theorem occ_bin (a : Nat) (k : Bool) (l r : Expr) : occ a (.bin k l r)=occ a l+occ a r := rfl
theorem mass_bin (k : Bool) (l r : Expr) : mass (.bin k l r)=mass l+mass r := rfl

theorem occ_count (a : Nat) (T : Expr) : occ a T=T.raws.count a := by
  induction T with
  | raw v => by_cases h : v=a <;> simp [occ,Expr.cost,Expr.raws,h,eq_comm]
  | cut v => rfl
  | bin k l r hl hr => rw [occ_bin,hl,hr]; simp [Expr.raws]

theorem mass_count (T : Expr) : mass T=T.cuts.length := by
  induction T with
  | raw _ => rfl
  | cut _ => rfl
  | bin k l r hl hr => rw [mass_bin,hl,hr]; simp [Expr.cuts]

theorem occ_pos (a : Nat) (T : Expr) : 0 < occ a T ↔ a ∈ T.raws := by
  rw [occ_count,List.count_pos_iff]

theorem eval_mono (T : Expr) (r r' s s' : Nat → Bool)
    (hr : ∀ a ∈ T.raws, r a ≤ r' a) (hs : ∀ a ∈ T.cuts, s a ≤ s' a) :
    T.eval r s ≤ T.eval r' s' := by
  induction T with
  | raw a => exact hr a (by simp [Expr.raws])
  | cut a => exact hs a (by simp [Expr.cuts])
  | bin k l t hl ht =>
    apply op_mono
    · exact hl (fun a ha => hr a (List.mem_append_left _ ha))
        (fun a ha => hs a (List.mem_append_left _ ha))
    · exact ht (fun a ha => hr a (List.mem_append_right _ ha))
        (fun a ha => hs a (List.mem_append_right _ ha))

theorem eval_same (T : Expr) (r r' s s' : Nat → Bool)
    (hr : ∀ a ∈ T.raws, r a = r' a) (hs : ∀ a ∈ T.cuts, s a = s' a) :
    T.eval r s = T.eval r' s' :=
  le_antisymm
    (eval_mono _ _ _ _ _ (fun a ha => (hr a ha).le) (fun a ha => (hs a ha).le))
    (eval_mono _ _ _ _ _ (fun a ha => (hr a ha).ge) (fun a ha => (hs a ha).ge))

abbrev Profile := (Nat → Bool) → Bool

def hit (a w : Nat) : Bool := decide (w=a)
def base (T : Expr) : Profile := T.eval (fun _ => false)
def response (T : Expr) (a : Nat) : Profile := T.eval (hit a)
def live (T : Expr) : Bool := base T (fun _ => true)
def always : Profile := fun _ => true
def never : Profile := fun _ => false
def mix (k : Bool) (p q : Profile) : Profile := fun v => op k (p v) (q v)

theorem base_bin (k : Bool) (l r : Expr) : base (.bin k l r)=mix k (base l) (base r) := rfl
theorem response_bin (k : Bool) (l r : Expr) (a : Nat) :
    response (.bin k l r) a=mix k (response l a) (response r a) := rfl
theorem live_bin (k : Bool) (l r : Expr) : live (.bin k l r)=op k (live l) (live r) := rfl

theorem no_occ (T : Expr) (a : Nat) (h : occ a T=0) :
    response T a=base T := by
  funext s
  apply eval_same
  · intro w hw
    have hn : w≠a := by
      intro he
      exact (Nat.ne_of_gt ((occ_pos a T).mpr (he ▸ hw))) h
    simp [hit,hn]
  · intro _ _
    rfl

theorem dead (T : Expr) (h : live T=false) : base T=never := by
  funext s
  have he := eval_mono T (fun _ => false) (fun _ => false) s (fun _ => true)
    (fun _ _ => le_rfl) (fun _ _ => by simp)
  change base T s ≤ live T at he
  rw [h] at he
  exact le_antisymm he (by simp [never])

theorem one_branch (a : Nat) (l r : Expr) (h : occ a l+occ a r≤1) :
    (occ a l≤1 ∧ response r a=base r) ∨ (occ a r≤1 ∧ response l a=base l) := by
  by_cases he : occ a r=0
  · exact Or.inl ⟨by omega,no_occ r a he⟩
  · exact Or.inr ⟨by omega,no_occ l a (by omega)⟩

theorem or_one_left (p : Profile) : mix false always p=always := by
  funext s; simp [mix,op,always]
theorem or_one_right (p : Profile) : mix false p always=always := by
  funext s; simp [mix,op,always]
theorem and_one_left (p : Profile) : mix true always p=p := by
  funext s; simp [mix,op,always]
theorem and_one_right (p : Profile) : mix true p always=p := by
  funext s; simp [mix,op,always]
theorem and_zero_left (p : Profile) : mix true never p=never := by
  funext s; simp [mix,op,never]
theorem and_zero_right (p : Profile) : mix true p never=never := by
  funext s; simp [mix,op,never]

def MenuOK (T : Expr) (L : List Profile) : Prop :=
  L.length + (if live T then 2 else 0) ≤ 2*mass T ∧
  ∀ a, occ a T≤1 → response T a=base T ∨ response T a=always ∨ response T a∈L

theorem menu_exists (T : Expr) : ∃ L, MenuOK T L := by
  induction T with
  | raw v =>
    refine ⟨[],by rfl,?_⟩
    intro a _
    by_cases h : v=a
    · right; left
      funext s
      simp [response,Expr.eval,hit,h,always]
    · left
      exact no_occ _ _ (by simp [occ,Expr.cost,h])
  | cut v =>
    refine ⟨[],by rfl,?_⟩
    intro a _
    exact Or.inl rfl
  | bin k l r ihl ihr =>
    obtain ⟨L,hL,mL⟩ := ihl
    obtain ⟨R,hR,mR⟩ := ihr
    let left := fun k => L.map (fun p => mix k p (base r))
    let right := fun k => R.map (fun q => mix k (base l) q)
    have dispatch (a : Nat) (ha : occ a (.bin k l r)≤1) :=
      one_branch a l r (by rwa [occ_bin] at ha)
    cases k
    · refine ⟨left false ++ right false,?_,?_⟩
      · cases hl : live l <;> cases hr : live r <;>
          simp [left,right,mass_bin,live_bin,op,hl,hr] at hL hR ⊢ <;> omega
      · intro a ha
        obtain ⟨hl,hr⟩|⟨hr,hl⟩ := dispatch a ha
        · rw [response_bin,hr,base_bin]
          rcases mL a hl with h|h|h
          · exact Or.inl (congrArg (fun z => mix false z (base r)) h)
          · exact Or.inr (Or.inl (by rw [h,or_one_left]))
          · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
        · rw [response_bin,hl,base_bin]
          rcases mR a hr with h|h|h
          · exact Or.inl (congrArg (mix false (base l)) h)
          · exact Or.inr (Or.inl (by rw [h,or_one_right]))
          · exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
    · cases hl : live l <;> cases hr : live r
      · refine ⟨[],by simp [mass_bin,live_bin,op,hl,hr],?_⟩
        intro a ha
        rw [base_bin,dead l hl,dead r hr,and_zero_left,response_bin]
        obtain ⟨_,h⟩|⟨_,h⟩ := dispatch a ha
        · exact Or.inl (by rw [h,dead r hr,and_zero_right])
        · exact Or.inl (by rw [h,dead l hl,and_zero_left])
      · refine ⟨base r :: left true,?_,?_⟩
        · simp [left,mass_bin,live_bin,op,hl,hr] at hL hR ⊢
          omega
        · intro a ha
          rw [base_bin,dead l hl,and_zero_left,response_bin]
          obtain ⟨ha',h⟩|⟨_,h⟩ := dispatch a ha
          · rw [h]
            rcases mL a ha' with h|h|h
            · exact Or.inl (by rw [h,dead l hl,and_zero_left])
            · exact Or.inr (Or.inr (by rw [h,and_one_left]; exact List.mem_cons_self ..))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
          · exact Or.inl (by rw [h,dead l hl,and_zero_left])
      · refine ⟨base l :: right true,?_,?_⟩
        · simp [right,mass_bin,live_bin,op,hl,hr] at hL hR ⊢
          omega
        · intro a ha
          rw [base_bin,dead r hr,and_zero_right,response_bin]
          obtain ⟨_,h⟩|⟨ha',h⟩ := dispatch a ha
          · exact Or.inl (by rw [h,dead r hr,and_zero_right])
          · rw [h]
            rcases mR a ha' with h|h|h
            · exact Or.inl (by rw [h,dead r hr,and_zero_right])
            · exact Or.inr (Or.inr (by rw [h,and_one_right]; exact List.mem_cons_self ..))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
      · refine ⟨base l :: base r :: (left true ++ right true),?_,?_⟩
        · simp [left,right,mass_bin,live_bin,op,hl,hr] at hL hR ⊢
          omega
        · intro a ha
          rw [base_bin,response_bin]
          obtain ⟨ha',h⟩|⟨ha',h⟩ := dispatch a ha
          · rw [h]
            rcases mL a ha' with h|h|h
            · exact Or.inl (congrArg (fun z => mix true z (base r)) h)
            · exact Or.inr (Or.inr (by rw [h,and_one_left]; simp))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)))))
          · rw [h]
            rcases mR a ha' with h|h|h
            · exact Or.inl (congrArg (mix true (base l)) h)
            · exact Or.inr (Or.inr (by rw [h,and_one_right]; simp))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)))))

structure Net where
  N : Nat
  C : Circuit
  good : PEqualNP.TopForm.IsAO2 N C
  out : C.output < N+C.size

def ll (G : Net) (j : Nat) := (gateAt G.C j).inputs.getD 0 0
def rr (G : Net) (j : Nat) := (gateAt G.C j).inputs.getD 1 0

def flag (G : Net) (j : Nat) : Bool :=
  match (gateAt G.C j).op with
  | .and => true
  | _ => false

theorem at_mem (G : Net) (j : Nat) (hj : j<G.C.size) :
    gateAt G.C j∈G.C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem inputs_two (G : Net) (j : Nat) (hj : j<G.C.size) :
    (gateAt G.C j).inputs=[ll G j,rr G j] := by
  have h := G.good.2.2 _ (at_mem G j hj)
  unfold ll rr
  generalize (gateAt G.C j).inputs = L at h ⊢
  cases L with
  | nil => simp at h
  | cons a L =>
    cases L with
    | nil => simp at h
    | cons b L =>
      cases L <;> simp_all

theorem lr_lt (G : Net) (j : Nat) (hj : j<G.C.size) :
    ll G j < G.N+j ∧ rr G j < G.N+j :=
  ⟨G.good.2.1 j hj _ (by rw [inputs_two G j hj]; simp),
    G.good.2.1 j hj _ (by rw [inputs_two G j hj]; simp)⟩

theorem gate_eval (G : Net) (j : Nat) (hj : j<G.C.size) (x : Nat → Bool) :
    (gateAt G.C j).op.eval ((gateAt G.C j).inputs.map x) =
      op (flag G j) (x (ll G j)) (x (rr G j)) := by
  rw [inputs_two G j hj]
  rcases G.good.1 _ (at_mem G j hj) with h|h <;>
    simp [flag,h,GateOp.eval,op]

def read (G : Net) (w : Nat) : Expr :=
  if w < G.N then .raw w
  else if w-G.N ∈ shared G.N G.C then .cut w
  else if hb : w < G.N+G.C.size then
    .bin (flag G (w-G.N)) (read G (ll G (w-G.N))) (read G (rr G (w-G.N)))
  else .cut w
termination_by w
decreasing_by
  all_goals
    have hj : w-G.N < G.C.size := by omega
    have h := lr_lt G _ hj
    omega

def make (G : Net) (j : Nat) := Expr.bin (flag G j) (read G (ll G j)) (read G (rr G j))

theorem read_raw (G : Net) (w : Nat) (h : w < G.N) : read G w=.raw w := by
  rw [read,if_pos h]

theorem read_shared (G : Net) (j : Nat) (h : j∈shared G.N G.C) :
    read G (G.N+j)=.cut (G.N+j) := by
  rw [read,if_neg (by omega),show G.N+j-G.N=j by omega,if_pos h]

theorem read_gate (G : Net) (j : Nat) (hj : j < G.C.size)
    (h : j∉shared G.N G.C) : read G (G.N+j)=make G j := by
  rw [read,if_neg (by omega),show G.N+j-G.N=j by omega,if_neg h,dif_pos (by omega)]
  rfl

theorem bound_cut (G : Net) (w : Nat) (hw : w<G.N+G.C.size) (v : Nat)
    (hv : v ∈ (read G w).cuts) : v≤w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw' : w < G.N
    · rw [read_raw G w hw'] at hv
      simp [Expr.cuts] at hv
    · let j := w-G.N
      have he : w=G.N+j := by dsimp [j]; omega
      have hj : j<G.C.size := by omega
      by_cases h : j∈shared G.N G.C
      · rw [he,read_shared G j h] at hv
        have hh : v=G.N+j := by simpa [Expr.cuts] using hv
        omega
      · rw [he,read_gate G j hj h,make,Expr.cuts,List.mem_append] at hv
        have hl := lr_lt G j hj
        obtain h|h := hv
        · apply le_trans (ih _ (by omega) (by omega) h)
          omega
        · apply le_trans (ih _ (by omega) (by omega) h)
          omega

theorem make_cut (G : Net) (j : Nat) (hj : j<G.C.size) (w : Nat)
    (hw : w ∈ (make G j).cuts) : w<G.N+j := by
  have h := lr_lt G j hj
  rw [make,Expr.cuts,List.mem_append] at hw
  obtain hw|hw := hw
  · exact (bound_cut G _ (by omega) _ hw).trans_lt h.1
  · exact (bound_cut G _ (by omega) _ hw).trans_lt h.2

def run (P : List Bool → Gate → Bool) (gs : List Gate) (x : List Bool) :=
  gs.foldl (fun w g => w ++ [P w g]) x

theorem run_step (P : List Bool → Gate → Bool) (g : Gate) (gs : List Gate) (x : List Bool) :
    run P (g::gs) x=run P gs (x++[P x g]) := rfl

theorem run_cat (P : List Bool → Gate → Bool) (gs hs : List Gate) (x : List Bool) :
    run P (gs++hs) x=run P hs (run P gs x) := List.foldl_append

theorem run_length (P : List Bool → Gate → Bool) (gs : List Gate) (x : List Bool) :
    (run P gs x).length=x.length+gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_step,ih]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem run_keep (P : List Bool → Gate → Bool) (gs : List Gate) (x : List Bool) (i : Nat)
    (hi : i<x.length) : (run P gs x).getD i false=x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_step,ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem run_new (P : List Bool → Gate → Bool) (gs : List Gate) (x : List Bool) (j : Nat)
    (hj : j<gs.length) :
    (run P gs x).getD (x.length+j) false=P (run P (gs.take j) x) (gs.getD j ⟨.or,[]⟩) := by
  induction gs generalizing x j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      change (run P gs (x++[P x g])).getD x.length false=P x g
      rw [run_keep _ _ _ _ (by simp),List.getD_append_right _ _ _ _ le_rfl]
      simp
    | succ j =>
      have he : x.length+(j+1)=(x++[P x g]).length+j := by simp; omega
      change (run P gs (x++[P x g])).getD (x.length+(j+1)) false=
        P (run P (gs.take j) (x++[P x g])) (gs.getD j ⟨.or,[]⟩)
      rw [he,ih _ _ (by simpa using hj)]

theorem run_prefix (P : List Bool → Gate → Bool) (gs : List Gate) (x : List Bool) (j i : Nat)
    (hi : i<(run P (gs.take j) x).length) :
    (run P gs x).getD i false=(run P (gs.take j) x).getD i false := by
  have he : run P (gs.drop j) (run P (gs.take j) x)=run P gs x := by
    rw [←run_cat,List.take_append_drop]
  rw [←he]
  exact run_keep _ _ _ _ hi

def wire (C : Circuit) (x : List Bool) (i : Nat) := (C.wires x).getD i false
def wstep (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def mstep (G : Net) (w : List Bool) (g : Gate) :=
  decide (w.length-G.N ∉ shared G.N G.C) && g.inputs.any (fun i => w.getD i false)
def initial (G : Net) (a : Nat) : List Bool :=
  List.ofFn (fun u : Fin G.N => decide (u.val=a))

theorem wire_in (G : Net) (x : List Bool) (hx : x.length=G.N)
    (w : Nat) (hw : w<G.N) : wire G.C x w=x.getD w false :=
  run_keep wstep _ _ _ (by omega)

theorem wire_gate (G : Net) (x : List Bool) (hx : x.length=G.N)
    (j : Nat) (hj : j<G.C.size) :
    wire G.C x (G.N+j)=op (flag G j) (wire G.C x (ll G j)) (wire G.C x (rr G j)) := by
  let y := run wstep (G.C.gates.take j) x
  have ht : j≤G.C.gates.length := Nat.le_of_lt hj
  have hY : y.length=G.N+j := by simp [y,run_length,hx,List.length_take,Nat.min_eq_left ht]
  have he : wire G.C x (G.N+j)=wstep y (gateAt G.C j) := by
    exact (congrArg (fun v => wire G.C x (v+j)) hx.symm).trans (run_new wstep _ _ _ hj)
  have hl := lr_lt G j hj
  rw [he,wstep,gate_eval G j hj]
  have hPref (w : Nat) (hw : w<G.N+j) : wire G.C x w=y.getD w false :=
    run_prefix wstep _ _ _ _ (show w<y.length by rwa [hY])
  rw [hPref _ hl.1,hPref _ hl.2]

theorem mark_in (G : Net) (a w : Nat) (hw : w<G.N) :
    (marks G.N G.C a).getD w false=hit a w := by
  change (run (mstep G) G.C.gates (initial G a)).getD w false=_
  rw [run_keep _ _ _ _ (by simpa [initial] using hw)]
  have hh : w<(initial G a).length := by simpa [initial] using hw
  rw [List.getD_eq_getElem _ _ hh]
  simp [initial,hit]

theorem mark_gate (G : Net) (a j : Nat) (hj : j<G.C.size) :
    (marks G.N G.C a).getD (G.N+j) false=
    (decide (j∉shared G.N G.C) &&
      ((marks G.N G.C a).getD (ll G j) false || (marks G.N G.C a).getD (rr G j) false)) := by
  let x := initial G a
  have hx : x.length=G.N := by simp [x,initial]
  let y := run (mstep G) (G.C.gates.take j) x
  have ht : j≤G.C.gates.length := Nat.le_of_lt hj
  have hY : y.length=G.N+j := by simp [y,run_length,hx,List.length_take,Nat.min_eq_left ht]
  have he : (marks G.N G.C a).getD (G.N+j) false=mstep G y (gateAt G.C j) := by
    exact (congrArg (fun v => (marks G.N G.C a).getD (v+j) false) hx.symm).trans
      (run_new (mstep G) _ _ _ hj)
  have hl := lr_lt G j hj
  have hPref (w : Nat) (hw : w<G.N+j) : (marks G.N G.C a).getD w false=y.getD w false :=
    run_prefix (mstep G) _ _ _ _ (show w<y.length by rwa [hY])
  rw [he,mstep,hY,show G.N+j-G.N=j by omega,inputs_two G j hj,hPref _ hl.1,hPref _ hl.2]
  simp

theorem read_eval (G : Net) (x : List Bool) (hx : x.length=G.N)
    (w : Nat) (hw : w<G.N+G.C.size) :
    (read G w).eval (fun a => x.getD a false) (wire G.C x)=wire G.C x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w<G.N
    · rw [read_raw G w h,wire_in G x hx w h]
      rfl
    · let j := w-G.N
      have he : w=G.N+j := by dsimp [j]; omega
      have hj : j<G.C.size := by omega
      by_cases hcut : j∈shared G.N G.C
      · rw [he,read_shared G j hcut]
        rfl
      · have hl := lr_lt G j hj
        rw [he,read_gate G j hj hcut,make,Expr.eval,wire_gate G x hx j hj]
        rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem make_eval (G : Net) (x : List Bool) (hx : x.length=G.N)
    (j : Nat) (hj : j<G.C.size) :
    (make G j).eval (fun a => x.getD a false) (wire G.C x)=wire G.C x (G.N+j) := by
  have hl := lr_lt G j hj
  rw [make,Expr.eval,read_eval G x hx _ (by omega),read_eval G x hx _ (by omega),wire_gate G x hx j hj]

theorem pos_add (a b : Nat) : 0 < a+b ↔ 0 < a ∨ 0 < b := by omega

theorem read_mark (G : Net) (a w : Nat) (hw : w<G.N+G.C.size) :
    (marks G.N G.C a).getD w false=decide (0 < occ a (read G w)) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w<G.N
    · rw [read_raw G w h,mark_in G a w h]
      by_cases he : w=a <;> simp [hit,occ,Expr.cost,he]
    · let j := w-G.N
      have he : w=G.N+j := by dsimp [j]; omega
      have hj : j<G.C.size := by omega
      rw [he,mark_gate G a j hj]
      by_cases hcut : j∈shared G.N G.C
      · rw [read_shared G j hcut]
        simp [occ,Expr.cost,hcut]
      · have hl := lr_lt G j hj
        rw [read_gate G j hj hcut,make,occ_bin,
          ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
        simp [hcut,pos_add]

theorem own_iff (G : Net) (a j : Nat) :
    j∈owners G.N G.C a ↔ j∈shared G.N G.C ∧ 0 < occ a (make G j) := by
  unfold owners
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hj,ha⟩
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hl := lr_lt G j hb
    rw [inputs_two G j hb] at ha
    simp only [List.any_cons,List.any_nil,Bool.or_false] at ha
    rw [read_mark G a _ (by omega : ll G j<G.N+G.C.size),
      read_mark G a _ (by omega : rr G j<G.N+G.C.size)] at ha
    refine ⟨hj,?_⟩
    simpa [make,occ_bin,pos_add] using ha
  · rintro ⟨hj,ha⟩
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hl := lr_lt G j hb
    refine ⟨hj,?_⟩
    rw [inputs_two G j hb]
    simp only [List.any_cons,List.any_nil,Bool.or_false]
    rw [read_mark G a _ (by omega : ll G j<G.N+G.C.size),
      read_mark G a _ (by omega : rr G j<G.N+G.C.size)]
    simpa [make,occ_bin,pos_add] using ha

theorem all_pin_bound (G : Net) (w : Nat) (hw : w∈pinList G.C) : w<G.N+G.C.size := by
  simp only [pinList,List.mem_append,List.mem_flatMap,List.mem_singleton] at hw
  rcases hw with ⟨g,hg,hw⟩|rfl
  · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hg
    have hG : (gateAt G.C i)=g := by
      unfold gateAt
      rw [List.getD_eq_getElem _ _ hi,he]
    have hI : i<G.C.size := hi
    have h := G.good.2.1 i hI w (hG ▸ hw)
    omega
  · exact G.out

def singles (G : Net) := Finset.range G.C.size \ shared G.N G.C

def allocated (G : Net) (r s : Nat → Nat) (w : Nat) :=
  if w<G.N then r w else if w-G.N∈shared G.N G.C then s w else 0

theorem cost_split (G : Net) (r s : Nat → Nat) (w : Nat) (hw : w<G.N+G.C.size) :
    (read G w).cost r s=allocated G r s w+
      ∑ j∈singles G,if w=G.N+j then (make G j).cost r s else 0 := by
  by_cases h0 : w<G.N
  · rw [read_raw _ _ h0,allocated,if_pos h0,Expr.cost]
    rw [Finset.sum_eq_zero,add_zero]
    intro j _
    exact if_neg (by omega)
  · let k := w-G.N
    have he : w=G.N+k := by dsimp [k]; omega
    have hk : k<G.C.size := by omega
    by_cases h1 : k∈shared G.N G.C
    · have hA : allocated G r s w=s w := by unfold allocated; rw [if_neg h0,if_pos h1]
      rw [he,read_shared G k h1,←he,Expr.cost,hA,Finset.sum_eq_zero,add_zero]
      intro j hj
      have hn : j∉shared G.N G.C := (Finset.mem_sdiff.mp hj).2
      apply if_neg
      intro hx
      have : j=k := by omega
      exact hn (this ▸ h1)
    · have hA : allocated G r s w=0 := by unfold allocated; rw [if_neg h0,if_neg h1]
      rw [he,read_gate G k hk h1,←he,hA,zero_add]
      rw [Finset.sum_eq_single k,if_pos he]
      · intro j _ hj
        exact if_neg (by omega)
      · intro hh
        exact (hh (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hk,h1⟩)).elim

theorem sum_indicators (L : List Nat) (S : Finset Nat) (f : Nat → Nat) (N : Nat) :
    (L.map (fun w => ∑ j∈S,if w=N+j then f j else 0)).sum =
      ∑ j∈S,L.count (N+j)*f j := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons,List.sum_cons,ih,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : w=N+j <;> simp [List.count_cons,h,eq_comm,Nat.add_mul,Nat.succ_mul,Nat.add_comm]

theorem flat_pin_sum (L : List Gate) (d : Nat → Nat) :
    ((L.flatMap Gate.inputs).map d).sum=(L.map (fun g => (g.inputs.map d).sum)).sum := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem indexed_sum {α : Type} (L : List α) (f : α → Nat) (d : α) :
    (L.map f).sum = ∑ j∈Finset.range L.length,f (L.getD j d) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L v ih =>
    rw [List.map_append,List.sum_append,show (L++[v]).length=L.length+1 by simp,
      Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp only [Nat.sub_self,List.getD_cons_zero]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hj)]

theorem cost_balance (G : Net) (r s : Nat → Nat) :
    (read G G.C.output).cost r s+∑ j∈shared G.N G.C,(make G j).cost r s ≤
      ((pinList G.C).map (allocated G r s)).sum := by
  let L := pinList G.C
  let d (w : Nat) := (read G w).cost r s
  let t (j : Nat) := (make G j).cost r s
  have hs : (L.map d).sum=(L.map (allocated G r s)).sum+∑ j∈singles G,L.count (G.N+j)*t j := by
    have he : L.map d=L.map (fun w => allocated G r s w+∑ j∈singles G,if w=G.N+j then t j else 0) := by
      apply List.map_congr_left
      intro w hw
      exact cost_split G r s w (all_pin_bound G w hw)
    rw [he,List.sum_map_add,sum_indicators]
  have ht : (L.map d).sum=(∑ j∈Finset.range G.C.size,t j)+d G.C.output := by
    unfold L pinList
    rw [List.map_append,List.sum_append,flat_pin_sum,indexed_sum _ _ (⟨.or,[]⟩ : Gate)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change ((gateAt G.C j).inputs.map d).sum=t j
    rw [inputs_two G j (Finset.mem_range.mp hj)]
    simp [t,make,Expr.cost,d]
  have hu : (∑ j∈singles G,L.count (G.N+j)*t j)≤∑ j∈singles G,t j := by
    apply Finset.sum_le_sum
    intro j hj
    have hJ := Finset.mem_sdiff.mp hj
    have hn : ¬ 2≤L.count (G.N+j) := fun h =>
      hJ.2 (Finset.mem_filter.mpr ⟨hJ.1,h⟩)
    simpa using Nat.mul_le_mul_right (t j) (show L.count (G.N+j)≤1 by omega)
  have he : (∑ j∈singles G,t j)+(∑ j∈shared G.N G.C,t j)=∑ j∈Finset.range G.C.size,t j :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  change d G.C.output+∑ j∈shared G.N G.C,t j≤(L.map (allocated G r s)).sum
  omega

def roots (G : Net) := insert G.C.size (shared G.N G.C)

def tree (G : Net) (j : Nat) : Expr :=
  if j=G.C.size then read G G.C.output
  else if j∈shared G.N G.C then make G j else .cut 0

theorem shared_bound {G : Net} {j : Nat} (h : j∈shared G.N G.C) : j<G.C.size :=
  Finset.mem_range.mp (Finset.mem_filter.mp h).1

theorem size_not_shared (G : Net) : G.C.size∉shared G.N G.C :=
  fun h => (Nat.lt_irrefl _) (shared_bound h)

theorem tree_out (G : Net) : tree G G.C.size=read G G.C.output := by
  simp [tree]

theorem tree_make (G : Net) (j : Nat) (h : j∈shared G.N G.C) : tree G j=make G j := by
  unfold tree
  rw [if_neg (Nat.ne_of_lt (shared_bound h)),if_pos h]

theorem tree_unlisted (G : Net) (j : Nat) (h : j∉roots G) : tree G j=.cut 0 := by
  unfold roots at h
  simp only [Finset.mem_insert,not_or] at h
  simp [tree,h.1,h.2]

theorem root_card (G : Net) : (roots G).card=(shared G.N G.C).card+1 :=
  Finset.card_insert_of_notMem (size_not_shared G)

theorem root_balance (G : Net) (r s : Nat → Nat) :
    (∑ j∈roots G,(tree G j).cost r s) ≤ ((pinList G.C).map (allocated G r s)).sum := by
  have h : (∑ j∈shared G.N G.C,(tree G j).cost r s)=∑ j∈shared G.N G.C,(make G j).cost r s :=
    Finset.sum_congr rfl (fun j hj => by rw [tree_make G j hj])
  rw [roots,Finset.sum_insert (size_not_shared G),tree_out,h]
  exact cost_balance G r s

theorem raw_pin_count (L : List Nat) (a : Nat) :
    (L.map (fun w => if w=a then 1 else 0)).sum=L.count a := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : w=a
    · subst w
      simp [Nat.add_comm]
    · simp [h,Ne.symm h]

theorem root_occ (G : Net) (a : Nat) (ha : a<G.N) :
    (∑ j∈roots G,occ a (tree G j)) ≤ (pinList G.C).count a := by
  have h := root_balance G (fun w => if w=a then 1 else 0) (fun _ => 0)
  have he : allocated G (fun w => if w=a then 1 else 0) (fun _ => 0)=
      (fun w => if w=a then 1 else 0) := by
    funext w
    by_cases hw : w=a
    · simp [allocated,hw,ha]
    · by_cases hN : w<G.N <;> by_cases hS : w-G.N∈shared G.N G.C <;> simp [allocated,hw,hN,hS]
  rw [he,raw_pin_count] at h
  exact h

theorem mass_pin (G : Net) (w : Nat) :
    allocated G (fun _ => 0) (fun _ => 1) w=
      ∑ j∈shared G.N G.C,if w=G.N+j then 1 else 0 := by
  by_cases hw : w<G.N
  · rw [allocated,if_pos hw,Finset.sum_eq_zero]
    intro j _
    exact if_neg (by omega)
  · let k := w-G.N
    have he : w=G.N+k := by dsimp [k]; omega
    by_cases hk : k∈shared G.N G.C
    · rw [allocated,if_neg hw,if_pos hk,Finset.sum_eq_single k,if_pos he]
      · intro j _ hj
        exact if_neg (by omega)
      · intro hn
        exact (hn hk).elim
    · rw [allocated,if_neg hw,if_neg hk,Finset.sum_eq_zero]
      intro j hj
      apply if_neg
      intro h
      have hh : j=k := by omega
      exact hk (hh ▸ hj)

theorem root_mass (G : Net) :
    (∑ j∈roots G,mass (tree G j)) ≤ ∑ j∈shared G.N G.C,(pinList G.C).count (G.N+j) := by
  have h := root_balance G (fun _ => 0) (fun _ => 1)
  rw [show allocated G (fun _ => 0) (fun _ => 1)=
    (fun w => ∑ j∈shared G.N G.C,if w=G.N+j then 1 else 0) from funext (mass_pin G),
    sum_indicators] at h
  simpa [mass] using h

theorem shared_reads (G : Net) :
    (∑ j∈shared G.N G.C,(pinList G.C).count (G.N+j))≤excess G.N G.C+(shared G.N G.C).card := by
  have he : (∑ j∈shared G.N G.C,(pinList G.C).count (G.N+j))=
      ∑ j∈shared G.N G.C,(((pinList G.C).count (G.N+j)-1)+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    omega
  rw [he,Finset.sum_add_distrib]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  apply Nat.add_le_add_right
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

abbrev Family := Nat → Profile

def neutral (G : Net) : Family := fun j => base (tree G j)
def family (G : Net) (a : Nat) : Family := fun j => response (tree G j) a
def cap (G : Net) := 1+2*(excess G.N G.C+2*(shared G.N G.C).card)

theorem root_single (G : Net) (a k : Nat) (hk : k∈roots G)
    (h : (∑ j∈roots G,occ a (tree G j))≤1) : occ a (tree G k)≤1 :=
  (Finset.single_le_sum (f:=fun j => occ a (tree G j)) (fun _ _ => Nat.zero_le _) hk).trans h

theorem root_other (G : Net) (a k j : Nat) (hk : k∈roots G)
    (ha : 0 < occ a (tree G k)) (hne : j≠k)
    (h : (∑ l∈roots G,occ a (tree G l))≤1) : occ a (tree G j)=0 := by
  by_cases hj : j∈roots G
  · have hS : ({j,k} : Finset Nat)⊆roots G := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun u => occ a (tree G u))
      hS (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hl
    omega
  · rw [tree_unlisted G j hj]
    rfl

theorem flat_length {α β : Type} (L : List α) (p : α → List β) :
    (L.flatMap p).length=(L.map (fun i => (p i).length)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,ih]

theorem list_options (G : Net) (hpos : 0<(shared G.N G.C).card) :
    ∃ L : List Family, L.length≤cap G ∧
      ∀ a<G.N, (pinList G.C).count a≤1 → family G a∈L := by
  classical
  choose menu hm using fun j : Nat => menu_exists (tree G j)
  let opts (j : Nat) :=
    (always :: menu j).map (Function.update (neutral G) j)
  let L := neutral G :: (roots G).toList.flatMap opts
  refine ⟨L,?_,?_⟩
  · have ht : ((roots G).toList.map (fun j => (opts j).length)).sum=
        ∑ j∈roots G,(opts j).length := by
      rw [←List.sum_toFinset _ (Finset.nodup_toList (roots G))]
      congr 1
      ext i
      simp
    have h : L.length=1+∑ j∈roots G,(opts j).length := by
      simp only [L,List.length_cons,flat_length,ht,Nat.add_comm]
    have hlo : (∑ j∈roots G,(opts j).length) ≤ ∑ j∈roots G,(2*mass (tree G j)+1) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := (hm j).1
      simp only [opts,List.length_map,List.length_cons]
      omega
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at hlo
    simp only [Finset.sum_const,smul_eq_mul,mul_one,root_card] at hlo
    have hr := (root_mass G).trans (shared_reads G)
    unfold cap
    omega
  · intro a ha hpin
    have hsum := (root_occ G a ha).trans hpin
    by_cases hs : ∃ j∈roots G,0 < occ a (tree G j)
    · obtain ⟨j,hj,hj'⟩ := hs
      have hf : family G a=Function.update (neutral G) j (response (tree G j) a) := by
        funext k
        by_cases hk : k=j
        · subst k; simp [family]
        · rw [Function.update_of_ne hk]
          exact no_occ _ _ (root_other G a j k hj hj' hk hsum)
      rcases (hm j).2 a (root_single G a j hj hsum) with hp|hp|hp
      · rw [hf,hp]
        change Function.update (neutral G) j (neutral G j)∈L
        rw [Function.update_eq_self]
        exact List.mem_cons_self ..
      · apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨j,by simpa using hj,?_⟩
        rw [hf,hp]
        exact List.mem_map.mpr ⟨always,List.mem_cons_self ..,rfl⟩
      · apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨j,by simpa using hj,?_⟩
        rw [hf]
        exact List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hp,rfl⟩
    · have he : family G a=neutral G := by
        funext j
        apply no_occ
        by_cases hj : j∈roots G
        · by_contra hn
          exact hs ⟨j,hj,Nat.pos_of_ne_zero hn⟩
        · rw [tree_unlisted G j hj]
          rfl
      rw [he]
      exact List.mem_cons_self ..

theorem code_families (G : Net) (hpos : 0<(shared G.N G.C).card) :
    ∃ code : Nat → Fin (cap G),
      ∀ a b, a<G.N → b<G.N → (pinList G.C).count a≤1 → (pinList G.C).count b≤1 →
        code a=code b → family G a=family G b := by
  classical
  obtain ⟨L,hL,hm⟩ := list_options G hpos
  have getAt (p : Family) (hp : p∈L) : ∃ i : Fin L.length,L[i]=p := by
    obtain ⟨i,hi,hv⟩ := List.getElem_of_mem hp
    exact ⟨⟨i,hi⟩,hv⟩
  let ind (p : Family) (hp : p∈L) : Fin L.length := Classical.choose (getAt p hp)
  let code (a : Nat) : Fin (cap G) :=
    if h : family G a∈L then ⟨(ind _ h).val,(ind _ h).isLt.trans_le hL⟩
    else ⟨0,by unfold cap; omega⟩
  refine ⟨code,?_⟩
  intro a b hA hB ha hb h
  have ha' := hm a hA ha
  have hb' := hm b hB hb
  have he : ind (family G a) ha'=ind (family G b) hb' := by
    apply Fin.ext
    have hh := congrArg Fin.val h
    simpa only [code,dif_pos ha',dif_pos hb'] using hh
  calc
    family G a=L[ind (family G a) ha'] := (Classical.choose_spec (getAt _ ha')).symm
    _ = L[ind (family G b) hb'] := congrArg (fun i : Fin L.length => L[i]) he
    _ = family G b := Classical.choose_spec (getAt _ hb')

def IsCut (G : Net) (w : Nat) := ∃ j∈shared G.N G.C,w=G.N+j

theorem read_true_cut (G : Net) (w : Nat) (hw : w<G.N+G.C.size) (v : Nat)
    (hv : v∈(read G w).cuts) : IsCut G v := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w<G.N
    · rw [read_raw G w h] at hv
      simp [Expr.cuts] at hv
    · let j := w-G.N
      have he : w=G.N+j := by dsimp [j]; omega
      have hj : j<G.C.size := by omega
      by_cases hs : j∈shared G.N G.C
      · rw [he,read_shared G j hs] at hv
        exact ⟨j,hs,by simpa [Expr.cuts] using hv⟩
      · have hl := lr_lt G j hj
        rw [he,read_gate G j hj hs,make,Expr.cuts,List.mem_append] at hv
        rcases hv with hv|hv
        · exact ih _ (by omega) (by omega) hv
        · exact ih _ (by omega) (by omega) hv

theorem make_true_cut (G : Net) (j : Nat) (hj : j<G.C.size) (v : Nat)
    (hv : v∈(make G j).cuts) : IsCut G v := by
  have hl := lr_lt G j hj
  rw [make,Expr.cuts,List.mem_append] at hv
  rcases hv with hv|hv
  · exact read_true_cut G _ (by omega) _ hv
  · exact read_true_cut G _ (by omega) _ hv

theorem compare_roots (G : Net) (x y : List Bool) (hx : x.length=G.N) (hy : y.length=G.N)
    (h : ∀ j∈shared G.N G.C, wire G.C y (G.N+j)=false →
      (make G j).eval (fun a => x.getD a false) (wire G.C y) ≤
        (make G j).eval (fun a => y.getD a false) (wire G.C y))
    (ho : (read G G.C.output).eval (fun a => x.getD a false) (wire G.C y) ≤
        (read G G.C.output).eval (fun a => y.getD a false) (wire G.C y)) :
      wire G.C x G.C.output ≤ wire G.C y G.C.output := by
  have hS (w : Nat) (hw : IsCut G w) : wire G.C x w ≤ wire G.C y w := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      obtain ⟨j,hj,rfl⟩ := hw
      have hJ := shared_bound hj
      cases hval : wire G.C y (G.N+j) with
      | true => simp
      | false =>
        rw [←make_eval G x hx j hJ]
        calc
          _ ≤ (make G j).eval (fun a => x.getD a false) (wire G.C y) :=
            eval_mono _ _ _ _ _ (fun _ _ => le_rfl) (fun v hv =>
              ih v (make_cut G j hJ v hv) (make_true_cut G j hJ v hv))
          _ ≤ (make G j).eval (fun a => y.getD a false) (wire G.C y) := h j hj hval
          _ = false := (make_eval G y hy j hJ).trans hval
  rw [←read_eval G x hx G.C.output G.out,←read_eval G y hy G.C.output G.out]
  refine (eval_mono _ _ _ _ _ (fun _ _ => le_rfl) (fun v hv => hS v ?_)).trans ho
  exact read_true_cut G _ G.out _ hv

def rowIndex {n : Nat} (flip : Bool) (i : Fin n) := if flip then n+i.val else i.val
def colIndex {n : Nat} (flip : Bool) (i : Fin n) := if flip then i.val else n+i.val

theorem row_lt {n : Nat} (flip : Bool) (i : Fin n) : rowIndex flip i < n+n := by
  cases flip <;> simp [rowIndex] <;> have := i.isLt <;> omega

def pairHit (a b w : Nat) := hit a w || hit b w

theorem get_single {n : Nat} (i : Fin n) (w : Nat) :
    (List.ofFn (fun j : Fin n => decide (j=i))).getD w false=hit i.val w := by
  by_cases h : w<n
  · have he : w<(List.ofFn (fun j : Fin n => decide (j=i))).length := by simpa using h
    rw [List.getD_eq_getElem _ _ he]
    simp only [List.getElem_ofFn,hit,Fin.ext_iff]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]
    have hne : w≠i.val := by have := i.isLt; omega
    simp [hit,hne]

theorem get_pair {n : Nat} (i k : Fin n) (w : Nat) :
    (PEqualNP.Represents.oneEach i k).getD w false=pairHit i.val (n+k.val) w := by
  unfold PEqualNP.Represents.oneEach
  by_cases h : w<n
  · rw [List.getD_append _ _ _ _ (by simpa using h),get_single]
    have he : w≠n+k.val := by omega
    simp [pairHit,hit,he]
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),List.length_ofFn,get_single]
    have h' : w≠i.val := by have := i.isLt; omega
    have he : w-n=k.val ↔ w=n+k.val := by omega
    simp [pairHit,hit,h',he]

def pairBits {n : Nat} (flip : Bool) (i k : Fin n) :=
  if flip then PEqualNP.Represents.oneEach k i else PEqualNP.Represents.oneEach i k

theorem pair_len {n : Nat} (flip : Bool) (i k : Fin n) : (pairBits flip i k).length=n+n := by
  cases flip <;> simp [pairBits,PEqualNP.Represents.oneEach]

theorem pair_get {n : Nat} (flip : Bool) (i k : Fin n) (w : Nat) :
    (pairBits flip i k).getD w false=pairHit (rowIndex flip i) (colIndex flip k) w := by
  cases flip
  · exact get_pair i k w
  · exact (get_pair k i w).trans (Bool.or_comm _ _)

theorem pair_diag {n : Nat} (flip : Bool) (i : Fin n) :
    pairBits flip i i=PEqualNP.Represents.oneEach i i := by
  cases flip <;> rfl

theorem erase_column {n : Nat} (flip : Bool) (i k : Fin n) (T : Expr) (s : Nat → Bool)
    (h : occ (colIndex flip k) T=0) :
    T.eval (fun w => (pairBits flip i k).getD w false) s=response T (rowIndex flip i) s := by
  apply eval_same
  · intro w hw
    have hn : w≠colIndex flip k := by
      rintro rfl
      exact (Nat.ne_of_gt ((occ_pos _ _).mpr hw)) h
    rw [pair_get]
    simp [pairHit,hit,hn]
  · intros
    rfl

def sig {n : Nat} (C : Circuit) (i : Fin n) :=
  (shared (n+n) C).filter (fun j =>
    wire C (PEqualNP.Represents.oneEach i i) (n+n+j) = true)

def Allowed {n : Nat} (C : Circuit) (flip : Bool) (k : Fin n) : Prop :=
  (pinList C).count (rowIndex flip k) ≤ 1 ∧
    (marks (n+n) C (colIndex flip k)).getD C.output false = false ∧
    owners (n+n) C (colIndex flip k) ⊆ sig C k

theorem out_occ_zero {n : Nat} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (flip : Bool) (k : Fin n) (hk : Allowed C flip k) :
    let G : Net := ⟨n+n,C,hAO,ho⟩
    occ (colIndex flip k) (read G C.output)=0 := by
  let G : Net := ⟨n+n,C,hAO,ho⟩
  have hh := hk.2.1
  change (marks G.N G.C (colIndex flip k)).getD G.C.output false=false at hh
  rw [read_mark G _ _ G.out] at hh
  simpa using hh

theorem shared_occ_zero {n : Nat} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (flip : Bool) (k : Fin n) (hk : Allowed C flip k)
    (j : Nat) (hj : j∈shared (n+n) C)
    (hj' : wire C (pairBits flip k k) (n+n+j)=false) :
    let G : Net := ⟨n+n,C,hAO,ho⟩
    occ (colIndex flip k) (make G j)=0 := by
  let G : Net := ⟨n+n,C,hAO,ho⟩
  change occ (colIndex flip k) (make G j)=0
  by_contra hn
  have hp : j∈owners (n+n) C (colIndex flip k) :=
    (own_iff G _ _).mpr ⟨hj,Nat.pos_of_ne_zero hn⟩
  have hs : j∈sig C k := hk.2.2 hp
  have hv := (Finset.mem_filter.mp hs).2
  rw [pair_diag] at hj'
  change wire C (PEqualNP.Represents.oneEach k k) (n+n+j)=true at hv
  rw [hj'] at hv
  contradiction

theorem cross_le {n : Nat} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (flip : Bool) (i k : Fin n) (hk : Allowed C flip k)
    (he : family ⟨n+n,C,hAO,ho⟩ (rowIndex flip i)=family ⟨n+n,C,hAO,ho⟩ (rowIndex flip k)) :
    wire C (pairBits flip i k) C.output ≤ wire C (pairBits flip k k) C.output := by
  let G : Net := ⟨n+n,C,hAO,ho⟩
  let Y := wire C (pairBits flip k k)
  have evalWith (T : Expr) (hz : occ (colIndex flip k) T=0)
      (ht : response T (rowIndex flip i)=response T (rowIndex flip k)) :
      T.eval (fun w => (pairBits flip i k).getD w false) Y ≤
        T.eval (fun w => (pairBits flip k k).getD w false) Y := by
    rw [erase_column flip i k T Y hz,erase_column flip k k T Y hz,ht]
  refine compare_roots G _ _ (pair_len _ _ _) (pair_len _ _ _) ?_ ?_
  · intro j hj hv
    apply evalWith _ (shared_occ_zero hAO ho flip k hk j hj hv)
    have hf := congrFun he j
    change response (tree G j) (rowIndex flip i)=response (tree G j) (rowIndex flip k) at hf
    rwa [tree_make G j hj] at hf
  · apply evalWith _ (out_occ_zero hAO ho flip k hk)
    have hf := congrFun he C.size
    change response (tree G C.size) (rowIndex flip i)=response (tree G C.size) (rowIndex flip k) at hf
    rwa [tree_out G] at hf

theorem cross_no_share {n : Nat} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (flip : Bool) (i k : Fin n)
    (hi : Allowed C flip i) (hk : Allowed C flip k) (hs : shared (n+n) C=∅) :
    wire C (pairBits flip i k) C.output = wire C (pairBits flip i i) C.output := by
  let G : Net := ⟨n+n,C,hAO,ho⟩
  let T := read G C.output
  let s₁ := wire C (pairBits flip i k)
  let s₂ := wire C (pairBits flip i i)
  rw [←read_eval G _ (pair_len _ _ _) _ G.out,←read_eval G _ (pair_len _ _ _) _ G.out]
  change T.eval (fun w => (pairBits flip i k).getD w false) s₁ =
    T.eval (fun w => (pairBits flip i i).getD w false) s₂
  rw [erase_column flip i k T s₁ (out_occ_zero hAO ho flip k hk),
    erase_column flip i i T s₂ (out_occ_zero hAO ho flip i hi)]
  apply eval_same
  · intros
    rfl
  · intro v hv
    obtain ⟨j,hj,_⟩ := read_true_cut G _ G.out v hv
    have hj' : j∈shared (n+n) C := hj
    simp [hs] at hj'

def tableAt {n : Nat} (A : Fin n → Fin n → Bool) (flip : Bool) (i k : Fin n) :=
  if flip then A k i else A i k

theorem wire_table {n : Nat} {C : Circuit} {A : Fin n → Fin n → Bool}
    (h : PEqualNP.Represents.Represents A C) (flip : Bool) (i k : Fin n) :
      wire C (pairBits flip i k) C.output=tableAt A flip i k := by
  cases flip
  · exact h i k
  · exact h k i

theorem coloring {n : Nat} (C : Circuit) (A : Fin n → Fin n → Bool)
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (hR : PEqualNP.Represents.Represents A C) (hD : ∀ i,A i i=false) (flip : Bool) :
    let G : Net := ⟨n+n,C,hAO,ho⟩
    ∃ color : Fin n → Fin (cap G), ∀ i, Allowed C flip i → ∀ k, Allowed C flip k →
      color i=color k → A i k=false ∧ A k i=false := by
  let G : Net := ⟨n+n,C,hAO,ho⟩
  have hz (i : Fin n) : wire C (pairBits flip i i) C.output=false := by
    rw [pair_diag]
    exact (hR i i).trans (hD i)
  by_cases hs : shared (n+n) C=∅
  · refine ⟨fun _ => ⟨0,by unfold cap; omega⟩,?_⟩
    intro i hi k hk _
    have h₁ := (cross_no_share hAO ho flip i k hi hk hs).trans (hz i)
    have h₂ := (cross_no_share hAO ho flip k i hk hi hs).trans (hz k)
    rw [wire_table hR] at h₁ h₂
    cases flip <;> solve | exact ⟨h₁,h₂⟩ | exact ⟨h₂,h₁⟩
  · have hpos : 0<(shared G.N G.C).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    obtain ⟨code,hcode⟩ := code_families G hpos
    refine ⟨fun i => code (rowIndex flip i),?_⟩
    intro i hi k hk h
    have he := hcode _ _ (row_lt flip i) (row_lt flip k) hi.1 hk.1 h
    have h₁ := cross_le hAO ho flip i k hk he
    have h₂ := cross_le hAO ho flip k i hi he.symm
    rw [hz k,wire_table hR] at h₁
    rw [hz i,wire_table hR] at h₂
    have hv₁ : tableAt A flip i k=false := le_antisymm h₁ (by simp)
    have hv₂ : tableAt A flip k i=false := le_antisymm h₂ (by simp)
    cases flip <;> solve | exact ⟨hv₁,hv₂⟩ | exact ⟨hv₂,hv₁⟩

end PEqualNP.Outside.L_lib_2586_aux

theorem PEqualNP.Outside.L_lib_2586 :
    let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents A C → (∀ i, A i i = false) →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let f := forks.card
  let e := ∑ j ∈ Finset.range C.size, ((pins C).count (n+n+j) - 1)
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let mark := fun (a : ℕ) =>
    C.gates.foldl (fun (w : List Bool) g =>
      w ++ [decide (w.length - (n+n) ∉ forks) &&
        g.inputs.any (fun u => w.getD u false)])
      (List.ofFn (fun u : Fin (n+n) => decide (u.val=a)))
  let owners := fun (a : ℕ) => forks.filter (fun j =>
    let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
    g.inputs.any (fun u => (mark a).getD u false))
  ∀ flip : Bool,
    let row := fun (i : Fin n) => if flip then n+i.val else i.val
    let col := fun (i : Fin n) => if flip then i.val else n+i.val
    let B := Finset.univ.filter (fun k : Fin n =>
      (pins C).count (row k) ≤ 1 ∧ (mark (col k)).getD C.output false = false ∧
        owners (col k) ⊆ sig k)
    ∃ color : Fin n → Fin (1+2*(e+2*f)),
      ∀ i ∈ B, ∀ k ∈ B, color i = color k → A i k = false ∧ A k i = false := by
  intro pins n A C _ hAO ho _ hR hD forks f e sig mark owners flip row col B
  obtain ⟨color,hc⟩ := PEqualNP.Outside.L_lib_2586_aux.coloring C A hAO ho hR hD flip
  refine ⟨color,?_⟩
  intro i hi k hk he
  exact hc i (Finset.mem_filter.mp hi).2 k (Finset.mem_filter.mp hk).2 he
