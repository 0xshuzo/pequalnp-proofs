import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2595_aux.Covered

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

end PEqualNP.Outside.L_lib_2595_aux.Covered

namespace PEqualNP.Outside.L_lib_2595_aux

open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

noncomputable section

def pins (C : Circuit) := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
def forks (C : Circuit) (n : ℕ) :=
  (range C.size).filter (fun j => 2≤(pins C).count (n+j))

def tape {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) : List β :=
  gs.foldl (fun w g => w++[step (w.length-n) g.op (g.inputs.map (fun a => w.getD a d))]) init

lemma tape_len {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) : (tape n gs init d step).length=init.length+gs.length := by
  unfold tape
  induction gs generalizing init with
  | nil => simp
  | cons a gs ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

lemma tape_snoc {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (g : Gate) (h : init.length=n) :
    tape n (gs++[g]) init d step =
       tape n gs init d step ++ [step gs.length g.op (g.inputs.map (fun a => (tape n gs init d step).getD a d))] := by
  unfold tape
  rw [List.foldl_append]
  change _ ++ [_] = _ ++ [_]
  have e : (tape n gs init d step).length-n=gs.length := by rw [tape_len,h]; omega
  exact congrArg (fun q => tape n gs init d step ++ [step q g.op (g.inputs.map (fun a => (tape n gs init d step).getD a d))]) e

lemma tape_input {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (h : init.length=n) {i : ℕ} (hi : i<n) :
    (tape n gs init d step).getD i d=init.getD i d := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [tape_snoc _ _ _ _ _ _ h,List.getD_append]
    · exact ih
    · rw [tape_len,h]
      omega

def legal (n : ℕ) (gs : List Gate) :=
  ∀ (j : ℕ) (h : j<gs.length), ∀ a∈gs[j].inputs,a<n+j

lemma tape_gate {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (h : init.length=n) (back : legal n gs)
    (j : ℕ) (hj : j<gs.length) :
    (tape n gs init d step).getD (n+j) d =
      step j gs[j].op (gs[j].inputs.map (fun a => (tape n gs init d step).getD a d)) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    have hlen : (tape n gs init d step).length=n+gs.length := by rw [tape_len,h]
    have hJ : j≤gs.length := by simp at hj; omega
    by_cases eq : j=gs.length
    · subst j
      have e : (gs++[g])[gs.length]=g := by simp
      have hd : ∀ a∈g.inputs,a<n+gs.length := by simpa only [e] using back gs.length hj
      rw [e,tape_snoc _ _ _ _ _ _ h,List.getD_append_right _ _ _ _ (by rw [hlen])]
      simp only [hlen,Nat.sub_self,List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.getD_append _ _ _ _ (hlen.symm ▸ hd a ha)]
    · have l : j<gs.length := by omega
      have e : (gs++[g])[j]=gs[j] := List.getElem_append_left l
      have hrec : legal n gs := fun a ha i hi => back a (by simp; omega) i (by rwa [List.getElem_append_left ha])
      have hd : ∀ a∈gs[j].inputs,a<n+j := hrec j l
      rw [e,tape_snoc _ _ _ _ _ _ h,List.getD_append _ _ _ _ (by rw [hlen]; omega),ih hrec l]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.getD_append _ _ _ _ (by have := hd a ha; rw [hlen]; omega)]

lemma gate_at_eq (C : Circuit) (j : ℕ) (h : j<C.size) : gateAt C j=C.gates[j] :=
  List.getD_eq_getElem _ _ h

lemma legal_of_back {n : ℕ} {C : Circuit} (rb : ReadsBack n C) : legal n C.gates :=
  fun j h a ha => rb j h a (by rwa [gate_at_eq C j h])

def run {β : Type} (n : ℕ) (C : Circuit) (x : ℕ→β) (d : β) (f : ℕ→GateOp→List β→β) (a : ℕ) :=
  (tape n C.gates (List.ofFn (fun i : Fin n => x i)) d f).getD a d

lemma run_input {β : Type} {n : ℕ} {C : Circuit} (x : ℕ→β) (d : β)
    (f : ℕ→GateOp→List β→β) (i : ℕ) (hi : i<n) : run n C x d f i=x i := by
  unfold run
  rw [tape_input _ _ _ _ _ (by simp) hi,List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma run_gate {β : Type} {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (x : ℕ→β) (d : β)
    (f : ℕ→GateOp→List β→β) (j : ℕ) (hj : j<C.size) :
    run n C x d f (n+j)=f j (gateAt C j).op ((gateAt C j).inputs.map (run n C x d f)) := by
  unfold run
  rw [tape_gate _ _ _ _ _ (by simp) (legal_of_back rb) j hj,gate_at_eq C j hj]

def weight (C : Circuit) (n x : ℕ) :=
  run n C (fun i => if i=x then 1 else 0) (0:ℕ)
    (fun j _ v => if j∈forks C n then 0 else v.sum)

def flow (C : Circuit) (n x j : ℕ) := ((gateAt C j).inputs.map (weight C n x)).sum

lemma weight_raw (C : Circuit) {n : ℕ} (x a : ℕ) (h : a<n) :
    weight C n x a=if a=x then 1 else 0 := run_input _ _ _ _ h

lemma weight_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (x j : ℕ) (h : j<C.size) :
    weight C n x (n+j)=if j∈forks C n then 0 else flow C n x j := run_gate rb _ _ _ _ h

lemma sum_weighted (L : List ℕ) (W : ℕ→ℕ) {N : ℕ} (hb : ∀ i∈L,i<N) :
    (L.map W).sum = ∑ i∈range N,(L.count i)*W i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hb a (by simp)
    have hl := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons,hl]
    have term (i : ℕ) :
        (a::L).count i*W i = L.count i*W i+(if i=a then W a else 0) := by
      rw [List.count_cons]
      by_cases e : i=a
      · subst i; simp [add_mul]
      · simp [beq_eq_false_iff_ne.mpr (Ne.symm e),e]
    simp_rw [term,sum_add_distrib]
    rw [sum_ite_eq',if_pos (mem_range.mpr ha),add_comm]

lemma operand_sum (C : Circuit) (W : ℕ→ℕ) :
    ((pins C).map W).sum = (∑ j∈range C.size, ((gateAt C j).inputs.map W).sum)+W C.output := by
  unfold pins
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  congr 1
  have L : C.gates=List.ofFn (fun j : Fin C.size => gateAt C j) := by
    conv_lhs => rw [←List.ofFn_getElem (xs:=C.gates)]
    exact congrArg List.ofFn (funext fun j => (gate_at_eq C j _).symm)
  have h : ((C.gates.flatMap (fun g => g.inputs)).map W).sum =
      ((C.gates.map (fun g => (g.inputs.map W).sum))).sum := by
    induction C.gates with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
  rw [h,L,List.map_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j => ((gateAt C j).inputs.map W).sum) C.size

lemma flow_total {n : ℕ} {C : Circuit} (rb : ReadsBack n C)
    (hout : C.output<n+C.size) (trim : ∀ j : Fin C.size, 0 < (pins C).count (n+j.val))
    (x : ℕ) (hx : x<n) :
    (∑ j∈forks C n,flow C n x j)+weight C n x C.output = (pins C).count x := by
  have hp : ∀ a∈pins C,a<n+C.size := by
    intro a ha
    rw [pins,List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨g,hg,hi⟩ := List.mem_flatMap.mp ha
      obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp hg
      change j<C.size at hj
      have he : gateAt C j=g := (gate_at_eq C j hj).trans hj'
      exact (rb j hj a (by rwa [he])).trans_le (by omega)
    · have h : a=C.output := by simpa using ha
      exact h ▸ hout
  have H := (operand_sum C (weight C n x)).symm.trans (sum_weighted (pins C) (weight C n x) hp)
  rw [sum_range_add] at H
  have raw : (∑ i∈range n,(pins C).count i*weight C n x i)=(pins C).count x := by
    calc
      _ = ∑ i∈range n,(if i=x then (pins C).count x else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [weight_raw C x i (mem_range.mp hi)]
        by_cases h : i=x <;> simp [h]
      _ = _ := by rw [sum_ite_eq',if_pos (mem_range.mpr hx)]
  have gated : (∑ j∈range C.size,(pins C).count (n+j)*weight C n x (n+j)) =
      ∑ j∈(range C.size).filter (fun j => j∉forks C n), flow C n x j := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    have l := mem_range.mp hj
    rw [weight_gate rb x j l]
    by_cases hF : j∈forks C n
    · simp [hF]
    · have hc : (pins C).count (n+j)=1 := by
        have h₁ : 0 < (pins C).count (n+j) := trim ⟨j,l⟩
        have h₂ : ¬2≤(pins C).count (n+j) := fun ht => hF (mem_filter.mpr ⟨hj,ht⟩)
        omega
      simp [hF,hc]
  rw [raw,gated] at H
  have hF : (range C.size).filter (fun j => j ∈ forks C n)=forks C n := by
    ext j
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have e := sum_filter_add_sum_filter_not (range C.size) (fun j => j∈forks C n) (flow C n x)
  rw [hF] at e
  change (∑ j∈range C.size,flow C n x j)+weight C n x C.output =
    (pins C).count x+(∑ j∈(range C.size).filter (fun j => j∉forks C n),flow C n x j) at H
  omega

def vRun (C : Circuit) (n : ℕ) (raw : ℕ→Bool) :=
  run n C raw false (fun _ op v => op.eval v)

def fRun (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (s : Finset ℕ) :=
  run n C raw false (fun j op v => if j∈forks C n then decide (j∈s) else op.eval v)

def gateEval (C : Circuit) (j : ℕ) (x : ℕ→Bool) :=
  (gateAt C j).op.eval ((gateAt C j).inputs.map x)

lemma vRun_raw (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (i : ℕ) (hi : i<n) :
    vRun C n raw i=raw i := run_input _ _ _ _ hi

lemma fRun_raw (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (s : Finset ℕ) (i : ℕ) (hi : i<n) :
    fRun C n raw s i=raw i := run_input _ _ _ _ hi

lemma vRun_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (raw : ℕ→Bool) (j : ℕ) (hj : j<C.size) :
    vRun C n raw (n+j)=gateEval C j (vRun C n raw) := run_gate rb _ _ _ _ hj

lemma fRun_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (raw : ℕ→Bool)
    (s : Finset ℕ) (j : ℕ) (hj : j<C.size) :
    fRun C n raw s (n+j)=if j∈forks C n then decide (j∈s) else gateEval C j (fRun C n raw s) :=
  run_gate rb _ _ _ _ hj

lemma g_congr (C : Circuit) (j : ℕ) (x y : ℕ→Bool) (h : ∀ i∈(gateAt C j).inputs,x i=y i) :
    gateEval C j x=gateEval C j y := by
  unfold gateEval
  rw [List.map_congr_left h]

lemma g_mono (C : Circuit) (j : ℕ) (x y : ℕ→Bool)
    (ho : (gateAt C j).op=.and ∨ (gateAt C j).op=.or)
    (h : ∀ i∈(gateAt C j).inputs,x i≤y i) :
    gateEval C j x≤gateEval C j y := by
  have hm : ∀ i ∈ (gateAt C j).inputs, x i=true → y i=true :=
    fun i hi => Bool.le_iff_imp.mp (h i hi)
  apply Bool.le_iff_imp.mpr
  unfold gateEval
  rcases ho with ho | ho
  · rw [ho]
    simp only [GateOp.eval,List.all_map,Function.comp_def,List.all_eq_true]
    exact fun e i hi => hm i hi (e i hi)
  · rw [ho]
    simp only [GateOp.eval,List.any_map,Function.comp_def,List.any_eq_true]
    exact fun ⟨i,hi,e⟩ => ⟨i,hi,hm i hi e⟩

lemma list_weight_zero (x : ℕ→ℕ) (L : List ℕ) (h : (L.map x).sum=0) :
    ∀ a∈L,x a=0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

lemma flow_zero {C : Circuit} {n x j : ℕ} (h : flow C n x j=0) (a : ℕ) (ha : a∈(gateAt C j).inputs) :
    weight C n x a=0 := list_weight_zero _ _ h a ha

def signature (C : Circuit) (n : ℕ) (raw : ℕ→Bool) :=
  (forks C n).filter (fun j => vRun C n raw (n+j)=true)

lemma signature_eval (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (j : ℕ) (hj : j∈forks C n) :
    decide (j∈signature C n raw)=vRun C n raw (n+j) := by
  cases e : vRun C n raw (n+j) <;> simp [signature,hj,e]

lemma freeze_eq {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (raw : ℕ→Bool) :
    ∀ w < n+C.size, fRun C n raw (signature C n raw) w=vRun C n raw w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hl : w<n
    · simp only [vRun_raw C n raw w hl,fRun_raw C n raw _ w hl]
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      rw [e,fRun_gate rb raw _ j hJ]
      by_cases hf : j∈forks C n
      · rw [if_pos hf,signature_eval C n raw j hf]
      · rw [if_neg hf,vRun_gate rb raw j hJ]
        apply g_congr
        intro a ha
        have lt := rb j hJ a ha
        exact ih a (by omega) (by omega)

lemma freeze_agree {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (x y : ℕ→Bool)
    (S : Finset ℕ) (a b : ℕ)
    (hRaw : ∀ i<n, i≠a → i≠b → x i=y i) :
    ∀ w < n+C.size, weight C n a w=0 → weight C n b w=0 → fRun C n x S w=fRun C n y S w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hA hB
    by_cases hl : w<n
    · rw [fRun_raw C n x S w hl,fRun_raw C n y S w hl]
      rw [weight_raw C a w hl] at hA
      rw [weight_raw C b w hl] at hB
      exact hRaw w hl (by intro e; simp [e] at hA) (by intro e; simp [e] at hB)
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      rw [e,fRun_gate rb x S j hJ,fRun_gate rb y S j hJ]
      by_cases hF : j∈forks C n
      · rw [if_pos hF,if_pos hF]
      · rw [if_neg hF,if_neg hF]
        rw [e,weight_gate rb a j hJ,if_neg hF] at hA
        rw [e,weight_gate rb b j hJ,if_neg hF] at hB
        apply g_congr
        intro i hi
        have lt := rb j hJ i hi
        exact ih i (by omega) (by omega) (flow_zero hA i hi) (flow_zero hB i hi)

lemma compare {C : Circuit} {n : ℕ} (rb : ReadsBack n C)
    (op : ∀ g∈C.gates, g.op=.and ∨ g.op=.or)
    (x y : ℕ→Bool) (S : Finset ℕ) (a : ℕ)
    (hRaw : ∀ i<n, i≠a → x i≤y i)
    (hFork : ∀ j∈forks C n, 0 < flow C n a j → j∈S)
    (hShut : ∀ j∈forks C n, gateEval C j (fRun C n y S)≤decide (j∈S)) :
    ∀ w < n+C.size, weight C n a w=0 → vRun C n x w≤fRun C n y S w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hA
    by_cases hl : w<n
    · rw [vRun_raw C n x w hl,fRun_raw C n y S w hl]
      rw [weight_raw C a w hl] at hA
      exact hRaw w hl (by intro e; simp [e] at hA)
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      have ho : (gateAt C j).op=.and ∨ (gateAt C j).op=.or :=
        op _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      have localMono (ha : flow C n a j=0) : gateEval C j (vRun C n x)≤gateEval C j (fRun C n y S) := by
        apply g_mono _ _ _ _ ho
        intro i hi
        have lt := rb j hJ i hi
        exact ih i (by omega) (by omega) (flow_zero ha i hi)
      rw [e,vRun_gate rb x j hJ,fRun_gate rb y S j hJ]
      by_cases hF : j∈forks C n
      · rw [if_pos hF]
        by_cases ha : flow C n a j=0
        · exact (localMono ha).trans (hShut j hF)
        · have inc := hFork j hF (Nat.pos_of_ne_zero ha)
          rw [decide_eq_true inc]
          exact Bool.le_true _
      · rw [if_neg hF]
        rw [e,weight_gate rb a j hJ,if_neg hF] at hA
        exact localMono hA

lemma gate_shut {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (raw : ℕ→Bool) :
    ∀ j∈forks C n, gateEval C j (fRun C n raw (signature C n raw)) ≤ decide (j∈signature C n raw) := by
  intro j hj
  have l := mem_range.mp (mem_filter.mp hj).1
  apply le_of_eq
  rw [signature_eval C n raw j hj,vRun_gate rb raw j l]
  apply g_congr
  intro a ha
  exact freeze_eq rb raw a ((rb j l a ha).trans_le (by omega))

def rawMask {n : ℕ} (i j : Fin n) (w : ℕ) : Bool := decide (w=i.val ∨ w=n+j.val)

lemma raw_init {n : ℕ} (i j : Fin n) :
    List.ofFn (fun u : Fin (n+n) => rawMask i j u.val) = PEqualNP.Represents.oneEach i j := by
  unfold PEqualNP.Represents.oneEach
  apply List.ext_getElem (by simp)
  intro w hl hr
  simp only [List.length_ofFn] at hl
  rw [List.getElem_ofFn]
  by_cases hw : w<n
  · rw [List.getElem_append_left (by simpa using hw),List.getElem_ofFn]
    have ex : w≠n+j.val := by omega
    simp [rawMask,ex,Fin.ext_iff]
  · rw [List.getElem_append_right (by simpa using (show n≤w by omega)),List.getElem_ofFn]
    have ex : w≠i.val := by have := i.isLt; omega
    have eq : (w=i.val ∨ w=n+j.val) ↔ w-n=j.val := by
      rw [or_iff_right ex]
      omega
    simp [rawMask,Fin.ext_iff,eq]

lemma actual_eq {n : ℕ} (C : Circuit) (i j : Fin n) (w : ℕ) :
    vRun C (n+n) (rawMask i j) w=(C.wires (PEqualNP.Represents.oneEach i j)).getD w false := by
  unfold vRun run tape Circuit.wires
  rw [raw_init]

lemma rawR {n : ℕ} (i k : Fin n) (w : ℕ) (hn : w≠i.val) :
    rawMask i k w≤rawMask k k w := by
  apply Bool.le_iff_imp.mpr
  simp [rawMask,hn] <;> tauto

lemma rawC {n : ℕ} (i k : Fin n) (w : ℕ) (hn : w≠n+i.val) :
    rawMask k i w≤rawMask k k w := by
  apply Bool.le_iff_imp.mpr
  simp [rawMask,hn] <;> tauto

def sig {n : ℕ} (C : Circuit) (i : Fin n) := signature C (n+n) (rawMask i i)

def ex {n : ℕ} (C : Circuit) (i : Fin n) :=
  (sig C i).filter (fun j => gateEval C j (fRun C (n+n) (fun _ => false) (sig C i))=false)

lemma exc_has {n : ℕ} {C : Circuit} (rb : ReadsBack (n+n) C) (i : Fin n) (j : ℕ) (hj : j∈ex C i) :
    0 < flow C (n+n) i.val j + flow C (n+n) (n+i.val) j := by
  by_contra! bad
  obtain ⟨hs,base⟩ := mem_filter.mp hj
  have hs' := mem_filter.mp hs
  have l := mem_range.mp (mem_filter.mp hs'.1).1
  have agree : gateEval C j (fRun C (n+n) (rawMask i i) (sig C i)) =
      gateEval C j (fRun C (n+n) (fun _ => false) (sig C i)) := by
    apply g_congr
    intro a ha
    apply freeze_agree rb (rawMask i i) (fun _=>false) (sig C i) i.val (n+i.val)
    · intro v hv h₁ h₂
      simp [rawMask,h₁,h₂]
    · exact (rb j l a ha).trans_le (by omega)
    · apply flow_zero _ a ha; omega
    · apply flow_zero _ a ha; omega
  have ef : gateEval C j (fRun C (n+n) (rawMask i i) (sig C i))=vRun C (n+n) (rawMask i i) (n+n+j) := by
    rw [vRun_gate rb (rawMask i i) j l]
    apply g_congr
    intro a ha
    exact freeze_eq rb _ a ((rb j l a ha).trans_le (by omega))
  rw [ef,hs'.2,base] at agree
  contradiction


end

namespace TreeCode

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

inductive Tree where
  | var (i : Nat)
  | bin (b : Bool) (l r : Tree)

def op (b : Bool) : GateOp := if b then .and else .or
def ev (x : Nat → Bool) : Tree → Bool
  | .var i => x i
  | .bin b l r => if b then ev x l && ev x r else ev x l || ev x r
def leaves : Tree → List Nat
  | .var i => [i]
  | .bin _ l r => leaves l ++ leaves r
def cost : Tree → Nat
  | .var _ => 0
  | .bin _ l r => cost l+cost r+1
def restrict (m : Nat) (T : Tree) := ∀ i∈leaves T, i < m

theorem ev_agree (T : Tree) (x y : Nat → Bool) (h : ∀ i∈leaves T,x i=y i) :
    ev x T = ev y T := by
  induction T with
  | var i => exact h i (by simp [leaves])
  | bin b l r ihl ihr =>
    simp only [ev]
    rw [ihl (fun i hi => h i (List.mem_append_left _ hi)),
      ihr (fun i hi => h i (List.mem_append_right _ hi))]

end TreeCode



noncomputable section

private abbrev Form := Bool ⊕ TreeCode.Tree

private def Form.val (x : Nat → Bool) : Form → Bool
  | .inl b => b
  | .inr t => TreeCode.ev x t

private def Form.terms : Form → List Nat
  | .inl _ => []
  | .inr t => TreeCode.leaves t

private def Form.reads (f : Form) (i : Nat) := f.terms.count i

private def combine (o : Bool) : Form → Form → Form
  | .inl a,.inl b => .inl (if o then a && b else a || b)
  | .inl a,.inr r => if a=o then .inr r else .inl a
  | .inr l,.inl b => if b=o then .inr l else .inl b
  | .inr l,.inr r => .inr (.bin o l r)

private theorem combine_val (o : Bool) (f g : Form) (x : Nat → Bool) :
    (combine o f g).val x = if o then f.val x && g.val x else f.val x || g.val x := by
  cases o <;> cases f with
  | inl f => cases f <;> cases g <;> simp [combine,Form.val]
  | inr f => cases g with
    | inl g => cases g <;> simp [combine,Form.val]
    | inr g => simp [combine,Form.val,TreeCode.ev]

private theorem combine_reads (o : Bool) (f g : Form) (i : Nat) :
    (combine o f g).reads i ≤ f.reads i+g.reads i := by
  cases f with
  | inl f =>
    cases g with
    | inl g => simp [combine,Form.reads,Form.terms]
    | inr g => by_cases h : f=o <;> simp [combine,h,Form.reads,Form.terms]
  | inr f =>
    cases g with
    | inl g => by_cases h : g=o <;> simp [combine,h,Form.reads,Form.terms]
    | inr g => simp [combine,Form.reads,Form.terms,TreeCode.leaves]

private theorem combine_safe (o : Bool) (f g : Form) (P : Nat → Prop)
    (h : ∀ i∈f.terms,P i) (hg : ∀ i∈g.terms,P i) :
    ∀ a∈(combine o f g).terms,P a := by
  rcases f with f | f <;> rcases g with g | g
  · simp [combine,Form.terms]
  · by_cases h' : f=o <;> simp_all [combine,Form.terms]
  · by_cases h' : g=o <;> simp_all [combine,Form.terms]
  · intro i hi
    exact (List.mem_append.mp hi).elim (h i) (hg i)

private def rawForm {n : Nat} (B : Finset (Fin n)) (a : Nat) : Form :=
  if h : a<n then if (⟨a,h⟩ : Fin n) ∈ B then .inr (.var a) else .inl false
  else if h : a-n<n then if (⟨a-n,h⟩ : Fin n) ∈ B then .inr (.var (a-n)) else .inl false
    else .inl false

private theorem raw_safe {n : Nat} (B : Finset (Fin n)) (a : Nat) :
    ∀ j∈(rawForm B a).terms, j<n := by
  unfold rawForm
  split <;> rename_i h
  · split <;> simp_all [Form.terms,TreeCode.leaves]
  · split <;> rename_i ha
    · split <;> simp_all [Form.terms,TreeCode.leaves]
    · simp [Form.terms]

private theorem raw_spec {n : Nat} (B : Finset (Fin n)) (x : Nat → Bool) (a : Nat) :
    (rawForm B a).val x = true ↔ ∃ i ∈ B, x i.val = true ∧ (a=i.val ∨ a=n+i.val) := by
  unfold rawForm
  by_cases h : a<n
  · let j : Fin n := ⟨a,h⟩
    rw [dite_eq_left h]
    change Form.val x (if j ∈ B then .inr (.var a) else .inl false) = true ↔ _
    constructor
    · by_cases hj : j∈B <;> simp [hj,Form.val,TreeCode.ev]
      exact fun h => ⟨j,hj,h,Or.inl rfl⟩
    · rintro ⟨i,hi,hx,he | he⟩
      · have eq : j=i := Fin.ext he
        simp [eq,hi,Form.val,TreeCode.ev,he,hx]
      · omega
  · rw [dite_eq_right h]
    by_cases hf : a-n<n
    · let j : Fin n := ⟨a-n,hf⟩
      rw [dite_eq_left hf]
      change Form.val x (if j ∈ B then .inr (.var (a-n)) else .inl false) = true ↔ _
      constructor
      · by_cases hj : j∈B <;> simp [hj,Form.val,TreeCode.ev]
        exact fun hx => ⟨j,hj,hx,Or.inr (by change a=n+(a-n); omega)⟩
      · rintro ⟨i,hi,hx,he | he⟩
        · omega
        · have he' : a-n=i.val := by omega
          have eq : j=i := Fin.ext he'
          simp [eq,hi,Form.val,TreeCode.ev,he',hx]
    · rw [dite_eq_right hf]
      simp only [Form.val,Bool.false_eq_true,false_iff]
      rintro ⟨i,hi,hx,he | he⟩ <;> omega

private theorem raw_cost {n : Nat} (B : Finset (Fin n)) (a : Nat) (i : Fin n) :
    (rawForm B a).reads i.val ≤ (if a=i.val then 1 else 0)+(if a=n+i.val then 1 else 0) := by
  unfold rawForm
  by_cases ha : a<n
  · rw [dite_eq_left ha]
    split
    · by_cases he : a=i.val <;> simp [Form.reads,Form.terms,TreeCode.leaves,he,eq_comm]
    · simp [Form.reads,Form.terms]
  · rw [dite_eq_right ha]
    split
    · split
      · have eq : a-n=i.val ↔ a=n+i.val := by omega
        by_cases he : a=n+i.val <;> simp [Form.reads,Form.terms,TreeCode.leaves,beq_iff_eq,eq,he,eq_comm]
      · simp [Form.reads,Form.terms]
    · simp [Form.reads,Form.terms]

private def make (o : GateOp) (l : List Form) : Form :=
  combine (decide (o = .and)) (l.headD (.inl false)) (l.getD 1 (.inl false))

private def cut {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) :=
  run (n+n) C (rawForm B) (.inl false) (fun j op v => if j∈forks C (n+n) then .inl (decide (j∈S)) else make op v)

private def cap {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (j : Nat) :=
  make (gateAt C j).op ((gateAt C j).inputs.map (cut C B S))

private theorem cut_gate {n : Nat} {C : Circuit} (rb : ReadsBack (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) {j : Nat} (hj : j<C.size) :
    cut C B S (n+n+j) = if j∈forks C (n+n) then .inl (decide (j∈S)) else cap C B S j :=
  run_gate rb _ _ _ _ hj

private theorem list_two {A : Type} {L : List A} (h : L.length=2) : ∃ a b, L=[a,b] := by
  cases L with
  | nil => cases h
  | cons a L =>
    cases L with
    | nil => cases h
    | cons b t =>
      cases t with
      | nil => exact ⟨a,b,rfl⟩
      | cons c t => simp at h

private theorem make_val (o : GateOp) (lo : o = .and ∨ o = .or) {a b : Form} (x : Nat → Bool) :
    (make o [a,b]).val x = o.eval [a.val x,b.val x] := by
  rcases lo with rfl | rfl <;> simp [make,combine_val,GateOp.eval]

private theorem cap_val {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Nat → Bool) {j : Nat} (hj : j<C.size) :
    (cap C B S j).val x = gateEval C j (fun a => (cut C B S a).val x) := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hj]; exact List.getElem_mem hj
  obtain ⟨a,b,h⟩ := list_two (ha.2.2 _ H)
  unfold cap gateEval
  rw [h]
  exact make_val _ (ha.1 _ H) x

private theorem cut_val {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Nat → Bool) :
    ∀ a<n+n+C.size,
      (cut C B S a).val x = fRun C (n+n) (fun a => (rawForm B a).val x) S a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases h : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ h,fRun_raw _ _ _ _ _ h]
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ,fRun_gate ha.2.1 _ S j hJ]
    split <;> rename_i hj
    · rfl
    · rw [cap_val ha B S x hJ]
      apply g_congr
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem cap_reads {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) {j : Nat} (hj : j<C.size)
    (h : ∀ a∈(gateAt C j).inputs,
      (cut C B S a).reads i.val ≤ weight C (n+n) i.val a+weight C (n+n) (n+i.val) a) :
    (cap C B S j).reads i.val ≤ flow C (n+n) i.val j+flow C (n+n) (n+i.val) j := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hj]; exact List.getElem_mem hj
  obtain ⟨a,b,hE⟩ := list_two (ha.2.2 _ H)
  unfold cap flow
  rw [hE]
  simp only [make,List.map_cons,List.map_nil,List.headD_cons,List.getD_cons_succ,List.getD_cons_zero,List.sum_cons,List.sum_nil,add_zero]
  refine (combine_reads _ _ _ _).trans ?_
  have he := h a (by simp [hE])
  have hw := h b (by simp [hE])
  omega

private theorem cut_reads {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    ∀ a<n+n+C.size,
      (cut C B S a).reads i.val ≤ weight C (n+n) i.val a+weight C (n+n) (n+i.val) a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases h : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ h,weight_raw _ _ _ h,weight_raw _ _ _ h]
      exact raw_cost _ _ _
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ,weight_gate ha.2.1 _ _ hJ,weight_gate ha.2.1 _ _ hJ]
    by_cases hf : j∈forks C (n+n)
    · simp [hf,Form.reads,Form.terms]
    · simp only [ite_eq_right hf]
      apply cap_reads ha B S i hJ
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem cap_safe {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    {B : Finset (Fin n)} {S : Finset Nat} {j : Nat} (hJ : j<C.size)
    (P : Nat → Prop) (h : ∀ a∈(gateAt C j).inputs,∀ i∈(cut C B S a).terms,P i) :
    ∀ a∈(cap C B S j).terms,P a := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ
  obtain ⟨a,b,he⟩ := list_two (ha.2.2 _ H)
  have hl := h a (by simp [he])
  have hr := h b (by simp [he])
  unfold cap
  rw [he]
  change ∀ i∈(combine _ (cut C B S a) (cut C B S b)).terms,P i
  exact combine_safe _ _ _ P hl hr

private theorem cut_safe {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (P : Nat → Prop) (h : ∀ a<n+n,∀ i∈(rawForm B a).terms,P i) :
    ∀ a<n+n+C.size, ∀ i∈(cut C B S a).terms,P i := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases hL : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ hL]
      exact h _ hL
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ]
    split
    · simp [Form.terms]
    · apply cap_safe ha hJ P
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem frozen_mono {C : Circuit} {m : Nat} (hO : PEqualNP.TopForm.IsAO2 m C)
    (a b : Nat → Bool) (S : Finset Nat) (he : ∀ i < m, a i ≤ b i) :
    ∀ i < m+C.size, fRun C m a S i ≤ fRun C m b S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < m
    · rw [fRun_raw _ _ _ _ _ h,fRun_raw _ _ _ _ _ h]
      exact he _ h
    let j := i-m
    have hE : i=m+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [hE,fRun_gate hO.2.1 _ _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ]
    by_cases hr : j∈forks C m
    · simp [hr]
    · simp only [ite_eq_right hr]
      apply g_mono _ _ _ _
      · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      · intro a ha
        have hL := hO.2.1 j hJ a ha
        exact ih a (by omega) (by omega)

private theorem frozen_actual_le {C : Circuit} {m : Nat} (hO : PEqualNP.TopForm.IsAO2 m C)
    (a b : Nat → Bool) (S : Finset Nat) (he : ∀ i < m, a i ≤ b i)
    (hF : ∀ j∈forks C m,gateEval C j (fRun C m b S) ≤ decide (j∈S)) :
    ∀ i < m+C.size, vRun C m a i ≤ fRun C m b S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < m
    · rw [vRun_raw _ _ _ _ h,fRun_raw _ _ _ _ _ h]
      exact he _ h
    let j := i-m
    have hE : i=m+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [hE,vRun_gate hO.2.1 _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ]
    have hh : gateEval C j (vRun C m a) ≤ gateEval C j (fRun C m b S) := by
      apply g_mono _ _ _ _
      · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      · intro a ha
        have hL := hO.2.1 j hJ a ha
        exact ih a (by omega) (by omega)
    by_cases h : j∈forks C m
    · rw [ite_eq_left h]
      exact hh.trans (hF j h)
    · rw [ite_eq_right h]
      exact hh

private theorem prediction {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) (j : Nat) (hj : j∈forks C (n+n)) :
    j∈sig C i ↔ j∈ex C i ∨ gateEval C j (fRun C (n+n) (fun _ => false) (sig C i)) = true := by
  let p := gateEval C j (fRun C (n+n) (fun _ => false) (sig C i))
  have hJ := mem_range.mp (mem_filter.mp hj).1
  constructor
  · intro hm
    cases he : p
    · exact Or.inl (mem_filter.mpr ⟨hm,he⟩)
    · exact Or.inr he
  · rintro (hm | he)
    · exact (mem_filter.mp hm).1
    · have comp : p ≤ gateEval C j (fRun C (n+n) (rawMask i i) (sig C i)) := by
        apply g_mono _ _ _ _
        · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
        · intro a ha
          apply frozen_mono hO _ _ _ (fun _ _ => Bool.false_le _)
          exact (hO.2.1 j hJ a ha).trans_le (by omega)
      have comp' := comp.trans (gate_shut hO.2.1 (rawMask i i) j hj)
      change p ≤ decide (j∈sig C i) at comp'
      change p=true at he
      rw [he] at comp'
      exact of_decide_eq_true (Bool.le_iff_imp.mp comp' rfl)

private theorem exc_signature {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i j : Fin n) : ex C i = ex C j ↔ sig C i = sig C j := by
  constructor
  · intro hE
    have eq : ∀ a<n+n+C.size,
        fRun C (n+n) (fun _ => false) (sig C i) a = fRun C (n+n) (fun _ => false) (sig C j) a := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        intro hb
        by_cases hr : a<n+n
        · rw [fRun_raw _ _ _ _ _ hr,fRun_raw _ _ _ _ _ hr]
        let k := a-(n+n)
        have ea : a=n+n+k := by unfold k; omega
        have hk : k<C.size := by omega
        have eG : gateEval C k (fRun C (n+n) (fun _ => false) (sig C i)) =
            gateEval C k (fRun C (n+n) (fun _ => false) (sig C j)) := by
          apply g_congr
          intro v hv
          have hL := hO.2.1 k hk v hv
          exact ih v (by omega) (by omega)
        rw [ea,fRun_gate hO.2.1 _ _ _ hk,fRun_gate hO.2.1 _ _ _ hk]
        by_cases hF : k∈forks C (n+n)
        · simp only [ite_eq_left hF]
          have he : k∈sig C i ↔ k∈sig C j := by
            rw [prediction hO i k hF,prediction hO j k hF,hE,eG]
          by_cases hh : k∈sig C i
          · simp [hh,he.mp hh]
          · have hn : k∉sig C j := fun hj => hh (he.mpr hj)
            simp [hh,hn]
        · simpa [hF] using eG
    ext a
    by_cases h : a∈forks C (n+n)
    · have hJ := mem_range.mp (mem_filter.mp h).1
      have e := eq (n+n+a) (by omega)
      rw [fRun_gate hO.2.1 _ _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ,
        ite_eq_left h,ite_eq_left h] at e
      exact decide_eq_decide.mp e
    · simp [sig,signature,h]
  · intro h
    unfold ex
    rw [h]

private theorem fibre_charge {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (hT : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (i : Fin n) (S : Finset Nat) (hS : S ⊆ forks C (n+n))
    (hs : Disjoint S (ex C i)) :
    (∑ j∈S, (flow C (n+n) i.val j+flow C (n+n) (n+i.val) j)) +
      (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) +
      (ex C i).card ≤ (pins C).count i.val+(pins C).count (n+i.val) := by
  classical
  let E := ex C i
  let F := forks C (n+n)
  let f (j : Nat) := flow C (n+n) i.val j + flow C (n+n) (n+i.val) j
  have hEF : E⊆F := fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hL := flow_total hO.2.1 ho hT i.val (by have := i.isLt; omega)
  have hR := flow_total hO.2.1 ho hT (n+i.val) (by have := i.isLt; omega)
  have hSum : (∑ j∈F,f j) + (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) =
      (pins C).count i.val+(pins C).count (n+i.val) := by
    simp only [F,f,Finset.sum_add_distrib]
    omega
  have hB : E.card ≤ ∑ j∈E,f j := by
    calc
      _ = ∑ _∈E,(1:Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => exc_has hO.2.1 i j hj)
  have hUnion : (∑ j∈S, f j) + (∑ j∈E, f j) ≤ ∑ j∈F, f j := by
    rw [← Finset.sum_union hs]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hS hEF)
  change (∑ j∈S,f j) + (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) +
    E.card ≤ _
  omega

private theorem term_intro {n : Nat} (B : Finset (Fin n)) (a : Nat) :
    ∀ x ∈ (rawForm B a).terms, ∃ i∈B, x=i.val := by
  unfold rawForm
  split
  · rename_i ha
    split
    · rename_i hb
      simp only [Form.terms,TreeCode.leaves,List.mem_singleton]
      exact fun x hx => ⟨⟨a,ha⟩,hb,hx⟩
    · simp [Form.terms]
  · split
    · rename_i ha
      split
      · rename_i hb
        simp only [Form.terms,TreeCode.leaves,List.mem_singleton]
        exact fun x hx => ⟨⟨a-n,ha⟩,hb,hx⟩
      · simp [Form.terms]
    · simp [Form.terms]

private def any_form : List Form → Form
  | [] => .inl false
  | a::t => combine false a (any_form t)

private theorem any_val (L : List Form) (x : Nat → Bool) :
    (any_form L).val x = true ↔ ∃ a∈L,a.val x = true := by
  induction L with
  | nil => simp [any_form,Form.val]
  | cons a t ih =>
    simp only [any_form,combine_val,ite_eq_right Bool.false_ne_true,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨f,h,he⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨f,Or.inr h,he⟩
    · rintro ⟨f,rfl | hf,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨f,hf,h⟩

private theorem any_count (L : List Form) (i : Nat) :
    (any_form L).reads i ≤ (L.map (fun f => f.reads i)).sum := by
  induction L with
  | nil => simp [any_form,Form.reads,Form.terms]
  | cons a l ih =>
    exact (combine_reads false a (any_form l) i).trans (Nat.add_le_add_left ih _)

private theorem terms_union (o : Bool) (f g : Form) (x : Nat) :
    x ∈ (combine o f g).terms → x∈f.terms ∨ x∈g.terms :=
  combine_safe o f g (fun x => x∈f.terms ∨ x∈g.terms) (fun _ h => Or.inl h) (fun _ h => Or.inr h) x

private theorem any_mem (L : List Form) (x : Nat) (hx : x∈(any_form L).terms) :
    ∃ f∈L,x∈f.terms := by
  induction L with
  | nil => exact False.elim (by simpa [any_form,Form.terms] using hx)
  | cons a L ih =>
    rcases terms_union false a (any_form L) x hx with ha | hL
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨f,hf,he⟩ := ih hL
      exact ⟨f,by simp [hf],he⟩

private theorem list_sum {A : Type} (S : Finset A) (f : A→Nat) :
    (S.toList.map f).sum = ∑ x∈S, f x := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
  rfl

private theorem input_list_agree {n : Nat} (x : Fin n → Bool) (a : Nat) (h : a<n) :
    (List.ofFn x).getD a false = x ⟨a,h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_ofFn]

section Packing

open TreeCode

private def singletonOn (i a : ℕ) : Bool := decide (a=i)
private def pairOn (i j a : ℕ) : Bool := singletonOn i a || singletonOn j a

private def Choices : Tree→Type
  | .var _ => PUnit
  | .bin _ l r => Bool × (Choices l × Choices r)

private noncomputable instance choiceFinite (T : Tree) : Fintype (Choices T) := by
  induction T with
  | var a => exact PUnit.fintype
  | bin b l r hl hr =>
    letI := hl
    letI := hr
    change Fintype (Bool × (Choices l × Choices r))
    infer_instance

private def branch (b u v : Bool) := if b then u&&v else u||v

private def choiceRule (b u v s : Bool) : Prop := b=false ∨ u=v ∨ s=u
private def chargeAt (b u v : Bool) : ℕ := if b=true ∧ u≠v then 1 else 0

private def charge (i : ℕ) : Tree→ℕ
  | .var _ => 0
  | .bin b l r => chargeAt b (ev (singletonOn i) l) (ev (singletonOn i) r)+charge i l+charge i r

private def survives (i : ℕ) : (T : Tree)→Choices T→Prop
  | .var _, _ => True
  | .bin b l r, c =>
    choiceRule b (ev (singletonOn i) l) (ev (singletonOn i) r) c.1 ∧
      survives i l c.2.1 ∧ survives i r c.2.2

private lemma branch_charge : ∀ b u v : Bool, chargeAt b u v+(branch b u v).toNat≤u.toNat+v.toNat := by
  simp only [chargeAt,branch]
  decide +kernel

private lemma leaf_charge (T : Tree) (i : ℕ) :
    charge i T+(ev (singletonOn i) T).toNat≤(leaves T).count i := by
  induction T with
  | var j =>
    by_cases h : j=i <;> simp [charge,ev,singletonOn,leaves,h,eq_comm]
  | bin b l r iL iR =>
    have H := branch_charge b (ev (singletonOn i) l) (ev (singletonOn i) r)
    change charge i (.bin b l r)+(branch b (ev (singletonOn i) l) (ev (singletonOn i) r)).toNat≤_
    simp only [charge,leaves,List.count_append]
    omega

private lemma branch_mix : ∀ b a₁ a₂ b₁ b₂ p₁ p₂ s : Bool,
    choiceRule b a₁ a₂ s → choiceRule b b₁ b₂ s →
    p₁≤(a₁||b₁) → p₂≤(a₂||b₂) →
    branch b p₁ p₂ ≤ (branch b a₁ a₂ || branch b b₁ b₂) := by
  simp only [branch,choiceRule]
  decide +kernel

private lemma mix_bound (T : Tree) (i j : ℕ) (c : Choices T)
    (h₁ : survives i T c) (h₂ : survives j T c) :
    ev (pairOn i j) T ≤ (ev (singletonOn i) T || ev (singletonOn j) T) := by
  induction T with
  | var a => exact le_rfl
  | bin b l r ihL ihR =>
    change Choices (.bin b l r) at c
    obtain ⟨z,x,y⟩ := c
    obtain ⟨h₀,hL,hR⟩ := h₁
    obtain ⟨h₁,hL',hR'⟩ := h₂
    exact branch_mix b _ _ _ _ _ _ z h₀ h₁ (ihL x hL hL') (ihR y hR hR')

private lemma options_count (T : Tree) : Fintype.card (Choices T)=2^cost T := by
  induction T with
  | var a => rfl
  | bin b l r ihL ihR =>
    change Fintype.card (Bool×(Choices l×Choices r))=_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ihL,ihR]
    simp only [cost,pow_succ,pow_add]
    ring

private noncomputable def activeOptions (i : ℕ) (T : Tree) : Finset (Choices T) := by
  classical exact univ.filter (fun c=>survives i T c)

private lemma option_mem (i : ℕ) (T : Tree) (c : Choices T) :
    c∈activeOptions i T ↔ survives i T c := by simp [activeOptions]

private lemma local_mass (b u v : Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card {s : Bool // choiceRule b u v s}*2^chargeAt b u v=2 := by
  classical
  by_cases H : b=true ∧ u≠v
  · have he (s : Bool) : choiceRule b u v s↔s=u := by
      unfold choiceRule
      simp [H.1,H.2]
    rw [chargeAt,if_pos H]
    have M : Fintype.card {s : Bool // choiceRule b u v s}=({u}:Finset Bool).card :=
      Fintype.card_of_subtype _ (by intro s; simpa only [mem_singleton] using (he s).symm)
    rw [M,card_singleton]
    decide
  · have he (s : Bool) : choiceRule b u v s := by
      by_cases eq : b=true
      · exact Or.inr (Or.inl (not_ne_iff.mp (fun e=>H ⟨eq,e⟩)))
      · exact Or.inl (Bool.eq_false_of_not_eq_true eq)
    have M : Fintype.card {s : Bool // choiceRule b u v s}=(univ : Finset Bool).card :=
      Fintype.card_of_subtype _ (by intro s; simp [he])
    rw [chargeAt,if_neg H,M,card_univ,Fintype.card_bool]
    decide

private theorem option_mass (i : ℕ) (T : Tree) :
    (activeOptions i T).card*2^charge i T=2^cost T := by
  classical
  induction T with
  | var a =>
    have E : activeOptions i (.var a)=univ := by ext c; simp [option_mem,survives]
    rw [E,card_univ,options_count,charge,pow_zero,mul_one]
  | bin b l r iL iR =>
    let u := ev (singletonOn i) l
    let v := ev (singletonOn i) r
    let U := {s : Bool // choiceRule b u v s}
    let e : ↥(activeOptions i (.bin b l r)) ≃ U×(↥(activeOptions i l)×↥(activeOptions i r)) :=
      ⟨fun c=>by
        have h := (option_mem i (.bin b l r) c.val).mp c.property
        exact (⟨c.val.1,h.1⟩,⟨c.val.2.1,(option_mem i l _).mpr h.2.1⟩,⟨c.val.2.2,(option_mem i r _).mpr h.2.2⟩),
       fun c=>⟨(c.1.val,c.2.1.val,c.2.2.val),(option_mem i (.bin b l r) _).mpr
          ⟨c.1.property,(option_mem i l _).mp c.2.1.property,(option_mem i r _).mp c.2.2.property⟩⟩,
       by rintro ⟨⟨s,x,y⟩,_⟩; rfl,
       by rintro ⟨⟨s,hs⟩,⟨x,hx⟩,⟨y,hy⟩⟩; rfl⟩
    have c := Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at c
    let q := chargeAt b u v
    have i0 : Fintype.card U*2^q=2 := local_mass b u v
    change (activeOptions i (.bin b l r)).card*2^(q+charge i l+charge i r)=2^(cost l+cost r+1)
    rw [c]
    calc
      _ = (Fintype.card U*2^q)*((activeOptions i l).card*2^charge i l)*
          ((activeOptions i r).card*2^charge i r) := by simp only [pow_add]; ring
      _ = _ := by rw [i0,iL,iR]; simp only [pow_succ,pow_add]; ring

end Packing

namespace Access

def uses (C : Circuit) (x : ℕ) : ℕ :=
  (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count x

theorem read_total (C : Circuit) (n : ℕ) (hf : PEqualNP.TopForm.IsAO2 n C)
    (hw : C.output < n+C.size) :
    ∑ j ∈ range (n+C.size), uses C j = 2*C.size+1 := by
  classical
  let P := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  have PL : P.length=2*C.size+1 := by
    unfold P Circuit.size
    rw [List.length_append,List.length_singleton,List.length_flatMap]
    congr 1
    have H : ∀ G∈C.gates,G.inputs.length=2 := hf.2.2
    rw [show C.gates.map (fun g => g.inputs.length) = C.gates.map (fun _ => 2) from
      List.map_congr_left H]
    simp
    omega
  have all : ∀ j∈P, j<n+C.size := by
    intro j hj
    rcases List.mem_append.mp hj with ha|ha
    · obtain ⟨G,hG,hj⟩ := List.mem_flatMap.mp ha
      obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hG
      have ht : PEqualNP.MetaComplexity.NestedCover.gateAt C k=G :=
        (List.getD_eq_getElem _ _ hk).trans eq
      have e := hf.2.1 k hk j (ht.symm ▸ hj)
      change k < C.size at hk
      omega
    · exact List.mem_singleton.mp ha ▸ hw
  have sub : P.toFinset ⊆ range (n+C.size) := fun j hj =>
    mem_range.mpr (all j (List.mem_toFinset.mp hj))
  have e : ∑ j ∈ P.toFinset, P.count j = ∑ j ∈ range (n+C.size), P.count j :=
    sum_subset sub (fun j _ h => List.count_eq_zero.mpr (fun e => h (List.mem_toFinset.mpr e)))
  exact e.symm.trans ((List.sum_toFinset_count_eq_length P).trans PL)

theorem raw_total (C : Circuit) (n : ℕ) (hf : PEqualNP.TopForm.IsAO2 n C)
    (hw : C.output < n+C.size) (trim : ∀ j : Fin C.size, 0 < uses C (n+j.val)) :
    (∑ i : Fin n, uses C i.val) +
      ∑ j : Fin C.size, (uses C (n+j.val)-1) = C.size+1 := by
  have h := read_total C n hf hw
  rw [sum_range_add,← Fin.sum_univ_eq_sum_range (uses C),← Fin.sum_univ_eq_sum_range (fun i => uses C (n+i))] at h
  have A : ∑ j : Fin C.size, uses C (n+j.val) =
      (∑ j : Fin C.size, (uses C (n+j.val)-1))+C.size := by
    have Q (j : Fin C.size) : uses C (n+j.val) = (uses C (n+j.val)-1)+1 := by
      have := trim j
      omega
    calc
      _ = ∑ j : Fin C.size, ((uses C (n+j.val)-1)+1) := sum_congr rfl (fun j _ => Q j)
      _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,Nat.cast_id]
  omega

end Access

private def Reads {n : ℕ} (C : Circuit) (i : Fin n) :=
  (pins C).count i.val+(pins C).count (n+i.val)

private def ZeroSet {n : ℕ} (A : Fin n → Fin n → Bool) (B : Finset (Fin n)) :=
  ∀ i∈B, ∀ j∈B, A i j=false

private theorem ex_le {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (i : Fin n) : (ex C i).card≤Reads C i := by
  have h := fibre_charge hAO ho trim i ∅ (empty_subset _) (disjoint_empty_left _)
  unfold Reads
  omega

private theorem local_form {n : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i, A i i=false)
    (B : Finset (Fin n)) (P : Finset ℕ) (he : ∀ i∈B, ex C i=P)
    (hne : B.Nonempty) :
    ∃ F : Form,
      (∀ i∈B, F.val (singletonOn i.val)=false) ∧
      (∀ i∈B, ∀ j∈B, A i j=true → F.val (pairOn i.val j.val)=true) ∧
      ∀ i∈B, F.reads i.val≤Reads C i-P.card := by
  classical
  obtain ⟨a,ha⟩ := hne
  let S := sig C a
  let K := forks C (n+n) \ S
  let Q := cut C B S C.output :: K.toList.map (cap C B S)
  let F := any_form Q
  have rb := hAO.2.1
  have same (i : Fin n) (hi : i∈B) : S=sig C i :=
    (exc_signature hAO a i).mp ((he a ha).trans (he i hi).symm)
  have hK : K⊆forks C (n+n) := sdiff_subset
  have inside (j : ℕ) (hj : j∈K) : j<C.size := mem_range.mp (mem_filter.mp (hK hj)).1
  have cap_run (x : ℕ→Bool) (j : ℕ) (hj : j∈K) :
      (cap C B S j).val x =
        gateEval C j (fRun C (n+n) (fun a => (rawForm B a).val x) S) := by
    have J := inside j hj
    rw [cap_val hAO B S x J]
    apply g_congr
    intro v hv
    exact cut_val hAO B S x v ((rb j J v hv).trans_le (by omega))
  have act (i j : Fin n) : vRun C (n+n) (rawMask i j) C.output=A i j :=
    (actual_eq C i j C.output).trans (hm i j)
  have raw_hit (x : ℕ→Bool) (w : ℕ) :
      (rawForm B w).val x=true ↔ ∃ i∈B, x i.val=true ∧ (w=i.val ∨ w=n+i.val) := by
    exact raw_spec B x w
  refine ⟨F,?_,?_,?_⟩
  · intro i hi
    let x := singletonOn i.val
    let r := fun w => (rawForm B w).val x
    have agrees (w : ℕ) (hw : w<n+n) : r w≤rawMask i i w := by
      apply Bool.le_iff_imp.mpr
      intro h
      obtain ⟨j,_,hj,hwj⟩ := (raw_hit x w).mp h
      have e : j=i := Fin.ext (of_decide_eq_true hj)
      exact decide_eq_true (e ▸ hwj)
    have comp := frozen_mono hAO r (rawMask i i) S agrees
    apply Bool.eq_false_of_not_eq_true
    intro h
    obtain ⟨g,hg,hG⟩ := (any_val Q x).mp h
    rcases List.mem_cons.mp hg with eq | hg
    · subst g
      have hL := comp C.output ho
      have e : fRun C (n+n) (rawMask i i) S C.output=false := by
        rw [same i hi]
        change fRun C (n+n) (rawMask i i) (signature C (n+n) (rawMask i i)) C.output=false
        rw [freeze_eq rb _ _ ho,act,hd]
      rw [e] at hL
      have h' := cut_val hAO B S x C.output ho
      rw [hG] at h'
      rw [←h'] at hL
      exact (by decide : ¬(true:Bool)≤false) hL
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      have hJ : j∈K := by simpa using hj
      obtain ⟨hFork,hNot⟩ := mem_sdiff.mp hJ
      have hJ' := inside j hJ
      have hM : gateEval C j (fRun C (n+n) r S)≤gateEval C j (fRun C (n+n) (rawMask i i) S) := by
        apply g_mono _ _ _ _
        · exact hAO.1 _ (by rw [gate_at_eq C j hJ']; exact List.getElem_mem hJ')
        · intro w hw
          exact comp w ((rb j hJ' w hw).trans_le (by omega))
      rw [cap_run x j hJ] at hG
      rw [hG,same i hi] at hM
      have H := hM.trans (gate_shut rb (rawMask i i) j hFork)
      exact hNot (by
        rw [same i hi]
        exact of_decide_eq_true (Bool.le_iff_imp.mp H rfl))
  · intro i hi j hj hTrue
    let x := pairOn i.val j.val
    let r := fun w => (rawForm B w).val x
    by_contra h
    have no := fun h' => h ((any_val Q x).mpr h')
    have agrees (w : ℕ) (hw : w<n+n) : rawMask i j w≤r w := by
      apply Bool.le_iff_imp.mpr
      simp only [rawMask,decide_eq_true_eq]
      rintro (h | h)
      · exact (raw_hit x w).mpr ⟨i,hi,by simp [x,pairOn,singletonOn],Or.inl h⟩
      · exact (raw_hit x w).mpr ⟨j,hj,by simp [x,pairOn,singletonOn],Or.inr h⟩
    have shut (j : ℕ) (hj : j∈forks C (n+n)) :
        gateEval C j (fRun C (n+n) r S)≤decide (j∈S) := by
      by_cases hs : j∈S
      · simp [hs]
      · have hJ : j∈K := mem_sdiff.mpr ⟨hj,hs⟩
        have FJ : cap C B S j∈Q := List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨j,by simpa using hJ,rfl⟩)
        have hf : (cap C B S j).val x=false :=
          Bool.eq_false_of_not_eq_true (fun h=>no ⟨_,FJ,h⟩)
        rw [cap_run x j hJ] at hf
        rw [hf]
        exact Bool.false_le _
    have H := frozen_actual_le hAO (rawMask i j) r S agrees shut C.output ho
    rw [act,hTrue] at H
    exact no ⟨_,by simp [Q],(cut_val hAO B S x _ ho).trans (Bool.le_iff_imp.mp H rfl)⟩
  · intro i hi
    have hd : Disjoint K (ex C i) := disjoint_left.mpr fun j hj hk =>
      (mem_sdiff.mp hj).2 ((same i hi).symm ▸ (mem_filter.mp hk).1)
    have hQ := fibre_charge hAO ho trim i K hK hd
    have hCap (j : ℕ) (hj : j∈K) :
        (cap C B S j).reads i.val≤flow C (n+n) i.val j+flow C (n+n) (n+i.val) j := by
      have J := inside j hj
      exact cap_reads hAO B S i J fun a ha=>cut_reads hAO B S i a ((rb j J a ha).trans_le (by omega))
    have hF := any_count Q i.val
    simp only [Q,List.map_cons,List.map_map,List.sum_cons,Function.comp_apply,list_sum] at hF
    have hl := cut_reads hAO B S i _ ho
    have hr := sum_le_sum hCap
    change F.reads i.val≤(cut C B S C.output).reads i.val+∑ j∈K,(cap C B S j).reads i.val at hF
    unfold Reads
    rw [←he i hi]
    omega

private theorem fibre_mass {n z : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i, A i i=false)
    (hz : ∀ I, ZeroSet A I → I.card≤z)
    (Q : ℕ) (B : Finset (Fin n)) (P : Finset ℕ) (q : ∀ i∈B,Reads C i≤Q)
    (he : ∀ i∈B, ex C i=P) :
    (∑ i∈B,2^(Q-Reads C i))≤z*2^(Q-P.card) := by
  classical
  by_cases hB : B.Nonempty
  · have ep (i : Fin n) (hi : i∈B) : P.card≤Reads C i := by
      rw [←he i hi]
      exact ex_le hAO ho trim i
    obtain ⟨F,hs,hp,hr⟩ := local_form hAO ho trim hm hd B P he hB
    cases F with
    | inl b =>
      obtain ⟨i,hi⟩ := hB
      have bf : b=false := hs i hi
      have bnd : B.card≤z := hz B (by
        intro i hi j hj
        apply Bool.eq_false_of_not_eq_true
        intro ht
        have h : b=true := hp i hi j hj ht
        simp [bf] at h)
      calc
        _ ≤ ∑ _∈B,2^(Q-P.card) := sum_le_sum (fun i hi =>
          Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (ep i hi) _))
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ bnd
    | inr T =>
      let W (i : Fin n) := activeOptions i.val T
      have wbound : (∑ i∈B,(W i).card)≤z*2^TreeCode.cost T := by
        calc
          _ = ∑ i∈B,∑ c : Choices T, if c∈W i then 1 else 0 := by simp
          _ = ∑ c : Choices T,∑ i∈B, if c∈W i then 1 else 0 := sum_comm
          _ ≤ ∑ _ : Choices T,z := by
            apply sum_le_sum
            intro c _
            simp only [sum_boole,Nat.cast_id]
            apply hz
            intro i hi j hj
            obtain ⟨hi,hi'⟩ := mem_filter.mp hi
            obtain ⟨hj,hj'⟩ := mem_filter.mp hj
            have H := mix_bound T i.val j.val c ((option_mem _ _ _).mp hi') ((option_mem _ _ _).mp hj')
            have h1 : TreeCode.ev (singletonOn i.val) T=false := hs i hi
            have h2 : TreeCode.ev (singletonOn j.val) T=false := hs j hj
            apply Bool.eq_false_of_not_eq_true
            intro h
            have h3 : TreeCode.ev (pairOn i.val j.val) T=true := hp i hi j hj h
            rw [h1,h2,h3] at H
            exact (by decide : ¬(true:Bool)≤(false||false)) H
          _ = _ := by simp [options_count,nsmul_eq_mul,mul_comm]
      have earn (i : Fin n) (hi : i∈B) :
          2^(Q-Reads C i)*2^TreeCode.cost T≤(W i).card*2^(Q-P.card) := by
        have hc : charge i.val T≤Reads C i-P.card :=
          (Nat.le_add_right _ _).trans ((leaf_charge T i.val).trans (hr i hi))
        have hcap := q i hi
        have heq := ep i hi
        rw [←option_mass i.val T]
        calc
          _ = (W i).card*2^(Q-Reads C i+charge i.val T) := by
            simp only [pow_add]
            dsimp [W]
            ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have H : (∑ i∈B,2^(Q-Reads C i))*2^TreeCode.cost T≤(z*2^(Q-P.card))*2^TreeCode.cost T := by
        calc
          _ = ∑ i∈B,2^(Q-Reads C i)*2^TreeCode.cost T := sum_mul ..
          _ ≤ ∑ i∈B,(W i).card*2^(Q-P.card) := sum_le_sum earn
          _ = (∑ i∈B,(W i).card)*2^(Q-P.card) := by rw [sum_mul]
          _ ≤ (z*2^TreeCode.cost T)*2^(Q-P.card) := Nat.mul_le_mul_right _ wbound
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right H (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hB]
    simp

private def wireSide {n : ℕ} (b : Bool) (i : Fin n) := if b then n+i.val else i.val

private def outlets {n : ℕ} (C : Circuit) (b : Bool) (i : Fin n) :=
  (forks C (n+n)).filter (fun j => 0 < flow C (n+n) (wireSide b i) j)

private def cover {n : ℕ} (C : Circuit) (b : Bool) (i : Fin n) :=
  weight C (n+n) (wireSide b i) C.output=0 ∧ outlets C b i⊆sig C i

private def smallCover {n : ℕ} (C : Circuit) (r : ℕ) (i : Fin n) :=
  ∃ b : Bool, (pins C).count (wireSide b i)≤r ∧ cover C b i

private theorem wireSide_lt {n : ℕ} (b : Bool) (i : Fin n) : wireSide b i<n+n := by
  have := i.isLt
  cases b <;> simp [wireSide] <;> omega

private theorem outlet_count {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (b : Bool) (i : Fin n) :
    (outlets C b i).card≤(pins C).count (wireSide b i) := by
  have h := flow_total hAO.2.1 ho trim (wireSide b i) (wireSide_lt b i)
  have H : (outlets C b i).card≤∑ j∈forks C (n+n),flow C (n+n) (wireSide b i) j :=
    calc
      _ = ∑ _∈outlets C b i, (1:ℕ) := by simp
      _ ≤ ∑ j∈outlets C b i,flow C (n+n) (wireSide b i) j :=
        sum_le_sum (fun j hj=>(mem_filter.mp hj).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

private theorem same_outlets {n : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i, A i i=false)
    (b : Bool) (i j : Fin n) (hi : cover C b i) (hj : cover C b j)
    (same : outlets C b i=outlets C b j) :
    A i j=false := by
  cases b with
  | false =>
    have hF (k : ℕ) (hk : k∈forks C (n+n)) (h : 0 < flow C (n+n) i.val k) : k∈sig C j := by
      apply hj.2
      rw [←same]
      exact mem_filter.mpr ⟨hk,h⟩
    have H := compare hAO.2.1 hAO.1 (rawMask i j) (rawMask j j) (sig C j) i.val
      (fun k _ hk=>rawR i j k hk) hF (gate_shut hAO.2.1 (rawMask j j)) C.output ho hi.1
    change vRun C (n+n) (rawMask i j) C.output≤
      fRun C (n+n) (rawMask j j) (signature C (n+n) (rawMask j j)) C.output at H
    rw [freeze_eq hAO.2.1 _ _ ho,actual_eq,actual_eq] at H
    change C.eval (PEqualNP.Represents.oneEach i j)≤C.eval (PEqualNP.Represents.oneEach j j) at H
    rw [hm i j,hm j j,hd] at H
    exact le_antisymm H (Bool.false_le _)
  | true =>
    have hF (k : ℕ) (hk : k∈forks C (n+n)) (h : 0 < flow C (n+n) (n+j.val) k) : k∈sig C i := by
      apply hi.2
      rw [same]
      exact mem_filter.mpr ⟨hk,h⟩
    have H := compare hAO.2.1 hAO.1 (rawMask i j) (rawMask i i) (sig C i) (n+j.val)
      (fun k _ hk=>rawC j i k hk) hF (gate_shut hAO.2.1 (rawMask i i)) C.output ho hj.1
    change vRun C (n+n) (rawMask i j) C.output≤
      fRun C (n+n) (rawMask i i) (signature C (n+n) (rawMask i i)) C.output at H
    rw [freeze_eq hAO.2.1 _ _ ho,actual_eq,actual_eq] at H
    change C.eval (PEqualNP.Represents.oneEach i j)≤C.eval (PEqualNP.Represents.oneEach i i) at H
    rw [hm i j,hm i i,hd] at H
    exact le_antisymm H (Bool.false_le _)

private theorem bridge_occ {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (a : ℕ) :
    let G : Covered.Net := ⟨n+n,C,hAO,ho⟩
    ∀ w<n+n+C.size, weight C (n+n) a w=Covered.occ a (Covered.read G w) := by
  intro G w
  induction w using Nat.strong_induction_on with
  | ind w IH =>
    intro hw
    by_cases h : w<n+n
    · rw [weight_raw C a w h,Covered.read_raw G w h]
      rfl
    · let j := w-(n+n)
      have he : w=n+n+j := by omega
      have hj : j<C.size := by omega
      rw [he,weight_gate hAO.2.1 a j hj]
      by_cases hf : j∈forks C (n+n)
      · rw [if_pos hf,Covered.read_shared G j hf]
        rfl
      · rw [if_neg hf,Covered.read_gate G j hj hf,Covered.make,Covered.occ_bin]
        have hh := Covered.lr_lt G j hj
        change Covered.ll G j<n+n+j ∧ Covered.rr G j<n+n+j at hh
        unfold flow
        rw [Covered.inputs_two G j hj]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        rw [IH _ (by omega) (by omega),IH _ (by omega) (by omega)]

private theorem bridge_allowed {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (b : Bool) (i : Fin n)
    (h : cover C (!b) i) (hr : (pins C).count (wireSide b i)≤1) :
    Covered.Allowed C b i := by
  let G : Covered.Net := ⟨n+n,C,hAO,ho⟩
  let a := wireSide (!b) i
  have e (j : ℕ) (hj : j∈forks C (n+n)) : j∈Covered.sig C i ↔ j∈sig C i := by
    constructor
    · intro h
      exact mem_filter.mpr ⟨hj,(actual_eq C i i _).trans (mem_filter.mp h).2⟩
    · intro h
      exact mem_filter.mpr ⟨hj,(actual_eq C i i _).symm.trans (mem_filter.mp h).2⟩
  have hr' : Covered.rowIndex b i = wireSide b i := rfl
  have hc' : Covered.colIndex b i=a := by cases b <;> rfl
  refine ⟨by simpa only [hr',Covered.pinList,pins] using hr,?_,?_⟩
  · rw [hc',Covered.read_mark G a C.output ho,←bridge_occ hAO ho a _ ho]
    exact decide_eq_false (by rw [h.1]; exact Nat.lt_irrefl _)
  · rw [hc']
    intro j hj
    obtain ⟨hjF,hp⟩ := (Covered.own_iff G a j).mp hj
    apply (e j hjF).mpr
    apply h.2
    apply mem_filter.mpr
    refine ⟨hjF,?_⟩
    have hJ : j<C.size := mem_range.mp (mem_filter.mp hjF).1
    have hh := Covered.lr_lt G j hJ
    change Covered.ll G j<n+n+j ∧ Covered.rr G j<n+n+j at hh
    unfold flow
    rw [Covered.inputs_two G j hJ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [bridge_occ hAO ho a _ (by omega),bridge_occ hAO ho a _ (by omega)]
    simpa only [Covered.make,Covered.occ_bin] using hp

private theorem split_cover {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (i : Fin n) :
    ((ex C i).card=Reads C i → cover C false i ∧ cover C true i) ∧
    (3≤(ex C i).card → Reads C i≤4 →
      smallCover C 2 i ∨ ∃ b : Bool,Covered.Allowed C b i) := by
  let K := forks C (n+n) \ ex C i
  let loss (b : Bool) :=
    (∑ j∈K,flow C (n+n) (wireSide b i) j) +
      weight C (n+n) (wireSide b i) C.output
  have cost : loss false+loss true+(ex C i).card≤Reads C i := by
    have H := fibre_charge hAO ho trim i K sdiff_subset disjoint_sdiff_self_left
    rw [sum_add_distrib] at H
    change (∑ j∈K,flow C (n+n) i.val j)+(∑ j∈K,flow C (n+n) (n+i.val) j)+
      _+(ex C i).card≤Reads C i at H
    unfold loss wireSide
    simp only [Bool.false_eq_true,if_false,if_true]
    omega
  have cov (b : Bool) (h : loss b=0) : cover C b i := by
    change (∑ j∈K,flow C (n+n) (wireSide b i) j) +
      weight C (n+n) (wireSide b i) C.output=0 at h
    refine ⟨by omega,?_⟩
    intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    by_cases he : j∈ex C i
    · exact (mem_filter.mp he).1
    · have hK : j∈K := mem_sdiff.mpr ⟨hj,he⟩
      have hl := single_le_sum (f:=flow C (n+n) (wireSide b i)) (fun _ _=>Nat.zero_le _) hK
      omega
  refine ⟨fun h=>⟨cov false (by omega),cov true (by omega)⟩,?_⟩
  intro lo hi
  have le : loss false+loss true≤1 := by omega
  have total (b : Bool) : (pins C).count (wireSide b i)+(pins C).count (wireSide (!b) i)=Reads C i := by
    cases b <;> simp [wireSide,Reads,add_comm]
  have step (b : Bool) (he : loss b=0) : smallCover C 2 i ∨ ∃ b' : Bool,Covered.Allowed C b' i := by
    by_cases h : (pins C).count (wireSide b i)≤2
    · exact Or.inl ⟨b,h,cov b he⟩
    · have h' : (pins C).count (wireSide (!b) i)≤1 := by have := total b; omega
      have hC : cover C (!(!b)) i := by simpa using cov b he
      exact Or.inr ⟨!b,bridge_allowed hAO ho (!b) i hC h'⟩
  by_cases h : loss false=0
  · exact step false h
  · exact step true (by omega)

private theorem colorBound {n z : ℕ} {A : Fin n→Fin n→Bool}
    (hz : ∀ I, ZeroSet A I → I.card≤z)
    (B : Finset (Fin n)) {α : Type} [DecidableEq α] (D : Finset α) (color : Fin n→α)
    (mem : ∀ i∈B,color i∈D)
    (zero : ∀ i∈B,∀ j∈B,color i=color j→A i j=false) : B.card≤z*D.card := by
  classical
  rw [card_eq_sum_ones,←sum_fiberwise_of_maps_to mem]
  calc
    _ ≤ ∑ _∈D,z := by
      apply sum_le_sum
      intro c _
      simp only [sum_const,nsmul_eq_mul,mul_one]
      apply hz
      intro i hi j hj
      exact zero i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

private theorem smaller_bound {n z : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i,A i i=false)
    (hz : ∀ I,ZeroSet A I → I.card≤z)
    (r : ℕ) (B : Finset (Fin n)) (cond : ∀ i∈B,smallCover C r i) :
    B.card≤(2*z)*∑ j∈range (r+1),(forks C (n+n)).card.choose j := by
  classical
  let F := forks C (n+n)
  let b (i : Fin n) := if h : i∈B then Classical.choose (cond i h) else false
  let Q := (range (r+1)).biUnion F.powersetCard
  let D := (univ : Finset Bool)×ˢQ
  let color (i : Fin n) := (b i,outlets C (b i) i)
  have spec (i : Fin n) (hi : i∈B) : (pins C).count (wireSide (b i) i)≤r ∧ cover C (b i) i := by
    simpa only [b,dif_pos hi] using Classical.choose_spec (cond i hi)
  have H := colorBound hz B D color (by
    intro i hi
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    exact mem_biUnion.mpr ⟨(outlets C (b i) i).card,
      mem_range.mpr (by have := (outlet_count hAO ho trim (b i) i).trans (spec i hi).1; omega),
      mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩) (by
    intro i hi j hj he
    have he₁ : b i=b j := congrArg Prod.fst he
    have he₂ : outlets C (b i) i=outlets C (b j) j := congrArg Prod.snd he
    rw [←he₁] at he₂
    exact same_outlets hAO ho hm hd (b i) i j (spec i hi).2
      (he₁.symm ▸ (spec j hj).2) he₂)
  have hc : Q.card≤∑ j∈range (r+1),F.card.choose j := by
    simpa only [Q,card_powersetCard] using (card_biUnion_le (s:=range (r+1)) (t:=F.powersetCard))
  change B.card≤z*((univ : Finset Bool)×ˢQ).card at H
  rw [card_product,card_univ,Fintype.card_bool,←mul_assoc,mul_comm z 2] at H
  exact H.trans (Nat.mul_le_mul_left _ hc)

private theorem bounded_outlets {n z : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i,A i i=false)
    (hz : ∀ I,ZeroSet A I → I.card≤z) :
    (univ.filter (fun i : Fin n=>∃ b,Covered.Allowed C b i)).card≤
      (2*z)*(1+2*(Covered.excess (n+n) C+2*(forks C (n+n)).card)) := by
  classical
  let G : Covered.Net := ⟨n+n,C,hAO,ho⟩
  let B (b : Bool) := univ.filter (fun i : Fin n=>Covered.Allowed C b i)
  have lb (b : Bool) : (B b).card≤z*Covered.cap G := by
    obtain ⟨col,hc⟩ := Covered.coloring C A hAO ho hm hd b
    have H := colorBound hz (B b) univ col (fun _ _=>mem_univ _) (by
      intro i hi j hj h
      exact (hc i (mem_filter.mp hi).2 j (mem_filter.mp hj).2 h).1)
    simpa only [card_univ,Fintype.card_fin,G] using H
  have same : univ.filter (fun i : Fin n=>∃ b,Covered.Allowed C b i)=B false∪B true := by
    ext i
    simp only [B,mem_filter,mem_union,mem_univ,true_and]
    constructor
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  rw [same]
  exact (card_union_le _ _).trans (by
    calc
      _ ≤ z*Covered.cap G+z*Covered.cap G := Nat.add_le_add (lb false) (lb true)
      _ = _ := by
        change z*(1+2*(Covered.excess (n+n) C+2*(forks C (n+n)).card))+
          z*(1+2*(Covered.excess (n+n) C+2*(forks C (n+n)).card))=_
        ring)

private theorem ordinary_mass {n z : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i,A i i=false)
    (hz : ∀ I,ZeroSet A I → I.card≤z)
    (Q : ℕ) (B : Finset (Fin n)) (q : ∀ i∈B,Reads C i≤Q)
    (hE : ∀ i∈B,(ex C i).card≤2) :
    (∑ i∈B,2^(Q-Reads C i))≤
      z*(∑ j∈range 3,(forks C (n+n)).card.choose j*2^(Q-j)) := by
  classical
  let F := forks C (n+n)
  let w (i : Fin n) := (2:ℕ)^(Q-Reads C i)
  let T (j : ℕ) := B.filter (fun i=>(ex C i).card=j)
  have hT (i : Fin n) (hi : i∈B) : (ex C i).card∈range 3 := mem_range.mpr (Nat.lt_succ_of_le (hE i hi))
  have hBound (j : ℕ) : (∑ i∈T j,w i)≤z*(F.card.choose j*2^(Q-j)) := by
    have hP (i : Fin n) (hi : i∈T j) : ex C i∈F.powersetCard j :=
      mem_powersetCard.mpr ⟨(filter_subset _ _).trans (filter_subset _ _),(mem_filter.mp hi).2⟩
    rw [←sum_fiberwise_of_maps_to hP]
    calc
      _ ≤ ∑ _∈F.powersetCard j,z*2^(Q-j) := by
        apply sum_le_sum
        intro P hP
        rw [←(mem_powersetCard.mp hP).2]
        apply fibre_mass hAO ho trim hm hd hz Q _ P
        · intro i hi
          exact q i (mem_filter.mp (mem_filter.mp hi).1).1
        · intro i hi
          exact (mem_filter.mp hi).2
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_powersetCard,Nat.cast_id]; ring
  change (∑ i∈B,w i)≤_
  rw [←sum_fiberwise_of_maps_to hT,mul_sum]
  exact sum_le_sum (fun j _=>hBound j)

private theorem exact_budget {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val)) :
    (∑ i : Fin n,Reads C i)+Covered.excess (n+n) C=C.size+1 := by
  have h := Access.raw_total C (n+n) hAO ho trim
  rw [Fin.sum_univ_eq_sum_range (Access.uses C),
    Fin.sum_univ_eq_sum_range (fun j=>Access.uses C (n+n+j)-1),sum_range_add] at h
  unfold Reads Covered.excess
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i=>(pins C).count i),
    Fin.sum_univ_eq_sum_range (fun i=>(pins C).count (n+i))]
  exact h

private theorem low_mass {n z : ℕ} {A : Fin n → Fin n → Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i,A i i=false)
    (hz : ∀ I,ZeroSet A I → I.card≤z) :
    let f := (forks C (n+n)).card
    (∑ i∈univ.filter (fun i : Fin n=>Reads C i≤3),(5-Reads C i)) ≤ z*(24+12*f+4*f.choose 2) := by
  classical
  intro f
  let L := univ.filter (fun i : Fin n=>Reads C i≤3)
  let O := L.filter (fun i=>(ex C i).card≤2)
  let M := L.filter (fun i=>¬(ex C i).card≤2)
  have hs (i : Fin n) (hi : i∈M) : (ex C i).card=3 ∧ Reads C i=3 := by
    have le := ex_le hAO ho trim i
    have h := (mem_filter.mp hi).2
    have hq := (mem_filter.mp (mem_filter.mp hi).1).2
    omega
  have small (i : Fin n) (hi : i∈M) : smallCover C 1 i := by
    obtain ⟨e,r⟩ := hs i hi
    obtain ⟨hl,hr⟩ := (split_cover hAO ho trim i).1 (e.trans r.symm)
    by_cases h : (pins C).count i.val≤1
    · exact ⟨false,h,hl⟩
    · exact ⟨true,by change (pins C).count (n+i.val)≤1; unfold Reads at r; omega,hr⟩
  have bM := smaller_bound hAO ho trim hm hd hz 1 M small
  have bO := ordinary_mass hAO ho trim hm hd hz 3 O
    (fun _ h=>(mem_filter.mp (mem_filter.mp h).1).2) (fun _ h=>(mem_filter.mp h).2)
  change (∑ i∈L,(5-Reads C i))≤_
  rw [←sum_filter_add_sum_filter_not L (fun i=>(ex C i).card≤2) (fun i=>5-Reads C i)]
  change (∑ i∈O,(5-Reads C i))+(∑ i∈M,(5-Reads C i))≤_
  have O_le : (∑ i∈O,(5-Reads C i))≤2*(∑ i∈O,2^(3-Reads C i)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (mem_filter.mp (mem_filter.mp hi).1).2
    have h' : Reads C i=0 ∨ Reads C i=1 ∨ Reads C i=2 ∨ Reads C i=3 := by omega
    rcases h' with h | h | h | h <;> rw [h] <;> decide
  have M_eq : (∑ i∈M,(5-Reads C i))=2*M.card := by
    calc
      _ = ∑ _∈M,(2:ℕ) := sum_congr rfl (fun i hi=>by rw [(hs i hi).2])
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  change M.card≤2*z*∑ j∈range (1+1),f.choose j at bM
  change (∑ i∈O,2^(3-Reads C i))≤z*(∑ j∈range 3,f.choose j*2^(3-j)) at bO
  simp only [sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right] at bO bM
  rw [M_eq]
  calc
    _ ≤ 2*(z*(0+1*2^(3-0)+f*2^(3-1)+f.choose 2*2^(3-2)))+
        2*(2*z*(0+1+f)) := Nat.add_le_add (O_le.trans (Nat.mul_le_mul_left _ bO)) (Nat.mul_le_mul_left _ bM)
    _ ≤ _ := by
      have H : 2*(z*(0+1*2^(3-0)+f*2^(3-1)+f.choose 2*2^(3-2)))+
          2*(2*z*(0+1+f))=z*(20+12*f+4*f.choose 2) := by norm_num; ring
      rw [H]
      exact Nat.mul_le_mul_left z (by omega)

theorem final_bound {n z h : ℕ} {A : Fin n→Fin n→Bool} {C : Circuit}
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents A C) (hd : ∀ i,A i i=false)
    (hz : ∀ I,ZeroSet A I → I.card≤z) (zpos : 1≤z) (hb : C.size+1≤4*n+h) :
    let f := (forks C (n+n)).card
    n≤z*(20+18*f+6*f.choose 2)+4*z*(z*(24+12*f+4*f.choose 2)+h) := by
  classical
  intro f
  let L := univ.filter (fun i : Fin n=>Reads C i≤3)
  let H := univ.filter (fun i : Fin n=>5≤Reads C i)
  let O := univ.filter (fun i : Fin n=>Reads C i=4 ∧ (ex C i).card≤2)
  let S := univ.filter (fun i : Fin n=>smallCover C 2 i)
  let T := univ.filter (fun i : Fin n=>∃ b,Covered.Allowed C b i)
  let e := Covered.excess (n+n) C
  let D := ∑ i∈L,(4-Reads C i)
  have weights (i : Fin n) : 4+(if 5≤Reads C i then 1 else 0) ≤
      Reads C i+if Reads C i≤3 then 4-Reads C i else 0 := by split <;> split <;> omega
  have w := sum_le_sum (s:=univ) (fun i _=>weights i)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_boole,Nat.cast_id] at w
  rw [←sum_filter,mul_comm n] at w
  change 4*n+H.card≤(∑ i : Fin n,Reads C i)+D at w
  have balance := exact_budget hAO ho trim
  change (∑ i : Fin n,Reads C i)+e=_ at balance
  have exBudget : H.card+e≤D+h := by omega
  have low : L.card+D≤z*(24+12*f+4*f.choose 2) := by
    have H := low_mass hAO ho trim hm hd hz
    have hs : L.card+D=∑ i∈L,(5-Reads C i) := by
      calc
        _ = ∑ i∈L,(1+(4-Reads C i)) := by
          simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,D]
        _ = _ := sum_congr rfl (fun i hi=>by have := (mem_filter.mp hi).2; omega)
    rw [hs]
    exact H
  have ordinary : O.card≤z*(16+8*f+4*f.choose 2) := by
    have H := ordinary_mass hAO ho trim hm hd hz 4 O
      (fun i hi=>(mem_filter.mp hi).2.1.le) (fun i hi=>(mem_filter.mp hi).2.2)
    have sums : (∑ i∈O,2^(4-Reads C i)) = O.card := by
      calc
        _ = ∑ _∈O,(1:ℕ) := sum_congr rfl (fun i hi=>by rw [(mem_filter.mp hi).2.1] <;> decide)
        _ = _ := by simp
    rw [sums] at H
    change O.card≤z*(∑ j∈range 3,f.choose j*2^(4-j)) at H
    simp only [sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right] at H
    norm_num at H
    simpa only [mul_comm f 8,mul_comm (f.choose 2) 4] using H
  have small : S.card≤2*z*(1+f+f.choose 2) := by
    have H := smaller_bound hAO ho trim hm hd hz 2 S (fun _ hi=>(mem_filter.mp hi).2)
    change S.card≤2*z*(∑ j∈range 3,f.choose j) at H
    simpa only [sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right,zero_add] using H
  have special : T.card≤(2*z)*(1+2*(e+2*f)) := bounded_outlets hAO ho hm hd hz
  have part : (univ : Finset (Fin n))⊆(((L∪H)∪O)∪S)∪T := by
    intro i _
    by_cases hL : Reads C i≤3
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hL⟩))))
    by_cases hH : 5≤Reads C i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hH⟩))))
    have h4 : Reads C i=4 := by omega
    by_cases hO : (ex C i).card≤2
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h4,hO⟩)))
    rcases (split_cover hAO ho trim i).2 (by omega) h4.le with s | t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,s⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t⟩)
  have all := card_le_card part
  rw [card_univ,Fintype.card_fin] at all
  have total : n≤L.card+H.card+O.card+S.card+T.card := by
    have A := card_union_le L H
    have B := card_union_le (L∪H) O
    have C' := card_union_le ((L∪H)∪O) S
    have D' := card_union_le (((L∪H)∪O)∪S) T
    omega
  let R := z*(20+18*f+6*f.choose 2)
  have mid : O.card+S.card+T.card≤R+4*z*e := calc
    _ ≤ z*(16+8*f+4*f.choose 2)+2*z*(1+f+f.choose 2)+(2*z)*(1+2*(e+2*f)) :=
      Nat.add_le_add (Nat.add_le_add ordinary small) special
    _ = _ := by unfold R; ring
  have rest : L.card+H.card+4*z*e≤4*z*(z*(24+12*f+4*f.choose 2)+h) := by
    calc
      _ ≤ 4*z*(L.card+H.card)+4*z*e := by
        apply Nat.add_le_add_right
        have lo : 1≤4*z := by omega
        simpa only [one_mul] using Nat.mul_le_mul_right (L.card+H.card) lo
      _ = 4*z*(L.card+(H.card+e)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  change n≤R+4*z*(z*(24+12*f+4*f.choose 2)+h)
  omega

end
end PEqualNP.Outside.L_lib_2595_aux

theorem PEqualNP.Outside.L_lib_2595 :
    let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents A C → (∀ i, A i i = false) →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let f := forks.card
  ∀ (z h : ℕ), 1 ≤ z →
    (∀ I : Finset (Fin n), (∀ i ∈ I, ∀ k ∈ I, A i k = false) → I.card ≤ z) →
    C.size + 1 ≤ 4*n + h →
      n ≤ z*(20+18*f+6*f.choose 2) + 4*z*(z*(24+12*f+4*f.choose 2)+h) := by
  intro pins n A C _ hAO ho trim hm hd forks f z h zpos hz hb
  exact L_lib_2595_aux.final_bound hAO ho trim hm hd hz zpos hb
