import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2753_aux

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

def jobs {α : Type} (L : List α) (s : α → Nat) : List (α × Nat) :=
  L.flatMap fun a => (List.range (s a)).map (Prod.mk a)

theorem job_mem {α : Type} (L : List α) (s : α → Nat) (p : α×Nat) :
    p∈jobs L s ↔ p.1∈L ∧ p.2 < s p.1 := by
  rcases p with ⟨a,i⟩
  simp [jobs]

theorem job_len {α : Type} (L : List α) (s : α → Nat) :
    (jobs L s).length=(L.map s).sum := by
  induction L with
  | nil => simp [jobs]
  | cons a L ih =>
    change ((List.range (s a)).map (Prod.mk a) ++ jobs L s).length = _
    simp [ih]

theorem job_nodup {α : Type} {L : List α} (h : L.Nodup) (s : α → Nat) : (jobs L s).Nodup := by
  rw [jobs,List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range,?_⟩
  exact h.imp fun {a b} hab p p₁ p₂ => by
    obtain ⟨i,_,e₁⟩ := List.mem_map.mp p₁
    obtain ⟨j,_,e₂⟩ := List.mem_map.mp p₂
    exact hab (congrArg Prod.fst (e₁.trans e₂.symm))

theorem jobs_app {α : Type} (L M : List α) (s : α → Nat) : jobs (L++M) s = jobs L s ++ jobs M s :=
  List.flatMap_append

theorem idx_get {α : Type} [DecidableEq α] {L : List α} (h : L.Nodup) (i : Nat) (hi : i<L.length) :
    L.idxOf (L[i]'hi)=i := List.get_idxOf h ⟨i,hi⟩

theorem filter_agree {α : Type} (s : Finset α) (p q : α → Prop) (dp : DecidablePred p)
    (dq : DecidablePred q) (h : ∀ a, p a ↔ q a) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := by
  ext a
  rw [@Finset.mem_filter α p dp s a,@Finset.mem_filter α q dq s a]
  exact and_congr_right' (h a)

theorem idx_within {α : Type} [DecidableEq α] (L : List α) (s : α → Nat) {a : α}
    (ha : a∈L) {i j : Nat} (hj : j < s a) (hij : i<j) :
    (jobs L s).idxOf (a,i) < (jobs L s).idxOf (a,j) := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    let J := (List.range (s x)).map (Prod.mk x)
    change (J++jobs L s).idxOf (a,i) < (J++jobs L s).idxOf (a,j)
    by_cases h : x=a
    · subst x
      have hi := hij.trans hj
      have e (b : Nat) (hb : b < s a) : J.idxOf (a,b)=b := by
        have hn : J.Nodup := List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range
        have he : b<J.length := by simpa [J] using hb
        have Hwy : (J[b]'he)=(a,b) := by simp [J]
        rw [←Hwy,idx_get hn b he]
      rw [List.idxOf_append_of_mem (by simp [J,hi]),List.idxOf_append_of_mem (by simp [J,hj]),e i hi,e j hj]
      exact hij
    · rw [List.idxOf_append_of_notMem (by simp [J,h]),List.idxOf_append_of_notMem (by simp [J,h])]
      exact Nat.add_lt_add_left (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm h))) _

theorem jobs_mono {α : Type} (level : α → Nat) (s : α → Nat) {L : List α}
    (h : L.Pairwise (fun a b => level a ≤ level b)) :
    (jobs L s).Pairwise (fun a b => level a.1 ≤ level b.1) := by
  induction L with
  | nil => simp [jobs]
  | cons a L ih =>
    change ((List.range (s a)).map (Prod.mk a) ++ jobs L s).Pairwise _
    rw [List.pairwise_append]
    refine ⟨by rw [List.pairwise_map]; exact List.pairwise_of_forall (fun _ _ => le_rfl),
      ih (List.pairwise_cons.mp h).2,?_⟩
    intro p hp t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact (List.pairwise_cons.mp h).1 _ ((job_mem L s t).mp ht).1

theorem idx_level {α : Type} [DecidableEq α] (L : List (α×Nat)) (level : α → Nat)
    (h : L.Pairwise (fun a b => level a.1 ≤ level b.1)) {a b : α×Nat} (ha : a∈L) (hb : b∈L)
    (he : level a.1 < level b.1) : L.idxOf a < L.idxOf b := by
  have ha' := List.idxOf_lt_length_of_mem ha
  have hb' := List.idxOf_lt_length_of_mem hb
  by_contra hn
  rcases lt_or_eq_of_le (Nat.le_of_not_lt hn) with hp | hp
  · have H := (List.pairwise_iff_getElem.mp h) _ _ hb' ha' hp
    rw [List.getElem_idxOf hb',List.getElem_idxOf ha'] at H
    omega
  · exact (Nat.ne_of_lt he) (congrArg (level ∘ Prod.fst) ((List.idxOf_inj hb).mp hp).symm)

abbrev Wire (α : Type) := Nat ⊕ (α × Nat)

def address {α : Type} [DecidableEq α] (N : Nat) (L : List (α×Nat)) : Wire α → Nat
  | .inl i => i
  | .inr a => N + L.idxOf a

def usable {α : Type} (N : Nat) (L : List (α×Nat)) : Wire α → Prop
  | .inl i => i < N
  | .inr a => a∈L

theorem addr_bound {α : Type} [DecidableEq α] {N : Nat} {L : List (α×Nat)} {a : Wire α}
    (h : usable N L a) : address N L a < N+L.length := by
  rcases a with i | a
  · exact (show i<N from h).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem (show a∈L from h)) _

theorem addr_inj {α : Type} [DecidableEq α] {N : Nat} {L : List (α×Nat)} {a b : Wire α}
    (ha : usable N L a) (hb : usable N L b) (h : address N L a = address N L b) : a=b := by
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl h
  · change a < N at ha
    change a=N+L.idxOf b at h
    omega
  · change b < N at hb
    change N+L.idxOf a=b at h
    omega
  · exact congrArg Sum.inr ((List.idxOf_inj (show a∈L from ha)).mp (Nat.add_left_cancel h))

def before {α : Type} [DecidableEq α] (N : Nat) (L : List (α×Nat)) (b : α×Nat) : Wire α → Prop
  | .inl i => i<N
  | .inr a => a∈L ∧ L.idxOf a < L.idxOf b

theorem before_ok {α : Type} [DecidableEq α] {N : Nat} {L : List (α×Nat)} {b : α×Nat} {x : Wire α}
    (h : before N L b x) : usable N L x ∧ address N L x < N+L.idxOf b := by
  rcases x with x | x
  · exact ⟨h,h.trans_le (Nat.le_add_right _ _)⟩
  · exact ⟨h.1,Nat.add_lt_add_left h.2 _⟩

structure Net (α : Type) [DecidableEq α] (N : Nat) where
  items : List (α×Nat)
  distinct : items.Nodup
  ops : α×Nat → GateOp
  args : α×Nat → List (Wire α)
  root : Wire α
  op_spec : ∀ a∈items, ops a = .or ∨ ops a = .and
  two : ∀ a∈items, (args a).length = 2
  back : ∀ a∈items, ∀ x∈args a, before N items a x
  root_ok : usable N items root

namespace Net

variable {α : Type} [DecidableEq α] {N : Nat} (P : Net α N)

def build : Circuit :=
  ⟨P.items.map (fun a => ⟨P.ops a,(P.args a).map (address N P.items)⟩),address N P.items P.root⟩

def reads (w : Wire α) := (P.items.flatMap P.args ++ [P.root]).count w

theorem len : P.build.size=P.items.length := by simp [build,Circuit.size]

theorem gateE (j : Nat) (h : j<P.items.length) :
    gateAt P.build j = ⟨P.ops P.items[j],(P.args P.items[j]).map (address N P.items)⟩ := by
  have hj : j<P.build.size := by rwa [P.len]
  rw [gate_at_eq _ _ hj]
  exact List.getElem_map _

theorem isAO : PEqualNP.TopForm.IsAO2 N P.build := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact (P.op_spec a ha).symm
  · intro j hj i hi
    have hj' : j<P.items.length := P.len ▸ hj
    rw [P.gateE j hj'] at hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    have hd := (before_ok (P.back _ (List.getElem_mem hj') _ hu)).2
    rw [idx_get P.distinct j hj'] at hd
    exact hd
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    simpa using P.two a ha

theorem out_ok : P.build.output < N+P.build.size := by
  rw [P.len]
  exact addr_bound P.root_ok

theorem pinsE :
    pins P.build = (P.items.flatMap P.args ++ [P.root]).map (address N P.items) := by
  simp [build,pins,List.flatMap_map,List.map_flatMap,Function.comp_def]

theorem all_pins (a : Wire α) (ha : a∈P.items.flatMap P.args ++ [P.root]) : usable N P.items a := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    exact (before_ok (P.back b hb a h)).1
  · obtain rfl := List.mem_singleton.mp h
    exact P.root_ok

theorem countE {a : Wire α} (ha : usable N P.items a) :
    (pins P.build).count (address N P.items a) = P.reads a := by
  rw [P.pinsE]
  unfold reads
  generalize h : P.items.flatMap P.args ++ [P.root] = L
  have hL : ∀ b∈L, usable N P.items b := fun b hb => P.all_pins b (h.symm ▸ hb)
  clear h
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih (fun c hc => hL c (List.mem_cons_of_mem _ hc))]
    have hi : address N P.items b = address N P.items a ↔ b=a :=
      ⟨addr_inj (hL _ (by simp)) ha,congrArg _⟩
    simp [beq_iff_eq,hi]

def observe (x : List Bool) (a : Wire α) :=
  (P.build.wires x).getD (address N P.items a) false

theorem obs_in (x : List Bool) (hx : x.length=N) {i : Nat} (hi : i<N) :
    P.observe x (.inl i) = x.getD i false := by
  exact tape_input _ _ _ _ (fun _ op l => op.eval l) hx hi

theorem obs_gate (x : List Bool) (hx : x.length=N) {a : α×Nat} (ha : a∈P.items) :
    P.observe x (.inr a) = (P.ops a).eval ((P.args a).map (P.observe x)) := by
  let j := P.items.idxOf a
  have hj : j<P.items.length := List.idxOf_lt_length_of_mem ha
  have hj' : j<P.build.gates.length := by rw [←Circuit.size,P.len]; exact hj
  have e : P.items[j]'hj = a := List.getElem_idxOf hj
  have h := tape_gate N P.build.gates x false (fun _ op l => op.eval l) hx (legal_of_back P.isAO.2.1) j hj'
  unfold observe
  change (P.build.wires x).getD (N+j) false = _
  change (P.build.wires x).getD (N+j) false =
    _ at h
  rw [h]
  rw [←gate_at_eq _ _ hj',P.gateE j hj,e]
  simp only [List.map_map]
  rfl

end Net

def top {α : Type} (a : α) (L : List (Wire α)) : Nat → Wire α
  | 0 => L.headD (.inl 0)
  | i+1 => .inr (a,i)

def children {α : Type} (a : α) (L : List (Wire α)) (j : Nat) : List (Wire α) :=
  [top a L j,L.getD (j+1) (.inl 0)]

def leavesPins {α : Type} (a : α) (L : List (Wire α)) : List (Wire α) :=
  (List.range (L.length-1)).flatMap (children a L)

def last {α : Type} (a : α) (L : List (Wire α)) := top a L (L.length-1)

theorem long {α : Type} (L : List α) : 0<L.length ↔ L≠[] := by cases L <;> simp

theorem top_cases {α : Type} (a : α) {L : List (Wire α)} (hL : L ≠ []) :
    (last a L ∈ L ∧ L.length=1) ∨ (∃ i < L.length-1, last a L = .inr (a,i) ∧ i+2=L.length) := by
  cases L with
  | nil => contradiction
  | cons p L =>
    cases L with
    | nil => simp [last,top]
    | cons q L =>
      exact Or.inr ⟨L.length,by simp,rfl,by simp [List.length_cons]⟩

theorem children_cases {α : Type} (a : α) {L : List (Wire α)} {i : Nat} (hi : i < L.length-1)
    {v : Wire α} (hv : v∈children a L i) :
    v∈L ∨ (∃ k < i, v=.inr (a,k)) := by
  have h : i+1 < L.length := by omega
  rcases List.mem_cons.mp hv with e | e
  · rw [e]
    cases i with
    | zero =>
      left
      cases L with
      | nil => simp at hi
      | cons a t => simp [top]
    | succ j => exact Or.inr ⟨j,by omega,rfl⟩
  · rw [List.mem_singleton.mp e,List.getD_eq_getElem _ _ h]
    exact Or.inl (List.getElem_mem _)

theorem chain_count {α : Type} [DecidableEq α] (t : Wire α) (a : α) {L : List (Wire α)} (hL : L ≠ [])
    (k : Nat) (hk : k < L.length) :
    ((List.range k).flatMap (children a L)).count t + ([top a L k]).count t =
      (L.take (k+1)).count t + ((List.range k).map (fun i => (Sum.inr (a,i) : Wire α))).count t := by
  induction k with
  | zero =>
    cases L with
    | nil => contradiction
    | cons p L => simp [top]
  | succ k ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.flatMap_append,List.map_append,List.take_succ_eq_append_getElem (i:=k+1) hk]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
      List.count_append,children,top,List.getD_eq_getElem _ _ hk] at *
    simp only [Nat.succ_eq_add_one,List.count_cons,List.count_nil,Nat.add_zero] at *
    omega

theorem chain_total {α : Type} [DecidableEq α] (t : Wire α) (a : α) {L : List (Wire α)} (hL : L ≠ []) :
    (leavesPins a L).count t + ([last a L]).count t =
      L.count t + ((List.range (L.length-1)).map (fun i => (Sum.inr (a,i) : Wire α))).count t := by
  have hp := (long L).mpr hL
  have h := chain_count t a hL (L.length-1) (by omega)
  simpa [last,leavesPins,show L.length-1+1=L.length by omega] using h

theorem root_obs {α : Type} [DecidableEq α] {N : Nat} (P : Net α N) (x : List Bool) (hx : x.length=N)
    (a : α) {L : List (Wire α)} (hL : L≠[])
    (hh : ∀ i < L.length-1, (a,i)∈P.items ∧ P.ops (a,i) = .or ∧ P.args (a,i) = children a L i) :
    P.observe x (last a L) = L.any (P.observe x) := by
  have spot (k : Nat) (hk : k < L.length) :
      P.observe x (top a L k) = (L.take (k+1)).any (P.observe x) := by
    induction k with
    | zero =>
      cases L with
      | nil => contradiction
      | cons a L => simp [top]
    | succ k ih =>
      obtain ⟨hm,hop,hargs⟩ := hh k (by omega)
      rw [top,P.obs_gate x hx hm,hop,hargs,children,List.getD_eq_getElem _ _ hk,
        List.take_succ_eq_append_getElem (i:=k+1) hk,List.any_append]
      simpa [GateOp.eval,ih (by omega)]
  have h := spot (L.length-1) (by have := (long L).mpr hL; omega)
  simpa [last,show L.length-1+1=L.length by have := (long L).mpr hL; omega] using h

def shore (n m : Nat) (s : Bool) := if s then m else n
def rawAt (n : Nat) (s : Bool) (i : Nat) := if s then n+i else i

inductive Key (q w : Nat) where
  | fibre (s : Bool) (b : Nat) (P : Finset (Fin w))
  | rect (s : Bool) (j : Fin q)
  | meet (j : Fin q)
  | finish
  deriving DecidableEq

def level {q w : Nat} : Key q w → Nat
  | .fibre .. => 0
  | .rect .. => 1
  | .meet .. => 2
  | .finish => 3

structure Chart (n m q w : Nat) where
  A : (s : Bool) → Fin q → Finset (Fin (shore n m s))
  full : ∀ s j, (A s j).Nonempty
  hw : 0 < w
  hwq : w ≤ q

namespace Chart

variable {n m q w : Nat} (F : Chart n m q w)

def blocks (q w : Nat) := (q+w-1)/w

def off (j : Fin q) : Fin w := ⟨j.val % w,Nat.mod_lt _ F.hw⟩

def pat (s : Bool) (b : Nat) (i : Fin (shore n m s)) : Finset (Fin w) :=
  Finset.univ.filter (fun t => ∃ j : Fin q, j.val/w=b ∧ F.off j=t ∧ i∈F.A s j)

def fibre (s : Bool) (b : Nat) (P : Finset (Fin w)) : Finset (Fin (shore n m s)) :=
  Finset.univ.filter (fun i => F.pat s b i = P)

def used (s : Bool) (j : Fin q) : Finset (Finset (Fin w)) :=
  Finset.univ.filter (fun P => F.off j∈P ∧ (F.fibre s (j.val/w) P).Nonempty)

theorem qpos (F : Chart n m q w) : 0 < q := F.hw.trans_le F.hwq

theorem bid_bound (F : Chart n m q w) (j : Fin q) : j.val/w < blocks q w := by
  apply (Nat.div_lt_iff_lt_mul F.hw).mpr
  have e := Nat.mod_add_div (q+w-1) w
  have r := Nat.mod_lt (q+w-1) F.hw
  have hj := j.isLt
  unfold blocks
  rw [Nat.mul_comm]
  omega

theorem same_rect {i j : Fin q} (hb : i.val/w=j.val/w) (hf : F.off i=F.off j) : i=j := by
  have hf' : i.val % w=j.val % w := congrArg Fin.val hf
  have a := Nat.mod_add_div i.val w
  have b := Nat.mod_add_div j.val w
  rw [hb,hf'] at a
  exact Fin.ext (a.symm.trans b)

theorem fibre_mem (s : Bool) (j : Fin q) (i : Fin (shore n m s)) :
    F.off j∈F.pat s (j.val/w) i ↔ i∈F.A s j := by
  unfold pat
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,hb,hf,ha⟩
    exact F.same_rect hb hf ▸ ha
  · exact fun h => ⟨j,rfl,rfl,h⟩

theorem used_big (s : Bool) (j : Fin q) : (F.used s j).Nonempty := by
  obtain ⟨i,hi⟩ := F.full s j
  exact ⟨F.pat s (j.val/w) i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (F.fibre_mem s j i).mpr hi,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩⟩

def keys0 : Finset (Bool × Nat × Finset (Fin w)) :=
  ((Finset.univ : Finset Bool) ×ˢ ((Finset.range (blocks q w)) ×ˢ
    (Finset.univ : Finset (Finset (Fin w))))).filter
    (fun k => k.2.2.Nonempty ∧ (F.fibre k.1 k.2.1 k.2.2).Nonempty)

def fibreK : List (Key q w) := F.keys0.toList.map (fun a => .fibre a.1 a.2.1 a.2.2)
def names (q : Nat) : List (Fin q) := (Finset.univ : Finset (Fin q)).toList
def rowK (q w : Nat) : List (Key q w) := (names q).flatMap (fun j => [.rect false j,.rect true j])
def meetK (q w : Nat) : List (Key q w) := (names q).map (fun j => .meet j)
def plan : List (Key q w) := F.fibreK ++ rowK q w ++ meetK q w ++ [.finish]

def fArgs (s : Bool) (b : Nat) (P : Finset (Fin w)) : List (Wire (Key q w)) :=
  (F.fibre s b P).toList.map (fun i => .inl (rawAt n s i.val))

def rArgs (s : Bool) (j : Fin q) : List (Wire (Key q w)) :=
  (F.used s j).toList.map (fun P => last (.fibre s (j.val/w) P) (F.fArgs s (j.val/w) P))

def outs (q w : Nat) : List (Wire (Key q w)) := (names q).map (fun j => .inr (.meet j,0))

def deps : Key q w → List (Wire (Key q w))
  | .fibre s b P => F.fArgs s b P
  | .rect s j => F.rArgs s j
  | .meet j => [last (.rect false j) (F.rArgs false j),last (.rect true j) (F.rArgs true j)]
  | .finish => outs q w

def cost : Key q w → Nat
  | .meet _ => 1
  | a => (F.deps a).length-1

def ops : Key q w × Nat → GateOp
  | (.meet _,_) => .and
  | _ => .or

def args (a : Key q w × Nat) : List (Wire (Key q w)) :=
  match a.1 with
  | .meet j => F.deps (.meet j)
  | k => children k (F.deps k) a.2

def fItems := jobs F.fibreK F.cost
def items := jobs F.plan F.cost
def root (_F : Chart n m q w) := last (Key.finish : Key q w) (outs q w)

theorem fKeyE (s : Bool) (b : Nat) (P : Finset (Fin w)) :
    Key.fibre s b P∈F.fibreK ↔ b < blocks q w ∧ P.Nonempty ∧ (F.fibre s b P).Nonempty := by
  simp [fibreK,keys0,and_assoc]

theorem rowKeyE (s : Bool) (j : Fin q) : Key.rect s j∈rowK q w := by
  refine List.mem_flatMap.mpr ⟨j,by simp [names],?_⟩
  cases s <;> simp

theorem meetKeyE (j : Fin q) : Key.meet j∈meetK q w := by simp [meetK,names]

theorem fK_shape {k : Key q w} (h : k∈F.fibreK) : ∃ s b P,k=.fibre s b P := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨p.1,p.2.1,p.2.2,rfl⟩

theorem rK_shape {k : Key q w} (h : k∈rowK q w) : ∃ s j,k=.rect s j := by
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨false,j,rfl⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨true,j,rfl⟩

theorem mK_shape {k : Key q w} (h : k∈meetK q w) : ∃ j,k=.meet j := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨j,rfl⟩

theorem rArgs_pos (s : Bool) (j : Fin q) : (F.rArgs s j).length > 0 := by
  simpa [rArgs] using Finset.card_pos.mpr (F.used_big s j)

theorem fArgs_pos (s : Bool) (b : Nat) (P : Finset (Fin w)) (h : (F.fibre s b P).Nonempty) :
    (F.fArgs s b P).length > 0 := by simpa [fArgs] using Finset.card_pos.mpr h

theorem fArgs_raw {s : Bool} {b : Nat} {P : Finset (Fin w)} {a : Wire (Key q w)}
    (ha : a∈F.fArgs s b P) : ∃ i : Fin (shore n m s), a=.inl (rawAt n s i.val) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨i,rfl⟩

theorem raw_lt (s : Bool) (i : Fin (shore n m s)) : rawAt n s i.val < n+m := by
  have h := i.isLt
  cases s <;> simp [rawAt,shore] at * <;> omega

theorem raw_tag (s : Bool) (i : Fin (shore n m s)) : (if rawAt n s i.val<n then 0 else 1) = s.toNat := by
  have h := i.isLt
  cases s <;> simp [rawAt,shore] at * <;> omega

theorem used_key {s : Bool} {j : Fin q} {P : Finset (Fin w)} (h : P∈F.used s j) :
    Key.fibre s (j.val/w) P∈F.fibreK := by
  obtain ⟨_,ht,hn⟩ := Finset.mem_filter.mp h
  exact (F.fKeyE _ _ _).mpr ⟨F.bid_bound j,⟨_,ht⟩,hn⟩

theorem plan_nodup : F.plan.Nodup := by
  have hF : F.fibreK.Nodup := (Finset.nodup_toList _).map (by
    intro x y e
    rcases x with ⟨s,b,P⟩
    rcases y with ⟨t,c,Q⟩
    cases e
    rfl)
  have hR : (rowK q w).Nodup := by
    rw [rowK,List.nodup_flatMap]
    refine ⟨fun j _ => by simp,?_⟩
    exact (Finset.nodup_toList (Finset.univ : Finset (Fin q))).imp (by
      intro j k h c hj hk
      simp only [List.mem_cons,List.mem_singleton] at hj hk
      rcases hj with e | e <;> rcases hk with e' | e' <;> simp_all)
  have hM : (meetK q w).Nodup :=
    (Finset.nodup_toList _).map (fun _ _ h => Key.meet.inj h)
  unfold plan
  simp only [List.nodup_append]
  refine ⟨⟨⟨hF,hR,?_⟩,hM,?_⟩,by simp,?_⟩
  · intro k hk v hv e
    obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
    obtain ⟨t,j,rfl⟩ := rK_shape hv
    cases e
  · intro k hk v hv e
    obtain ⟨j,rfl⟩ := mK_shape hv
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
      cases e
    · obtain ⟨t,j,rfl⟩ := rK_shape hk
      cases e
  · intro k hk v hv e
    obtain rfl := List.mem_singleton.mp hv
    rcases List.mem_append.mp hk with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
        cases e
      · obtain ⟨t,j,rfl⟩ := rK_shape hk
        cases e
    · obtain ⟨j,rfl⟩ := mK_shape hk
      cases e

theorem plan_order : F.plan.Pairwise (fun a b => level a ≤ level b) := by
  have const {L : List (Key q w)} {i : Nat} (h : ∀ a∈L, level a=i) :
      L.Pairwise (fun a b => level a ≤ level b) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact List.pairwise_cons.mpr ⟨fun b hb => by rw [h a (by simp),h b (by simp [hb])],
        ih (fun b hb => h b (by simp [hb]))⟩
  have f (a : Key q w) (ha : a∈F.fibreK) : level a=0 := by
    obtain ⟨s,b,P,rfl⟩ := F.fK_shape ha
    rfl
  have r (a : Key q w) (ha : a∈rowK q w) : level a=1 := by
    obtain ⟨s,j,rfl⟩ := rK_shape ha
    rfl
  have m (a : Key q w) (ha : a∈meetK q w) : level a=2 := by
    obtain ⟨j,rfl⟩ := mK_shape ha
    rfl
  unfold plan
  simp only [List.pairwise_append]
  refine ⟨⟨⟨const f,const r,fun a ha b hb => by rw [f a ha,r b hb]; decide⟩,
    const m,?_⟩,by simp,?_⟩
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [f a ha,m b hb]; decide
    · rw [r a ha,m b hb]; decide
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [f a ha]; exact (by decide : 0≤3)
      · rw [r a ha]; exact (by decide : 1≤3)
    · rw [m a ha]; exact (by decide : 2≤3)

theorem mem_items (k : Key q w) (i : Nat) : (k,i)∈F.items ↔ k∈F.plan ∧ i<F.cost k :=
  job_mem _ _ _

theorem plan_f {k : Key q w} (h : k∈F.fibreK) : k∈F.plan := by simp [plan,h]
theorem plan_r (s : Bool) (j : Fin q) : Key.rect s j∈F.plan := by simp [plan,rowKeyE]
theorem plan_m (j : Fin q) : Key.meet j∈F.plan := by simp [plan,meetKeyE]
theorem plan_o : (Key.finish : Key q w)∈F.plan := by simp [plan]

def keyTag : Key q w → Nat
  | .fibre s .. | .rect s .. => s.toNat
  | .meet _ | .finish => 2

def wireTag (n : Nat) : Wire (Key q w) → Nat
  | .inl i => if i < n then 0 else 1
  | .inr p => keyTag p.1

def Earlier (d t : Nat) (u : Wire (Key q w)) : Prop :=
  usable (n+m) F.items u ∧ wireTag n u=t ∧ ∀ a, u=.inr a → level a.1<d

theorem readyF (s : Bool) (b : Nat) (P : Finset (Fin w)) (d : Nat)
    {u : Wire (Key q w)} (h : u∈F.fArgs s b P) : F.Earlier d s.toNat u := by
  obtain ⟨i,rfl⟩ := F.fArgs_raw h
  exact ⟨raw_lt s i,raw_tag s i,fun _ e => by cases e⟩

theorem root_earlier {k : Key q w} {L : List (Wire (Key q w))} (hL : L≠[])
    (hkey : k∈F.plan) (hc : F.cost k=L.length-1) {d t : Nat} (hk : level k < d)
    (ht : keyTag k=t) (h : ∀ u∈L,F.Earlier d t u) : F.Earlier d t (last k L) := by
  rcases top_cases k hL with hh | ⟨i,hi,he,_⟩
  · exact h _ hh.1
  · rw [he]
    exact ⟨(F.mem_items k i).mpr ⟨hkey,hc.symm ▸ hi⟩,ht,fun a e => by
      obtain rfl := Sum.inr.inj e
      exact hk⟩

theorem readyR (s : Bool) (j : Fin q) {u : Wire (Key q w)} (h : u∈F.rArgs s j) :
    F.Earlier 1 s.toNat u := by
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
  have h' : P∈F.used s j := Finset.mem_toList.mp hP
  apply F.root_earlier (hL:=(long _).mp (F.fArgs_pos s _ P (Finset.mem_filter.mp h').2.2))
    (F.plan_f (F.used_key h')) rfl (by change 0<1; decide) rfl
  exact fun a ha => F.readyF s _ P 1 ha

theorem rootR (s : Bool) (j : Fin q) :
    F.Earlier 2 s.toNat (last (.rect s j) (F.rArgs s j)) :=
  F.root_earlier ((long _).mp (F.rArgs_pos s j)) (F.plan_r s j) rfl (by change 1<2; decide) rfl
    (fun u hu => let a := F.readyR s j hu; ⟨a.1,a.2.1,fun p e => (a.2.2 p e).trans (by decide)⟩)

theorem readyO (d : Nat) (hd : 2<d) {u : Wire (Key q w)} (h : u∈outs q w) : F.Earlier d 2 u := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨(F.mem_items (.meet j) 0).mpr ⟨F.plan_m j,by change 0<1; decide⟩,rfl,fun a e => by
    obtain rfl := Sum.inr.inj e
    exact hd⟩

theorem outs_len : (outs q w).length=q := by simp [outs,names]

theorem root_ready : F.Earlier 4 2 F.root :=
  F.root_earlier (L:=outs q w) ((long _).mp (by rw [outs_len]; exact F.qpos))
    F.plan_o rfl (by change 3<4; decide) rfl
    (fun a h => F.readyO 4 (by decide) h)

theorem earlier_wire {k : Key q w} {i t : Nat} {u : Wire (Key q w)} (hk : (k,i)∈F.items)
    (h : F.Earlier (level k) t u) : before (n+m) F.items (k,i) u := by
  rcases u with u | u
  · exact h.1
  · exact ⟨h.1,idx_level F.items level (jobs_mono level F.cost F.plan_order) h.1 hk (h.2.2 u rfl)⟩

theorem chain_ok {k : Key q w} {L : List (Wire (Key q w))} {i : Nat} (hk : (k,i)∈F.items)
    (hi : i<L.length-1) (h : ∀ u∈L, F.Earlier (level k) (keyTag k) u)
    {u : Wire (Key q w)} (hu : u∈children k L i) :
    before (n+m) F.items (k,i) u ∧ wireTag n u = keyTag k := by
  rcases children_cases k hi hu with he | ⟨a,ha,rfl⟩
  · exact ⟨F.earlier_wire hk (h _ he),(h _ he).2.1⟩
  · have hh := (F.mem_items k i).mp hk
    exact ⟨⟨(F.mem_items k a).mpr ⟨hh.1,ha.trans hh.2⟩,
      idx_within F.plan F.cost hh.1 hh.2 ha⟩,rfl⟩

theorem args_back (a : Key q w×Nat) (ha : a∈F.items) (u : Wire (Key q w)) (hu : u∈F.args a) :
    before (n+m) F.items a u := by
  rcases a with ⟨k,i⟩
  have hi := ((F.mem_items k i).mp ha).2
  cases k with
  | fibre s b P =>
    exact (F.chain_ok ha hi (fun x hx => F.readyF s b P 0 hx) hu).1
  | rect s j =>
    exact (F.chain_ok ha hi (fun x hx => F.readyR s j hx) hu).1
  | meet j =>
    change u∈[last (.rect false j) (F.rArgs false j),last (.rect true j) (F.rArgs true j)] at hu
    rcases List.mem_cons.mp hu with rfl | hh
    · exact F.earlier_wire ha (F.rootR false j)
    · obtain rfl := List.mem_singleton.mp hh
      exact F.earlier_wire ha (F.rootR true j)
  | finish =>
    exact (F.chain_ok ha hi (fun x hx => F.readyO 3 (by decide) hx) hu).1

theorem args_tag_or (a : Key q w×Nat) (ha : a∈F.items) (ho : ops a=.or)
    (u : Wire (Key q w)) (hu : u∈F.args a) : wireTag n u = keyTag a.1 := by
  rcases a with ⟨k,i⟩
  have hi := ((F.mem_items k i).mp ha).2
  cases k with
  | fibre s b P => exact (F.chain_ok ha hi (fun x hx => F.readyF s b P 0 hx) hu).2
  | rect s j => exact (F.chain_ok ha hi (fun x hx => F.readyR s j hx) hu).2
  | meet j => cases ho
  | finish => exact (F.chain_ok ha hi (fun x hx => F.readyO 3 (by decide) hx) hu).2

theorem args_tag_and (a : Key q w×Nat) (ho : ops a=.and) :
    (F.args a).map (wireTag n)=[0,1] ∧ keyTag a.1=2 := by
  rcases a with ⟨k,i⟩
  cases k <;> try cases ho
  rename_i j
  have h := (F.rootR false j).2.1
  have h' := (F.rootR true j).2.1
  simp [args,deps,keyTag,h,h']

def net : Net (Key q w) (n+m) where
  items := F.items
  distinct := job_nodup F.plan_nodup _
  ops := ops
  args := F.args
  root := F.root
  op_spec := by rintro ⟨k,i⟩ _; cases k <;> simp [ops]
  two := by rintro ⟨k,i⟩ _; cases k <;> rfl
  back := F.args_back
  root_ok := F.root_ready.1

def tag (a : Nat) : Nat := if a<n+m then wireTag n (.inl a : Wire (Key q w)) else
  keyTag (F.items.getD (a-(n+m)) (Key.finish,0)).1

theorem tag_addr {a : Wire (Key q w)} (ha : usable (n+m) F.items a) :
    F.tag (address (n+m) F.items a)=wireTag n a := by
  rcases a with a | a
  · change a < n+m at ha
    unfold tag address
    rw [ite_eq_left ha]
  · have h := List.idxOf_lt_length_of_mem (show a∈F.items from ha)
    have e : ¬ n+m+F.items.idxOf a < n+m := by omega
    simp only [tag,address,ite_eq_right e,Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ h,List.getElem_idxOf h]
    rfl

theorem root_value (x : List Bool) (hx : x.length=n+m) {k : Key q w} {L : List (Wire (Key q w))}
    (hKey : k∈F.plan) (hL : L≠[]) (hc : F.cost k=L.length-1)
    (ha : ∀ i, F.args (k,i)=children k L i) (ho : ∀ i, ops (k,i)=.or) :
    F.net.observe x (last k L) = L.any (F.net.observe x) := by
  apply root_obs F.net x hx k hL
  intro i hi
  exact ⟨(F.mem_items k i).mpr ⟨hKey,hc.symm ▸ hi⟩,ho i,ha i⟩

theorem fibre_value (x : List Bool) (hx : x.length=n+m) (s : Bool) (b : Nat) (P : Finset (Fin w))
    (hp : Key.fibre s b P∈F.fibreK) :
    F.net.observe x (last (.fibre s b P) (F.fArgs s b P))=true ↔
      ∃ i∈F.fibre s b P, x.getD (rawAt n s i.val) false=true := by
  have hL := (long _).mp (F.fArgs_pos s b P ((F.fKeyE _ _ _).mp hp).2.2)
  rw [F.root_value x hx (F.plan_f hp) hL rfl (fun _ => rfl) (fun _ => rfl),List.any_eq_true]
  simp only [fArgs,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,he⟩
    exact ⟨i,hi,(F.net.obs_in x hx (raw_lt s i)) ▸ he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,⟨i,hi,rfl⟩,(F.net.obs_in x hx (raw_lt s i)).trans he⟩

theorem rect_value (x : List Bool) (hx : x.length=n+m) (s : Bool) (j : Fin q) :
    F.net.observe x (last (.rect s j) (F.rArgs s j))=true ↔
      ∃ i∈F.A s j, x.getD (rawAt n s i.val) false=true := by
  have hL := (long _).mp (F.rArgs_pos s j)
  rw [F.root_value x hx (F.plan_r s j) hL rfl (fun _ => rfl) (fun _ => rfl),List.any_eq_true]
  simp only [rArgs,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨_,⟨P,hP,rfl⟩,he⟩
    obtain ⟨i,hi,he⟩ := (F.fibre_value x hx s _ _ (F.used_key hP)).mp he
    have ht := (Finset.mem_filter.mp hP).2.1
    have hh := (Finset.mem_filter.mp hi).2
    exact ⟨i,(F.fibre_mem s j i).mp (hh.symm ▸ ht),he⟩
  · rintro ⟨i,hi,he⟩
    let P := F.pat s (j.val/w) i
    have hm : i∈F.fibre s (j.val/w) P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have hP : P∈F.used s j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.fibre_mem s j i).mpr hi,⟨i,hm⟩⟩
    exact ⟨_,⟨P,hP,rfl⟩,(F.fibre_value x hx s _ _ (F.used_key hP)).mpr ⟨i,hm,he⟩⟩

theorem output_value (x : List Bool) (hx : x.length=n+m) :
    F.net.build.eval x = true ↔ ∃ j : Fin q,
      (∃ i∈F.A false j,x.getD i.val false=true) ∧
      (∃ i∈F.A true j,x.getD (n+i.val) false=true) := by
  have ho : (outs q w : List (Wire (Key q w)))≠[] :=
    (long _).mp (by rw [outs_len]; exact F.qpos)
  change F.net.observe x F.root = true ↔ _
  unfold root
  rw [F.root_value x hx F.plan_o ho rfl (fun _ => rfl) (fun _ => rfl),List.any_eq_true]
  simp only [outs,List.mem_map]
  have he (j : Fin q) : F.net.observe x (.inr (.meet j,0)) = true ↔
      (∃ i∈F.A false j,x.getD i.val false=true) ∧
      (∃ i∈F.A true j,x.getD (n+i.val) false=true) := by
    rw [F.net.obs_gate x hx ((F.mem_items (.meet j) 0).mpr ⟨F.plan_m j,by change 0<1; decide⟩)]
    change GateOp.and.eval
      [F.net.observe x (last (.rect false j) (F.rArgs false j)),
       F.net.observe x (last (.rect true j) (F.rArgs true j))]=true ↔ _
    simp only [GateOp.eval,List.all_cons,List.all_nil,id_eq,Bool.and_true,Bool.and_eq_true,
      F.rect_value x hx,rawAt,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,h⟩
    exact ⟨j,(he j).mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨_,⟨j,by simp [names],rfl⟩,(he j).mpr h⟩

def rItems := jobs (rowK q w) F.cost
def mItems := jobs (meetK q w) F.cost
def oItems := jobs [Key.finish] F.cost

theorem items_parts : F.items=F.fItems++F.rItems++F.mItems++F.oItems := by
  simp [items,plan,fItems,rItems,mItems,oItems,jobs_app]

theorem f_prefix : F.fItems <+: F.items := by
  rw [F.items_parts, List.append_assoc,List.append_assoc]
  exact List.prefix_append _ _

theorem mItemsE : F.mItems=(names q).map (fun j => (.meet j,0)) := by
  simp [mItems,jobs,meetK,cost,List.flatMap_map,Function.comp_def,←List.map_eq_flatMap]

theorem meet_pins : F.mItems.flatMap F.args=(rowK q w).map (fun k => last k (F.deps k)) := by
  simp [F.mItemsE,rowK,List.flatMap_map,List.map_flatMap,args,deps,Function.comp_def]

theorem chain_pins (k : Key q w) (h : ∀ j, k≠.meet j) :
    (jobs [k] F.cost).flatMap F.args=leavesPins k (F.deps k) := by
  cases k <;> simp [jobs,leavesPins,args,cost,List.flatMap_map,Function.comp_def] at *

theorem stage_charge (T : List (Key q w)) (h : ∀ k∈T,(F.deps k≠[]) ∧ ∀ j,k≠.meet j) (u : Wire (Key q w)) :
    ((jobs T F.cost).flatMap F.args).count u + (T.map (fun k => last k (F.deps k))).count u =
      (T.flatMap F.deps).count u + ((jobs T F.cost).map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u := by
  induction T with
  | nil => simp [jobs]
  | cons k T ih =>
    have hk := h k (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hs := chain_total u k hk.1
    have he : ((jobs [k] F.cost).map (Sum.inr : Key q w×Nat → Wire (Key q w))) =
        (List.range ((F.deps k).length-1)).map (fun i => .inr (k,i)) := by
      cases k <;> simp [jobs,cost] at *
    have hDs : ([k] : List (Key q w)).flatMap F.deps = F.deps k := by simp
    change ((jobs ([k]++T) F.cost).flatMap F.args).count u +
        (([k]++T).map (fun a => last a (F.deps a))).count u =
      (([k]++T).flatMap F.deps).count u +
        ((jobs ([k]++T) F.cost).map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u
    simp only [jobs_app,List.flatMap_append,List.map_append,List.count_append,F.chain_pins k hk.2,he,hDs]
    change (leavesPins k (F.deps k)).count u + ((jobs T F.cost).flatMap F.args).count u +
      (([last k (F.deps k)]).count u + (T.map (fun k => last k (F.deps k))).count u) =
      (F.deps k).count u + (T.flatMap F.deps).count u +
        (((List.range ((F.deps k).length-1)).map (fun i => (Sum.inr (k,i) : Wire (Key q w)))).count u +
        ((jobs T F.cost).map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u)
    omega

def groupRoot (k : Key q w) : Wire (Key q w) := last k (F.deps k)
def groupRoots := F.fibreK.map F.groupRoot
def rectLeaves := (rowK q w).flatMap F.deps

theorem conservation (u : Wire (Key q w)) :
    F.net.reads u + F.groupRoots.count u =
      (F.fibreK.flatMap F.deps).count u + (F.items.map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u +
      F.rectLeaves.count u := by
  have hF := F.stage_charge F.fibreK (by
    intro k hk
    obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
    exact ⟨(long _).mp (F.fArgs_pos s b P ((F.fKeyE _ _ _).mp hk).2.2),fun _ e => by cases e⟩) u
  have hR := F.stage_charge (rowK q w) (by
    intro k hk
    obtain ⟨s,j,rfl⟩ := rK_shape hk
    exact ⟨(long _).mp (F.rArgs_pos s j),fun _ e => by cases e⟩) u
  have hO := F.stage_charge [Key.finish] (by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨(long _).mp (by change 0 < (outs q w).length; rw [outs_len]; exact F.qpos),
      fun _ e => by cases e⟩) u
  change (F.fItems.flatMap F.args).count u + F.groupRoots.count u =
    (F.fibreK.flatMap F.deps).count u + (F.fItems.map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u at hF
  change (F.rItems.flatMap F.args).count u + ((rowK q w).map F.groupRoot).count u =
    F.rectLeaves.count u + (F.rItems.map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u at hR
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil] at hO
  change (F.oItems.flatMap F.args).count u + [F.root].count u =
    (outs q w).count u + (F.oItems.map (Sum.inr : Key q w×Nat → Wire (Key q w))).count u at hO
  have he : outs q w = F.mItems.map (Sum.inr : Key q w×Nat → Wire (Key q w)) := by
    simp [outs,F.mItemsE,List.map_map,Function.comp_def]
  rw [he] at hO
  change (F.items.flatMap F.args++[F.root]).count u + F.groupRoots.count u = _
  simp only [F.items_parts,List.flatMap_append,List.map_append,List.count_append,F.meet_pins]
  change (((F.fItems.flatMap F.args).count u + (F.rItems.flatMap F.args).count u +
    ((rowK q w).map F.groupRoot).count u + (F.oItems.flatMap F.args).count u) + [F.root].count u) +
    F.groupRoots.count u = _
  omega

theorem gate_conservation (a : Key q w×Nat) (ha : a∈F.items) :
    F.net.reads (.inr a)+F.groupRoots.count (.inr a)=1+F.rectLeaves.count (.inr a) := by
  have h := F.conservation (.inr a)
  have z : (F.fibreK.flatMap F.deps).count (.inr a)=0 := by
    apply List.count_eq_zero_of_not_mem
    rintro ha'
    obtain ⟨k,hk,ha'⟩ := List.mem_flatMap.mp ha'
    obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
    obtain ⟨i,e⟩ := F.fArgs_raw ha'
    cases e
  have one : (F.items.map (Sum.inr : Key q w×Nat → Wire (Key q w))).count (.inr a)=1 := by
    rw [List.count_map_of_injective _ _ (fun _ _ h => Sum.inr.inj h)]
    exact (List.count_eq_one_of_mem F.net.distinct ha)
  simpa [z,one] using h

theorem group_identity {k : Key q w} (hk : k∈F.fibreK) {a : Key q w×Nat}
    (he : F.groupRoot k=.inr a) : k=a.1 ∧ a∈F.fItems ∧ a.2+2=(F.deps k).length := by
  obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
  have hL := (long _).mp (F.fArgs_pos s b P ((F.fKeyE _ _ _).mp hk).2.2)
  change last (.fibre s b P) (F.fArgs s b P)=.inr a at he
  rcases top_cases (.fibre s b P) hL with h | ⟨i,hi,eq,he'⟩
  · rw [he] at h
    obtain ⟨u,eq⟩ := F.fArgs_raw h.1
    cases eq
  · obtain rfl := Sum.inr.inj (he.symm.trans eq)
    exact ⟨rfl,(job_mem _ _ _).mpr ⟨hk,hi⟩,he'⟩

theorem root_used {k : Key q w} (h : k∈F.fibreK) : F.groupRoot k ∈ F.rectLeaves := by
  obtain ⟨s,b,P,rfl⟩ := F.fK_shape h
  obtain ⟨_,⟨t,ht⟩,⟨i,hi⟩⟩ := (F.fKeyE s b P).mp h
  have e : F.pat s b i=P := (Finset.mem_filter.mp hi).2
  rw [←e] at ht
  rcases (Finset.mem_filter.mp ht).2 with ⟨j,hb,hf,hj⟩
  apply List.mem_flatMap.mpr
  refine ⟨.rect s j,rowKeyE s j,?_⟩
  change last (.fibre s b P) (F.fArgs s b P) ∈ F.rArgs s j
  have hP : F.off j∈P := by rw [hf,←e]; exact ht
  have hi' : i∈F.fibre s (j.val/w) P := by rw [hb]; exact hi
  have hm : P∈F.used s j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP,⟨i,hi'⟩⟩
  rw [←hb]
  exact List.mem_map.mpr ⟨P,Finset.mem_toList.mpr hm,rfl⟩

theorem root_from_rect {a : Key q w×Nat} (h : Sum.inr a∈F.rectLeaves) :
    ∃ k∈F.fibreK, F.groupRoot k=.inr a := by
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨s,j,rfl⟩ := rK_shape hk
  obtain ⟨P,hP,e⟩ := List.mem_map.mp h
  exact ⟨.fibre s (j.val/w) P,F.used_key (Finset.mem_toList.mp hP),e⟩

theorem map_single {α β : Type} [BEq β] [LawfulBEq β] {L : List α} (h : L.Nodup)
    (f : α → β) (b : β)
    (un : ∀ a∈L, ∀ c∈L, f a=b → f c=b → a=c) : (L.map f).count b ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨nh,hT⟩ := List.nodup_cons.mp h
    by_cases he : f a=b
    · have hz : b∉L.map f := by
        intro hm
        obtain ⟨c,hc,he'⟩ := List.mem_map.mp hm
        exact nh ((un a (by simp) c (by simp [hc]) he he').symm ▸ hc)
      simp [he,List.count_eq_zero_of_not_mem hz]
    · simpa [List.count_cons,beq_iff_eq,he,Ne.symm he] using
        ih hT (fun a ha c hc => un a (by simp [ha]) c (by simp [hc]))

theorem f_count_le (a : Key q w×Nat) : F.groupRoots.count (.inr a) ≤ 1 := by
  apply map_single ((Finset.nodup_toList _).map (f:=fun (a : Bool×Nat×Finset (Fin w)) =>
    Key.fibre a.1 a.2.1 a.2.2) (by rintro ⟨s,b,P⟩ ⟨t,c,Q⟩ e; cases e; rfl))
  intro k hk j hj he hf
  exact (F.group_identity hk he).1.trans (F.group_identity hj hf).1.symm

theorem all_trimmed (a : Key q w×Nat) (ha : a∈F.items) : 0 < F.net.reads (.inr a) := by
  have h := F.gate_conservation a ha
  have hF := F.f_count_le a
  by_contra hn
  have hp : F.groupRoots.count (.inr a)>0 := by omega
  obtain ⟨k,hk,he⟩ := List.mem_map.mp (List.count_pos_iff.mp hp)
  have hpR := List.count_pos_iff.mpr (he ▸ F.root_used hk)
  omega

theorem used_unique {a : Key q w×Nat} {s t : Bool} {j k : Fin q} {P Q : Finset (Fin w)}
    (hP : P∈F.used s j) (hQ : Q∈F.used t k)
    (he : F.groupRoot (.fibre s (j.val/w) P)=.inr a)
    (hf : F.groupRoot (.fibre t (k.val/w) Q)=.inr a) :
    s=t ∧ j.val/w=k.val/w ∧ P=Q := by
  have e := (F.group_identity (F.used_key hP) he).1.trans (F.group_identity (F.used_key hQ) hf).1.symm
  exact Key.fibre.inj e

theorem one_block_count (hw : w=1) (a : Key q w×Nat) : F.rectLeaves.count (.inr a) ≤ 1 := by
  let labels (k : Key q w) : List (Finset (Fin w)) :=
    match k with | .rect s j => (F.used s j).toList | _ => []
  let emitLabel (kp : Key q w × Finset (Fin w)) : Wire (Key q w) :=
    match kp.1 with
    | .rect s j => F.groupRoot (.fibre s (j.val/w) kp.2)
    | _ => .inl 0
  let pairs := (rowK q w).flatMap (fun k => (labels k).map (Prod.mk k))
  have e : F.rectLeaves=pairs.map emitLabel := by
    unfold rectLeaves pairs
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro k hk
    obtain ⟨s,j,rfl⟩ := rK_shape hk
    simp [labels,emitLabel,deps,rArgs,groupRoot,List.map_map,Function.comp_def]
  have nd : pairs.Nodup := by
    unfold pairs
    rw [List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨s,j,rfl⟩ := rK_shape hk
      exact (Finset.nodup_toList _).map (fun _ _ h => (Prod.mk.inj h).2)
    · have hR := F.plan_nodup
      unfold plan at hR
      have hp := ((List.nodup_append.mp ((List.nodup_append.mp ((List.nodup_append.mp hR).1)).1)).2.1)
      exact hp.imp fun {s t} d a hs ht => by
        obtain ⟨x,_,e⟩ := List.mem_map.mp hs
        obtain ⟨y,_,j⟩ := List.mem_map.mp ht
        exact d (congrArg Prod.fst (e.trans j.symm))
  rw [e]
  apply map_single nd
  rintro ⟨k,P⟩ hk ⟨l,Q⟩ hl hP hQ
  have mem (k : Key q w) (p : Finset (Fin w)) (hk : (k,p)∈pairs) :
      k∈rowK q w ∧ p∈labels k := by
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hk
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨ht,hx⟩
  obtain ⟨hk,hp⟩ := mem k P hk
  obtain ⟨hl,hq⟩ := mem l Q hl
  obtain ⟨s,j,rfl⟩ := rK_shape hk
  obtain ⟨t,d,rfl⟩ := rK_shape hl
  obtain ⟨rfl,e,rfl⟩ := F.used_unique (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hP hQ
  have eq : j=d := Fin.ext (by simpa [hw] using e)
  rw [eq]

theorem one_no_fork (hw : w=1) (a : Key q w×Nat) (ha : a∈F.items) : F.net.reads (.inr a) < 2 := by
  have h := F.gate_conservation a ha
  have hR := F.one_block_count hw a
  by_contra hn
  have hR' : 0 < F.rectLeaves.count (.inr a) := by omega
  obtain ⟨k,hk,he⟩ := F.root_from_rect (List.count_pos_iff.mp hR')
  have hp : 0 < F.groupRoots.count (.inr a) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨k,hk,he⟩ : Sum.inr a∈F.groupRoots)
  omega

theorem addr_get (i : Nat) (hi : i<F.items.length) :
    address (n+m) F.items (.inr (F.items[i]'hi))=n+m+i := by
  change n+m+F.items.idxOf (F.items[i]'hi)=n+m+i
  have hn : F.items.Nodup := F.net.distinct
  rw [idx_get hn i hi]

theorem read_at (i : Nat) (hi : i<F.items.length) :
    (pins F.net.build).count (n+m+i)=F.net.reads (.inr (F.items[i]'hi)) := by
  rw [←F.addr_get i hi]
  exact F.net.countE (List.getElem_mem hi)

theorem trimmed (i : Fin F.net.build.size) : 0 < (pins F.net.build).count (n+m+i.val) := by
  have hi : i.val<F.items.length := F.net.len ▸ i.isLt
  rw [F.read_at i.val hi]
  exact F.all_trimmed _ (List.getElem_mem hi)

theorem fork_group {i : Nat} (hi : i∈forks F.net.build (n+m)) :
    ∃ (h : i<F.items.length) (k : Key q w), k∈F.fibreK ∧
      F.groupRoot k=.inr (F.items[i]'h) ∧ (F.items[i]'h)∈F.fItems := by
  obtain ⟨h,hm⟩ := Finset.mem_filter.mp hi
  have hj : i<F.items.length := F.net.len ▸ Finset.mem_range.mp h
  rw [F.read_at i hj] at hm
  have hh := F.gate_conservation _ (List.getElem_mem hj)
  have hR : 0 < F.rectLeaves.count (.inr (F.items[i]'hj)) := by omega
  obtain ⟨k,hk,he⟩ := F.root_from_rect (List.count_pos_iff.mp hR)
  exact ⟨hj,k,hk,he,(F.group_identity hk he).2.1⟩

theorem fork_prefix {i : Nat} (hi : i∈forks F.net.build (n+m)) : i<F.fItems.length := by
  obtain ⟨h,k,hk,e,ha⟩ := F.fork_group hi
  have h' := (F.f_prefix.mem_iff_idxOf_lt_length _).mp ha
  have hn : F.items.Nodup := F.net.distinct
  simpa only [idx_get hn i h] using h'

theorem f_gate_no_root {k : Key q w} (hk : k∈F.fibreK) {a : Key q w×Nat} (ha : a∈F.fItems)
    (h : ∃ b : Key q w×Nat, F.groupRoot k=.inr b) : F.groupRoot k∉F.args a := by
  obtain ⟨b,hRoot⟩ := h
  obtain ⟨e,_,hLen⟩ := F.group_identity hk hRoot
  rintro hArgs
  rcases a with ⟨l,j⟩
  have hJ := (job_mem F.fibreK F.cost (l,j)).mp ha
  obtain ⟨s,c,P,rfl⟩ := F.fK_shape hJ.1
  have hc : j < (F.fArgs s c P).length-1 := hJ.2
  rcases children_cases (.fibre s c P) hc hArgs with hF | ⟨i,hi,he⟩
  · rw [hRoot] at hF
    obtain ⟨v,he⟩ := F.fArgs_raw hF
    cases he
  · have eq := Sum.inr.inj (hRoot.symm.trans he)
    subst b
    subst k
    change i+2=(F.fArgs s c P).length at hLen
    omega

def tapeEdge (a b : Nat) := ∃ j < F.net.build.size, b=n+m+j ∧ a∈(gateAt F.net.build j).inputs

theorem edge_inc {a b : Nat} (h : F.tapeEdge a b) : a<b := by
  obtain ⟨j,hj,rfl,ha⟩ := h
  exact F.net.isAO.2.1 j hj a ha

theorem out_of_prefix {i v : Nat} (hi : i∈forks F.net.build (n+m))
    (he : F.tapeEdge (n+m+i) v) : n+m+F.fItems.length≤v := by
  obtain ⟨j,hj,rfl,ha⟩ := he
  have hj' : j<F.items.length := F.net.len ▸ hj
  obtain ⟨hi',k,hk,hK,hf⟩ := F.fork_group hi
  by_contra hn
  have he : F.items[j]'hj'∈F.fItems := (F.f_prefix.mem_iff_idxOf_lt_length _).mpr (by
    have hn' : F.items.Nodup := F.net.distinct
    rw [idx_get hn' j hj']
    omega)
  rw [F.net.gateE j hj'] at ha
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp ha
  have hU := (before_ok (F.args_back _ (List.getElem_mem hj') _ hu)).1
  have e : u=.inr (F.items[i]'hi') := addr_inj hU (List.getElem_mem hi') (eq.trans (F.addr_get i hi').symm)
  rw [e,←hK] at hu
  exact F.f_gate_no_root hk he ⟨_,hK⟩ hu

theorem no_paths {i j : Nat} (hi : i∈forks F.net.build (n+m)) (hj : j∈forks F.net.build (n+m)) :
    ¬ Relation.TransGen F.tapeEdge (n+m+i) (n+m+j) := by
  have H (v : Nat) (h : Relation.TransGen F.tapeEdge (n+m+i) v) : n+m+F.fItems.length ≤ v := by
    induction h with
    | single h => exact F.out_of_prefix hi h
    | tail ha hb ih => exact ih.trans (F.edge_inc hb).le
  exact fun h => (Nat.not_le_of_lt (Nat.add_lt_add_left (F.fork_prefix hj) _)) (H _ h)

theorem fork_tag {i : Nat} (hi : i∈forks F.net.build (n+m)) : F.tag (n+m+i) ≤ 1 := by
  obtain ⟨h,k,hk,hK,hF⟩ := F.fork_group hi
  rw [←F.addr_get i h,F.tag_addr (a := .inr (F.items[i]'h)) (List.getElem_mem h)]
  have e := (F.group_identity hk hK).1
  obtain ⟨s,b,P,rfl⟩ := F.fK_shape hk
  change keyTag (F.items[i]'h).1≤1
  rw [←e]
  cases s <;> first | exact (by decide : 0≤1) | exact (by decide : 1≤1)

theorem tag_rules (i : Nat) (hi : i<F.net.build.size) :
    ((gateAt F.net.build i).op = .or → ∀ v∈(gateAt F.net.build i).inputs, F.tag v=F.tag (n+m+i)) ∧
    ((gateAt F.net.build i).op = .and →
      ((gateAt F.net.build i).inputs.map F.tag)=[0,1] ∧ F.tag (n+m+i)=2) := by
  have h : i<F.items.length := F.net.len ▸ hi
  let k := F.items[i]'h
  rw [F.net.gateE i h]
  change (ops k=.or → ∀ v∈(F.args k).map (address (n+m) F.items), F.tag v=F.tag (n+m+i)) ∧
    (ops k=.and → (((F.args k).map (address (n+m) F.items)).map F.tag)=[0,1] ∧ F.tag (n+m+i)=2)
  have hk : k∈F.items := List.getElem_mem h
  have ha : F.tag (n+m+i)=keyTag k.1 := by
    rw [←F.addr_get i h,F.tag_addr (a := .inr (F.items[i]'h)) hk]
    rfl
  rw [ha]
  constructor
  · intro ho v hv
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hv
    rw [F.tag_addr (before_ok (F.args_back k hk a ha')).1]
    exact F.args_tag_or k hk ho _ ha'
  · intro ho
    have e : (((F.args k).map (address (n+m) F.items)).map F.tag)=(F.args k).map (wireTag n) := by
      rw [List.map_map]
      apply List.map_congr_left
      exact fun u hu => F.tag_addr (before_ok (F.args_back k hk u hu)).1
    rw [e]
    exact F.args_tag_and k ho

theorem fork_budget : (forks F.net.build (n+m)).card ≤ (if w=1 then 0 else 2*blocks q w*2^w) := by
  by_cases hw : w=1
  · rw [ite_eq_left hw]
    have h : forks F.net.build (n+m)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨h,hh⟩ := Finset.mem_filter.mp hi
      have hj : i<F.items.length := F.net.len ▸ Finset.mem_range.mp h
      rw [F.read_at i hj] at hh
      exact (Nat.not_le_of_lt (F.one_no_fork hw _ (List.getElem_mem hj))) hh
    simp [h]
  · rw [ite_eq_right hw]
    let name (t : Bool×Nat×Finset (Fin w)) := address (n+m) F.items
      (F.groupRoot (.fibre t.1 t.2.1 t.2.2))-(n+m)
    have hs : forks F.net.build (n+m) ⊆ F.keys0.image name := by
      intro i hi
      obtain ⟨hj,k,hk,e,_⟩ := F.fork_group hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      refine Finset.mem_image.mpr ⟨p,Finset.mem_toList.mp hp,?_⟩
      unfold name
      rw [e,F.addr_get i hj,Nat.add_sub_cancel_left]
    calc
      _ ≤ (F.keys0.image name).card := Finset.card_le_card hs
      _ ≤ F.keys0.card := Finset.card_image_le
      _ ≤ 2*blocks q w*2^w := by
        have h := Finset.card_filter_le (s :=
          ((Finset.univ : Finset Bool) ×ˢ ((Finset.range (blocks q w)) ×ˢ
            (Finset.univ : Finset (Finset (Fin w))))))
          (p := fun (k : Bool×Nat×Finset (Fin w)) => k.2.2.Nonempty ∧ (F.fibre k.1 k.2.1 k.2.2).Nonempty)
        simpa [keys0,Finset.card_product,Fintype.card_finset,Nat.mul_assoc] using h

theorem sumToList {α : Type} (L : Finset α) (f : α → Nat) : (L.toList.map f).sum=∑ a∈L,f a := by
  rw [←Multiset.sum_coe,←Multiset.map_coe,Finset.coe_toList]
  rfl

theorem sum_fibres (s : Bool) (b : Nat) : (∑ P : Finset (Fin w), (F.fibre s b P).card)=shore n m s := by
  unfold fibre
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem f_budget : F.fItems.length ≤ (n+m)*blocks q w := by
  unfold fItems fibreK
  rw [job_len,List.map_map,sumToList]
  let all := ((Finset.univ : Finset Bool) ×ˢ ((Finset.range (blocks q w)) ×ˢ
    (Finset.univ : Finset (Finset (Fin w)))))
  calc
    _ ≤ ∑ p∈F.keys0,(F.fibre p.1 p.2.1 p.2.2).card := by
      apply Finset.sum_le_sum
      intro p _
      simp [cost,deps,fArgs]
    _ ≤ ∑ p∈all,(F.fibre p.1 p.2.1 p.2.2).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (n+m)*blocks q w := by
      have E : (Finset.univ : Finset Bool)={false,true} := by decide
      simp only [all,Finset.sum_product]
      simp_rw [F.sum_fibres,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [E,Finset.sum_insert (by decide),Finset.sum_singleton]
      simp only [shore,Bool.false_eq_true,ite_false,ite_true]
      change blocks q w*n + blocks q w*m = (n+m)*blocks q w
      ring

theorem r_budget : F.rItems.length ≤ 2*q*2^w := by
  unfold rItems
  rw [job_len]
  have h (a : Key q w) (ha : a∈rowK q w) : F.cost a ≤ 2^w := by
    obtain ⟨s,j,rfl⟩ := rK_shape ha
    have hc := Finset.card_le_univ (F.used s j)
    simpa [cost,deps,rArgs,Fintype.card_finset] using (Nat.sub_le _ 1).trans hc
  have u (L : List (Key q w)) (h : ∀ a∈L,F.cost a ≤ 2^w) :
      (L.map F.cost).sum ≤ L.length*2^w := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have hl := ih (fun a ha => h a (by simp [ha]))
      have ha := h a (by simp)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  have e : (rowK q w).length=2*q := by simp [rowK,names,List.length_flatMap,Nat.mul_comm]
  exact e ▸ u _ h

theorem meet_num : F.mItems.length=q := by simp [F.mItemsE,names]

theorem o_num : F.oItems.length=q-1 := by simp [oItems,jobs,cost,deps,outs_len]

theorem size_budget : F.net.build.size+1 ≤ (n+m)*blocks q w + 2*q*(2^w+2) := by
  rw [F.net.len]
  change F.items.length+1 ≤ _
  rw [F.items_parts]
  simp only [List.length_append,F.meet_num,F.o_num]
  have h := F.qpos
  have hf := F.f_budget
  have hr := F.r_budget
  rw [Nat.mul_add]
  omega

theorem and_num : (F.net.build.gates.filter (fun g => decide (g.op=.and))).length=q := by
  change (((F.items.map (fun a => (⟨ops a,(F.args a).map (address (n+m) F.items)⟩ : Gate)))).filter _).length=q
  rw [List.filter_map,List.length_map]
  have hf : (F.fItems.filter (fun a => decide (ops a=.and)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have e := (job_mem _ _ _).mp ha
    obtain ⟨s,b,P,he⟩ := F.fK_shape e.1
    rcases a with ⟨k,i⟩
    change k=.fibre s b P at he
    subst k
    simp [ops]
  have hr : (F.rItems.filter (fun a => decide (ops a=.and)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have e := (job_mem _ _ _).mp ha
    obtain ⟨s,j,he⟩ := rK_shape e.1
    rcases a with ⟨k,i⟩
    change k=.rect s j at he
    subst k
    simp [ops]
  have hm : (F.mItems.filter (fun a => decide (ops a=.and)))=F.mItems := by
    apply List.filter_eq_self.mpr
    intro a ha
    rw [F.mItemsE] at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    simp [ops]
  have ho : (F.oItems.filter (fun a => decide (ops a=.and)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have e := List.mem_singleton.mp ((job_mem _ _ _).mp ha).1
    rcases a with ⟨k,i⟩
    change k=.finish at e
    subst k
    simp [ops]
  change (F.items.filter (fun a => decide (ops a=.and))).length=q
  rw [F.items_parts]
  simp only [List.filter_append,hf,hr,hm,ho,List.nil_append,List.append_nil,F.meet_num]

end Chart

end

end PEqualNP.Outside.L_lib_2753_aux

theorem PEqualNP.Outside.L_lib_2753 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m q w : Nat, 0 < w → w ≤ q →
  ∀ A : Fin q → Finset (Fin n), ∀ B : Fin q → Finset (Fin m),
  (∀ j, (A j).Nonempty ∧ (B j).Nonempty) →
  let N := n+m
  let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  let forks := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (N+j))
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.TopForm.IsAO2 N C ∧ C.output < N+C.size ∧
      ∀ j : Fin C.size, 0 < (pins C).count (N+j.val)
  let layered := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
    let edge := fun a b : Nat => ∃ j < C.size, b = N+j ∧ a ∈ (gate j).inputs
    ∃ tag : Nat → Nat, (∀ i < n, tag i = 0) ∧ (∀ i, n ≤ i → i < N → tag i = 1) ∧
      tag C.output = 2 ∧
      (∀ j < C.size, ((gate j).op = .or → ∀ v ∈ (gate j).inputs, tag v = tag (N+j)) ∧
        ((gate j).op = .and → (gate j).inputs.map tag = [0,1] ∧ tag (N+j) = 2)) ∧
      (∀ j ∈ forks C, tag (N+j) ≤ 1) ∧
      ∀ i ∈ forks C, ∀ j ∈ forks C, i ≠ j → ¬ Relation.TransGen edge (N+i) (N+j)
  let blocks := (q+w-1)/w
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ layered C ∧
    (C.gates.filter (fun g => decide (g.op = .and))).length = q ∧
    C.size+1 ≤ N*blocks + 2*q*(2^w+2) ∧
    (forks C).card ≤ (if w = 1 then 0 else 2*blocks*2^w) ∧
    ∀ (x : Fin n → Bool) (y : Fin m → Bool),
      C.eval (List.ofFn x ++ List.ofFn y) =
        decide (∃ j : Fin q, (∃ i ∈ A j, x i = true) ∧ (∃ i ∈ B j, y i = true)) := by
  intro n m q w hw hqw A B hA N pins forks legal layered blocks
  exact open PEqualNP.Outside.L_lib_2753_aux in by
    let fs : (s : Bool) → Fin q → Finset (Fin (shore n m s))
      | false => A
      | true => B
    have he (s : Bool) (j : Fin q) : (fs s j).Nonempty := by
      cases s
      · exact (hA j).1
      · exact (hA j).2
    let F : Chart n m q w := ⟨fs,he,hw,hqw⟩
    have agreeEq : (fun a b : Nat => Classical.propDecidable (a=b)) = instDecidableEqNat :=
      funext fun a => funext fun b => Subsingleton.elim _ _
    have ct (C : PEqualNP.CircuitLowerBounds.Circuit) (a : Nat) :
        @List.count Nat (@instBEqOfDecidableEq Nat (fun x y => Classical.propDecidable (x=y))) a (pins C) =
          (L_lib_2753_aux.pins C).count a := by
      rw [agreeEq]
      rfl
    have ef : forks F.net.build = L_lib_2753_aux.forks F.net.build (n+m) := by
      unfold forks L_lib_2753_aux.forks
      apply filter_agree
      intro i
      exact Iff.of_eq (congrArg (fun t : Nat => 2≤t) (ct F.net.build (N+i)))
    refine ⟨F.net.build,⟨F.net.isAO,F.net.out_ok,?_⟩,?_,
      F.and_num,F.size_budget,?_,?_⟩
    · intro i
      rw [ct]
      exact F.trimmed i
    · refine ⟨F.tag,?_,?_,?_,F.tag_rules,?_,?_⟩
      · intro i hi
        have ha : i<n+m := by omega
        change (if i < n+m then Chart.wireTag n (.inl i : Wire (Key q w)) else _) = _
        rw [ite_eq_left ha]
        exact if_pos hi
      · intro i hi hj
        change (if i < n+m then Chart.wireTag n (.inl i : Wire (Key q w)) else _) = _
        rw [ite_eq_left hj]
        exact if_neg (Nat.not_lt_of_ge hi)
      · exact (F.tag_addr F.root_ready.1).trans F.root_ready.2.1
      · intro i hi
        rw [ef] at hi
        exact F.fork_tag hi
      · intro i hi j hj _
        rw [ef] at hi hj
        exact F.no_paths hi hj
    · rw [ef]
      have h := F.fork_budget
      by_cases he : w=1 <;> simpa [he,blocks,Chart.blocks] using h
    · intro x y
      have L (i : Fin n) : (List.ofFn x++List.ofFn y).getD i.val false=x i := by
        rw [List.getD_append _ _ _ _ (by simpa using i.isLt),
          List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
      have R (i : Fin m) : (List.ofFn x++List.ofFn y).getD (n+i.val) false=y i := by
        rw [List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
      have hx : (List.ofFn x++List.ofFn y).length=n+m := by simp
      have hOut := F.output_value _ hx
      change F.net.build.eval (List.ofFn x++List.ofFn y)=true ↔ ∃ j : Fin q,
        (∃ i ∈ A j,(List.ofFn x++List.ofFn y).getD i.val false=true) ∧
        (∃ i ∈ B j,(List.ofFn x++List.ofFn y).getD (n+i.val) false=true) at hOut
      simp_rw [L,R] at hOut
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        exact @decide_eq_true _ (Classical.propDecidable _) (hOut.mp h)
      · intro h
        exact hOut.mpr (@of_decide_eq_true _ (Classical.propDecidable _) h)
