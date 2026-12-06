import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2248_aux

open Finset PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def GateOK (N : ℕ) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 ∧ ∀ w∈g.inputs, w < N

def seq (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i : Fin gs.length, GateOK (n+i.val) gs[i]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl step w

theorem run_len (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  unfold run
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

theorem step_old (w : List Bool) (g : Gate) {i : ℕ} (h : i<w.length) :
    (step w g).getD i false = w.getD i false := by
  have hk : i < (step w g).length := by simp [step]; omega
  rw [List.getD_eq_getElem _ _ hk,List.getD_eq_getElem _ _ h]
  exact List.getElem_append_left h

theorem step_new (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step,List.getD_append_right]

theorem run_old (gs : List Gate) (w : List Bool) {i : ℕ} (h : i<w.length) :
    (run gs w).getD i false = w.getD i false := by
  unfold run
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (step w g) (by simp [step]; omega),step_old _ _ h]

theorem seq_cons {n : ℕ} {g : Gate} {gs : List Gate} :
    seq n (g::gs) ↔ GateOK n g ∧ seq (n+1) gs := by
  constructor
  · intro h
    refine ⟨by simpa using h ⟨0,by simp⟩,?_⟩
    intro j
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h ⟨j.val+1,by simpa using j.isLt⟩
  · rintro ⟨h,hg⟩ ⟨j,hj⟩
    cases j with
    | zero => exact h
    | succ j =>
      have e := hg ⟨j,by simpa using hj⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

theorem seq_append {n : ℕ} {a b : List Gate} :
    seq n (a++b) ↔ seq n a ∧ seq (n+a.length) b := by
  induction a generalizing n with
  | nil => simp [seq]
  | cons g a ih =>
    simp only [List.cons_append,seq_cons,List.length_cons,ih]
    rw [show n + (a.length + 1) = (n+1)+a.length by omega]
    exact and_assoc.symm

theorem ok_of_circuit (C : Circuit) {n : ℕ} (h : Monotone2 C) (b : ReadsBack n C) :
    seq n C.gates := by
  intro i
  obtain ⟨h₁,h₂⟩ := h _ (List.getElem_mem i.isLt)
  refine ⟨by simpa using h₁,h₂,?_⟩
  have a : gateAt C i.val = C.gates[i.val] := List.getD_eq_getElem _ _ i.isLt
  change ∀ w ∈ C.gates[i.val].inputs, w < n+i.val
  rw [← a]
  exact b i.val i.isLt

theorem circuit_of_ok {n : ℕ} {gs : List Gate} (h : seq n gs) (o : ℕ) :
    Monotone2 (⟨gs,o⟩ : Circuit) ∧ ReadsBack n (⟨gs,o⟩ : Circuit) := by
  constructor
  · intro g hg
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hg
    rw [← hi']
    exact ⟨by simpa using (h ⟨i,hi⟩).1,(h ⟨i,hi⟩).2.1⟩
  · intro j hj
    have a : gateAt ⟨gs,o⟩ j = gs[j] := List.getD_eq_getElem _ _ hj
    rw [a]
    exact (h ⟨j,hj⟩).2.2

def oneHot {a : ℕ} (i : Fin a) : List Bool :=
  List.ofFn (fun j : Fin a => decide (j=i))

theorem hot_len {a : ℕ} (i : Fin a) : (oneHot i).length = a := List.length_ofFn

theorem hot_at {a : ℕ} (i j : Fin a) :
    (oneHot i).getD j.val false = decide (j=i) := by
  rw [List.getD_eq_getElem _ _ (by rw [hot_len]; exact j.isLt)]
  simp [oneHot]

def live {m p : ℕ} (F : Fin m → Fin p → Bool) (j : Fin m) : Prop := ∃ c, F j c = true

instance {m p : ℕ} (F : Fin m → Fin p → Bool) (j : Fin m) : Decidable (live F j) :=
  inferInstanceAs (Decidable (∃ c, F j c = true))

noncomputable def extra {n m p : ℕ} (π : Fin n → Fin m) (F : Fin m → Fin p → Bool) : ℕ := by
  classical
  exact ((univ : Finset (Fin n)).filter (fun i => live F (π i))).card -
    ((univ : Finset (Fin m)).filter (live F)).card

def fits {a m p : ℕ} (F : Fin m → Fin p → Bool) (label : Fin a → Fin m) (k : ℕ) : Prop :=
  ∃ gs : List Gate, seq a gs ∧ gs.length ≤ k ∧
    ∀ c : Fin p, ∃ w < a+gs.length, ∀ i : Fin a,
      (run gs (oneHot i)).getD w false = F (label i) c

inductive Val where
  | const (b : Bool)
  | wire (w : ℕ)
  deriving DecidableEq

def Val.eval (w : List Bool) : Val → Bool
  | .const b => b
  | .wire j => w.getD j false

def Valid (N : ℕ) : Val → Prop
  | .const _ => True
  | .wire j => j < N

def combine (isAnd : Bool) (l r : Bool) : Bool := if isAnd then l && r else l || r

def make (isAnd : Bool) (a b : ℕ) : Gate :=
  ⟨if isAnd then .and else .or, [a,b]⟩

def simplified (isAnd : Bool) (a b : Val) : Val ⊕ Gate :=
  match a,b with
  | .const c,.const d => .inl (.const (combine isAnd c d))
  | .const c,.wire j | .wire j,.const c =>
      if c=isAnd then .inl (.wire j) else .inl (.const c)
  | .wire i,.wire j => if i=j then .inl (.wire i) else .inr (make isAnd i j)

def simpGate (op : GateOp) (vs : List Val) : Val ⊕ Gate :=
  match op,vs with
  | .and, [] => .inl (.const true)
  | .and, [a] => .inl a
  | .and, [a,b] => simplified true a b
  | .or, [a] => .inl a
  | .or, [a,b] => simplified false a b
  | _,_ => .inl (.const false)

theorem simp_binary (a b : Val) (isAnd : Bool) (w : List Bool)
    (ha : Valid w.length a) (hb : Valid w.length b) :
    match simplified isAnd a b with
    | .inl v => Valid w.length v ∧ v.eval w = combine isAnd (a.eval w) (b.eval w)
    | .inr G => GateOK w.length G ∧
        G.op.eval (G.inputs.map fun u => w.getD u false) = combine isAnd (a.eval w) (b.eval w) := by
  cases a with
  | const a =>
    cases a <;> cases b <;> cases isAnd <;>
      simp only [Valid] at ha hb <;>
      simp [simplified,make,GateOK,Valid,Val.eval,combine,GateOp.eval,ha,hb]
  | wire i =>
    cases b with
    | const b =>
      cases b <;> cases isAnd <;>
        simp only [Valid] at ha hb <;>
        simp [simplified,make,GateOK,Valid,Val.eval,combine,GateOp.eval,ha,hb]
    | wire j =>
      simp only [Valid] at ha hb
      by_cases he : i=j <;> cases isAnd <;>
        simp [simplified,make,GateOK,Valid,Val.eval,combine,GateOp.eval,ha,hb,he]

theorem simp_gate (op : GateOp) (vs : List Val) (w : List Bool) (ho : op=.and ∨ op=.or)
    (hl : vs.length ≤ 2) (hv : ∀ v∈vs, Valid w.length v) :
    match simpGate op vs with
    | .inl v => Valid w.length v ∧ v.eval w = op.eval (vs.map (Val.eval w))
    | .inr g => GateOK w.length g ∧ (g.op.eval (g.inputs.map fun u => w.getD u false)) =
        op.eval (vs.map (Val.eval w)) := by
  cases vs with
  | nil => rcases ho with rfl|rfl <;> simp [simpGate,Valid,Val.eval,GateOp.eval]
  | cons a r =>
    cases r with
    | nil => rcases ho with rfl|rfl <;> simp [simpGate,GateOp.eval,hv]
    | cons b r =>
      have H : r=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst r
      have a' := hv a (by simp)
      have b' := hv b (by simp)
      rcases ho with rfl|rfl
      · simpa [simpGate,GateOp.eval,combine] using simp_binary a b true w a' b'
      · simpa [simpGate,GateOp.eval,combine] using simp_binary a b false w a' b'

structure State where
  gs : List Gate
  vals : List Val
  removed : ℕ

def get (l : List Val) (j : ℕ) : Val := l.getD j (.const false)

def advance (n : ℕ) (R : State) (g : Gate) : State :=
  match simpGate g.op (g.inputs.map (get R.vals)) with
  | .inl v => ⟨R.gs,R.vals++[v],R.removed+1⟩
  | .inr G => ⟨R.gs++[G],R.vals++[.wire (n+R.gs.length)],R.removed⟩

def restr (n : ℕ) (gs : List Gate) (R : State) := gs.foldl (advance n) R

theorem vals_len (n : ℕ) (g : Gate) (R : State) :
    (advance n R g).vals.length = R.vals.length+1 := by
  unfold advance
  split <;> simp

theorem restr_size (n : ℕ) (gs : List Gate) (R : State) :
    (restr n gs R).gs.length + (restr n gs R).removed = R.gs.length+R.removed+gs.length := by
  unfold restr
  induction gs generalizing R with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons,ih]
    unfold advance
    split <;> simp <;> omega

theorem restr_removed (n : ℕ) (gs : List Gate) (R : State) :
    R.removed ≤ (restr n gs R).removed := by
  unfold restr
  induction gs generalizing R with
  | nil => exact le_rfl
  | cons g gs ih =>
    apply le_trans _ (ih (advance n R g))
    unfold advance
    split <;> simp

theorem nth_old {V : Type} (s : List V) (x d : V) {i : ℕ} (hi : i<s.length) :
    (s++[x]).getD i d = s.getD i d := by
  have h : i < (s++[x]).length := by simp; omega
  rw [List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _ hi]
  exact List.getElem_append_left hi

theorem nth_new {V : Type} (s : List V) (x d : V) :
    (s++[x]).getD s.length d = x := by simp [List.getD_append_right]

theorem continuous (R : State) (n N : ℕ) (gs : List Gate)
    (has : seq n R.gs) (hlen : R.vals.length=N)
    (valid : ∀ k<N, Valid (n+R.gs.length) (get R.vals k)) (hg : seq N gs) :
    seq n (restr n gs R).gs ∧ (restr n gs R).vals.length=N+gs.length ∧
      ∀ k < N+gs.length, Valid (n+(restr n gs R).gs.length) (get (restr n gs R).vals k) := by
  induction gs generalizing R N with
  | nil => simpa [restr,hlen] using (⟨has,hlen,valid⟩ :
      seq n R.gs ∧ R.vals.length=N ∧ ∀ k<N, Valid (n+R.gs.length) (get R.vals k))
  | cons g gs ih =>
    obtain ⟨ops,cnt,back⟩ := (seq_cons.mp hg).1
    let T := g.inputs.map (get R.vals)
    have hT : ∀ v∈T, Valid (n+R.gs.length) v := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact valid _ (back w hw)
    have tr := simp_gate g.op T (List.replicate (n+R.gs.length) false) ops
      (by simpa [T] using cnt) (by simpa using hT)
    have nextlen : (advance n R g).vals.length=N+1 := by rw [vals_len,hlen]
    have done := ih (R := advance n R g) (N := N+1)
    have it : seq n (advance n R g).gs ∧ ∀ k<N+1,
        Valid (n+(advance n R g).gs.length) (get (advance n R g).vals k) := by
      change (match simpGate g.op T with | .inl v => _ | .inr G => _) at tr
      cases he : simpGate g.op T with
      | inl v =>
        rw [he] at tr
        have vOK : Valid (n+R.gs.length) v := by simpa using tr.1
        have ha : advance n R g = ⟨R.gs,R.vals++[v],R.removed+1⟩ := by
          unfold advance; change (match simpGate g.op T with | .inl v => _ | .inr G => _) = _
          rw [he]
        rw [ha]
        refine ⟨has,?_⟩
        intro k hk
        by_cases ke : k<N
        · rw [show get (R.vals++[v]) k = get R.vals k from nth_old _ _ _ (hlen.symm ▸ ke)]
          exact valid k ke
        · have kk : k=R.vals.length := by omega
          subst k
          simpa [get,nth_new] using vOK
      | inr G =>
        rw [he] at tr
        have gOK : GateOK (n+R.gs.length) G := by simpa using tr.1
        have ha : advance n R g = ⟨R.gs++[G],R.vals++[.wire (n+R.gs.length)],R.removed⟩ := by
          unfold advance; change (match simpGate g.op T with | .inl v => _ | .inr G => _) = _
          rw [he]
        rw [ha]
        refine ⟨seq_append.mpr ⟨has,seq_cons.mpr ⟨gOK,by simp [seq]⟩⟩,?_⟩
        intro k hk
        by_cases ke : k<N
        · rw [show get (R.vals++[.wire (n+R.gs.length)]) k = get R.vals k from
            nth_old _ _ _ (hlen.symm ▸ ke)]
          have e := valid k ke
          cases hv' : get R.vals k with
          | const b => trivial
          | wire v =>
            rw [hv'] at e
            change v<n+R.gs.length at e
            simp only [Valid,List.length_append,List.length_singleton]
            omega
        · have kk : k=R.vals.length := by omega
          subst k
          simp [get,nth_new,Valid]
    obtain ⟨A,B,D⟩ := done it.1 nextlen it.2 (seq_cons.mp hg).2
    have ar : N+(g::gs).length = N+1+gs.length := by simp; omega
    rw [ar]
    exact ⟨A,B,D⟩

theorem val_old (w : List Bool) (g : Gate) {v : Val} (h : Valid w.length v) :
    v.eval (step w g) = v.eval w := by
  cases v with
  | const b => rfl
  | wire z => exact step_old _ _ h

theorem restr_eval (n N : ℕ) (gs : List Gate) (R : State) (x y : List Bool)
    (hn : x.length=n) (ho : y.length=N) (hlen : R.vals.length=N)
    (has : seq n R.gs)
    (hv : ∀ k<N, Valid (n+R.gs.length) (get R.vals k))
    (hm : ∀ k<N, (get R.vals k).eval (run R.gs x) = y.getD k false)
    (hs : seq N gs) :
    ∀ k < N+gs.length,
      (get (restr n gs R).vals k).eval (run (restr n gs R).gs x) = (run gs y).getD k false := by
  induction gs generalizing R N y with
  | nil => simpa [restr,run] using hm
  | cons g gs ih =>
    obtain ⟨hG,hgs⟩ := seq_cons.mp hs
    have yy : (step y g).length=N+1 := by simp [step,ho]
    have hnext := continuous R n N [g] has hlen hv (seq_cons.mpr ⟨hG,by simp [seq]⟩)
    have hnext' : seq n (advance n R g).gs ∧ (advance n R g).vals.length=N+1 ∧
        ∀ k<N+1, Valid (n+(advance n R g).gs.length) (get (advance n R g).vals k) := hnext
    let w := run R.gs x
    have wl : w.length=n+R.gs.length := by rw [run_len,hn]
    let T := g.inputs.map (get R.vals)
    have hT : ∀ v∈T, Valid w.length v := by
      intro v hk
      change v ∈ g.inputs.map (get R.vals) at hk
      obtain ⟨k,hm',rfl⟩ := List.mem_map.mp hk
      rw [wl]
      exact hv k (hG.2.2 _ hm')
    have tr := simp_gate g.op T w hG.1 (by simpa [T] using hG.2.1) hT
    have eqvals : T.map (Val.eval w) = g.inputs.map (fun k => y.getD k false) := by
      unfold T
      rw [List.map_map]
      apply List.map_congr_left
      intro k hk
      exact hm k (hG.2.2 _ hk)
    have advance_agrees : ∀ k<N+1, (get (advance n R g).vals k).eval (run (advance n R g).gs x) =
        (step y g).getD k false := by
      intro k hk
      cases he : simpGate g.op T with
      | inl v =>
        rw [he] at tr
        have ha : advance n R g = ⟨R.gs,R.vals++[v],R.removed+1⟩ := by
          unfold advance; change (match simpGate g.op T with | .inl v => _ | .inr G => _) = _
          rw [he]
        rw [ha]
        by_cases ke : k<N
        · rw [step_old _ _ (ho.symm ▸ ke)]
          rw [show get (R.vals++[v]) k = get R.vals k from nth_old _ _ _ (hlen.symm ▸ ke)]
          exact hm k ke
        · have h : k=N := by omega
          rw [h,← hlen]
          simp only [get,nth_new]
          rw [hlen,← ho,step_new]
          exact tr.2.trans (congrArg g.op.eval eqvals)
      | inr G =>
        rw [he] at tr
        have ha : advance n R g = ⟨R.gs++[G],R.vals++[.wire (n+R.gs.length)],R.removed⟩ := by
          unfold advance; change (match simpGate g.op T with | .inl v => _ | .inr G => _) = _
          rw [he]
        rw [ha]
        have run_eq : run (R.gs++[G]) x = step w G := by simp [run,w,List.foldl_append]
        simp only [run_eq]
        by_cases ke : k<N
        · rw [step_old y g (ho.symm ▸ ke)]
          have eq : get (R.vals++[.wire (n+R.gs.length)]) k = get R.vals k :=
            nth_old _ _ _ (hlen.symm ▸ ke)
          rw [eq,val_old _ _ (by rw [wl]; exact hv k ke)]
          exact hm k ke
        · have h : k=N := by omega
          rw [h,← hlen]
          simp only [get,nth_new,Val.eval]
          rw [← wl,step_new,hlen,← ho,step_new]
          exact tr.2.trans (congrArg g.op.eval eqvals)
    have Q := ih (R := advance n R g) (N := N+1) (y := step y g)
      yy hnext'.2.1 hnext'.1 hnext'.2.2 advance_agrees hgs
    intro k hk
    exact Q k (by simp at hk; omega)

theorem value_duplicate (n : ℕ) (R : State) (g : Gate) (d : ℕ)
    (h : GateOK R.vals.length g) (zero : get R.vals d = .const false)
    (ref : d ∈ g.inputs) :
    R.removed < (advance n R g).removed := by
  have z : Val.const false ∈ g.inputs.map (get R.vals) := List.mem_map.mpr ⟨d,ref,zero⟩
  let T := g.inputs.map (get R.vals)
  change Val.const false ∈ T at z
  have len : T.length ≤ 2 := by simpa [T] using h.2.1
  have tr : ∃ v, simpGate g.op T = .inl v := by
    cases hT : T with
    | nil => exact (List.not_mem_nil (hT ▸ z)).elim
    | cons a r =>
      cases r with
      | nil => rcases h.1 with e|e <;> simp [e,simpGate]
      | cons b r =>
        have l' := hT ▸ len
        have hr : r=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at l'; omega)
        subst r
        have hz : Val.const false ∈ [a,b] := hT ▸ z
        have eq : Val.const false=a ∨ Val.const false=b := by simpa using hz
        rcases eq with e|e
        · subst a
          rcases h.1 with eg|eg <;> cases b <;> simp [eg,simpGate,simplified]
        · subst b
          rcases h.1 with eg|eg <;> cases a <;> simp [eg,simpGate,simplified]
  obtain ⟨v,hv⟩ := tr
  have eq : advance n R g = ⟨R.gs,R.vals++[v],R.removed+1⟩ := by simp [advance,T] at hv ⊢; rw [hv]
  rw [eq]
  exact Nat.lt_succ_self _

theorem retain (n : ℕ) (gs : List Gate) (R : State) {d : ℕ} (hd : d < R.vals.length) :
    get (restr n gs R).vals d = get R.vals d := by
  induction gs generalizing R with
  | nil => rfl
  | cons g gs ih =>
    change get (restr n gs (advance n R g)).vals d = _
    rw [ih _ (by rw [vals_len]; omega)]
    unfold advance
    split <;> exact nth_old _ _ _ hd

theorem ignores (d : ℕ) (gs : List Gate) (x y : List Bool)
    (hlen : x.length=y.length) (hd : d < x.length)
    (same : ∀ k<x.length, k≠d → x.getD k false = y.getD k false)
    (seqx : seq x.length gs) (no : ∀ G ∈ gs, d ∉ G.inputs) :
    ∀ i < x.length+gs.length, i≠d → (run gs x).getD i false = (run gs y).getD i false := by
  induction gs generalizing x y with
  | nil => simpa [run] using same
  | cons G gs ih =>
    have hx : (step x G).length=x.length+1 := by simp [step]
    have hy : (step y G).length=y.length+1 := by simp [step]
    obtain ⟨H,seqgs⟩ := seq_cons.mp seqx
    have eval : G.op.eval (G.inputs.map (fun i => x.getD i false)) =
        G.op.eval (G.inputs.map (fun i => y.getD i false)) := by
      congr 1
      apply List.map_congr_left
      intro i hi
      exact same i (H.2.2 i hi) (fun he => no G (by simp) (he ▸ hi))
    have head : ∀ k < (step x G).length, k≠d →
        (step x G).getD k false = (step y G).getD k false := by
      intro k hk hn
      by_cases h : k<x.length
      · rw [step_old x G h,step_old y G (hlen ▸ h)]
        exact same k h hn
      · have he : k=x.length := by omega
        rw [he,step_new,show (step y G).getD x.length false =
          G.op.eval (G.inputs.map (fun i => y.getD i false)) by rw [hlen,step_new]]
        exact eval
    intro i hi ne
    exact ih (step x G) (step y G) (by omega) (by omega) head
      (hx.symm ▸ seqgs) (fun g hg => no g (by simp [hg])) i (by simp at hi;omega) ne

theorem eval_mono (gs : List Gate) (x y : List Bool) (hn : x.length=y.length)
    (hm : ∀ i<x.length, x.getD i false ≤ y.getD i false) (hseq : seq x.length gs) :
    ∀ i<x.length+gs.length, (run gs x).getD i false ≤ (run gs y).getD i false := by
  induction gs generalizing x y with
  | nil => simpa [run] using hm
  | cons G gs ih =>
    have hx : (step x G).length=x.length+1 := by simp [step]
    have hy : (step y G).length=y.length+1 := by simp [step]
    obtain ⟨H,seqgs⟩ := seq_cons.mp hseq
    have hp : ∀ u ∈ G.inputs, x.getD u false ≤ y.getD u false :=
      fun u hu => hm u (H.2.2 u hu)
    have eval : G.op.eval (G.inputs.map (fun u => x.getD u false)) ≤
        G.op.eval (G.inputs.map (fun u => y.getD u false)) := by
      rcases H.1 with he|he
      · rw [he]
        simp only [GateOp.eval]
        cases xx : (G.inputs.map (fun u => x.getD u false)).all id
        · exact Bool.false_le _
        · rw [List.all_eq_true] at xx
          have yy : (G.inputs.map (fun u => y.getD u false)).all id = true := by
            rw [List.all_eq_true]
            intro b hb
            obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
            have h := hp i hi
            have h' := xx (x.getD i false) (List.mem_map.mpr ⟨i,hi,rfl⟩)
            cases a : x.getD i false <;> cases b : y.getD i false <;>
              simp_all [show ¬ (true ≤ false) by decide]
          rw [yy]
      · rw [he]
        simp only [GateOp.eval]
        cases xx : (G.inputs.map (fun u => x.getD u false)).any id
        · exact Bool.false_le _
        · obtain ⟨b,hb,hhi⟩ := List.any_eq_true.mp xx
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
          have h := hp i hi
          have yy : (G.inputs.map (fun u => y.getD u false)).any id = true := by
            apply List.any_eq_true.mpr
            refine ⟨y.getD i false,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
            cases a : x.getD i false <;> cases b : y.getD i false <;>
              simp_all [show ¬ (true ≤ false) by decide]
          rw [yy]
    have head : ∀ k < (step x G).length, (step x G).getD k false ≤ (step y G).getD k false := by
      intro k hk
      by_cases h : k<x.length
      · rw [step_old x G h,step_old y G (hn ▸ h)]
        exact hm k h
      · have he : k=x.length := by omega
        rw [he,step_new,show (step y G).getD x.length false =
          G.op.eval (G.inputs.map (fun i => y.getD i false)) by rw [hn,step_new]]
        exact eval
    intro i hi
    exact ih (step x G) (step y G) (by omega) head (hx.symm ▸ seqgs) i (by simp at hi;omega)

theorem has_pin {n m p : ℕ} {π : Fin n → Fin m} {F : Fin m → Fin p → Bool}
    (d : Fin n) (w : ℕ) (gs : List Gate) (hseq : seq n gs)
    {c : Fin p} (lt : w < n+gs.length)
    (outs : ∀ i : Fin n, (run gs (oneHot i)).getD w false = F (π i) c)
    (on : F (π d) c = true) (t : Fin n) (td : t≠d) (te : π t = π d)
    (off : ∃ e : Fin n, F (π e) c=false) :
    ∃ G∈gs, d.val∈G.inputs := by
  by_contra! none
  obtain ⟨e,he⟩ := off
  let z := List.replicate n false
  have hz : z.length=n := by simp [z]
  have nw : w ≠ d.val := by
    intro h
    have outT := outs t
    rw [h,run_old _ _ (by rw [hot_len]; exact d.isLt),hot_at,te,on] at outT
    simp [td.symm] at outT
  let g := run gs z
  have eq : (run gs (oneHot d)).getD w false = g.getD w false := by
    apply ignores d.val gs (oneHot d) z (by rw [hot_len,hz])
      (by rw [hot_len]; exact d.isLt) _ ((hot_len d).symm ▸ hseq) none w (by rwa [hot_len]) nw
    intro k hk ne
    let v : Fin n := ⟨k,by simpa [hot_len] using hk⟩
    have hv : v ≠ d := fun he => ne (congrArg Fin.val he)
    change (oneHot d).getD v.val false = _
    rw [hot_at]
    simp [z,List.getD_replicate,hv]
  have H := eval_mono gs z (oneHot e) (by rw [hz,hot_len])
    (fun k _ => by simp [z,List.getD_replicate]) (hz.symm ▸ hseq) w (by rwa [hz])
  change g.getD w false ≤ _ at H
  rw [← eq,outs d,on,outs e,he] at H
  exact (by decide : ¬ (true ≤ false)) H

theorem keeps_old_zero (n N : ℕ) (gs : List Gate) (R : State) (h : seq N gs)
    (hN : R.vals.length=N) {d : ℕ} (hd : d<N) (hz : get R.vals d=.const false)
    (pin : ∃ g∈gs, d ∈ g.inputs) :
    R.removed < (restr n gs R).removed := by
  induction gs generalizing R N with
  | nil => simp at pin
  | cons g gs ih =>
    obtain ⟨G,Q⟩ := seq_cons.mp h
    change R.removed < (restr n gs (advance n R g)).removed
    by_cases read : d ∈ g.inputs
    · exact (value_duplicate n R g d (hN.symm ▸ G) hz read).trans_le
        (restr_removed n gs (advance n R g))
    · have L : (advance n R g).vals.length=N+1 := by rw [vals_len,hN]
      have hd' : d<N+1 := by omega
      have pin' : ∃ b∈gs, d ∈ b.inputs := by
        obtain ⟨b,hb,h'⟩ := pin
        rcases List.mem_cons.mp hb with hb|hb
        · exact (read (hb ▸ h')).elim
        · exact ⟨b,hb,h'⟩
      have hz' : get (advance n R g).vals d = .const false := by
        have e := retain n [g] R (hN.symm ▸ hd)
        exact e.trans hz
      exact (restr_removed n [g] R).trans_lt (ih (N+1) (advance n R g) Q L hd' hz' pin')

def eraseVals {n : ℕ} (d : Fin (n+1)) : List Val :=
  List.ofFn (fun i : Fin (n+1) =>
    if i=d then .const false else .wire (if i.val<d.val then i.val else i.val-1))

theorem eraseAt {n : ℕ} (d i : Fin (n+1)) :
    get (eraseVals d) i.val =
      if i=d then .const false else .wire (if i.val<d.val then i.val else i.val-1) := by
  have h : i.val < (eraseVals d).length := by
    rw [show (eraseVals d).length=n+1 from List.length_ofFn]
    exact i.isLt
  rw [get,List.getD_eq_getElem _ _ h]
  exact List.getElem_ofFn _

theorem eraseAbove {n : ℕ} (d : Fin (n+1)) (i : Fin n) :
    get (eraseVals d) (d.succAbove i).val = .wire i.val := by
  rw [eraseAt,if_neg (Fin.succAbove_ne _ _)]
  congr 1
  by_cases hi : i.castSucc < d
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    have e : i.val < d.val := hi
    exact if_pos e
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)]
    have e : d.val ≤ i.val := le_of_not_gt hi
    change (if i.val+1<d.val then i.val+1 else i.val+1-1) = i.val
    rw [if_neg (by omega)]
    omega

theorem erase_cases {n : ℕ} (d i : Fin (n+1)) : i=d ∨ ∃ j : Fin n, d.succAbove j=i := by
  by_cases h : i=d
  · exact .inl h
  · exact .inr (Fin.exists_succAbove_eq h)

theorem erase_valid {n : ℕ} (d : Fin (n+1)) :
    ∀ k < n+1, Valid n (get (eraseVals d) k) := by
  intro k hk
  let i : Fin (n+1) := ⟨k,hk⟩
  change Valid n (get (eraseVals d) i.val)
  rcases erase_cases d i with he|⟨j,he⟩
  · rw [he,eraseAt,if_pos rfl]
    trivial
  · rw [← he,eraseAbove]
    exact j.isLt

theorem erase_hot {n : ℕ} (d : Fin (n+1)) (i : Fin n) :
    ∀ k < n+1, (get (eraseVals d) k).eval (oneHot i) = (oneHot (d.succAbove i)).getD k false := by
  intro k hk
  let j : Fin (n+1) := ⟨k,hk⟩
  change (get (eraseVals d) j.val).eval (oneHot i) = (oneHot (d.succAbove i)).getD j.val false
  rw [hot_at]
  rcases erase_cases d j with he|⟨l,he⟩
  · rw [he,eraseAt,if_pos rfl]
    simp [Val.eval,(Fin.succAbove_ne d i).symm]
  · rw [← he,eraseAbove]
    change (oneHot i).getD l.val false = _
    rw [hot_at]
    simp [Fin.succAbove_right_inj]

theorem erase_one {n m p : ℕ} (π : Fin (n+1) → Fin m) (F : Fin m → Fin p → Bool)
    (d t : Fin (n+1)) (h : t≠d) (ht : π t = π d) (hs : Function.Surjective π)
    (mixed : ∀ c, ∃ x y, F x c ≠ F y c) (k : ℕ) (has : fits F π k) :
    ∃ l, fits F (π ∘ d.succAbove) l ∧ l + (if live F (π d) then 1 else 0) ≤ k := by
  classical
  obtain ⟨gs,hg,hk,hout⟩ := has
  let R : State := ⟨[],eraseVals d,0⟩
  let A := restr n gs R
  have props := continuous R n (n+1) gs (by simp [R,seq]) (by simp [R,eraseVals])
    (by simpa [R] using erase_valid d) hg
  have sh : Function.Surjective (π ∘ d.succAbove) := by
    intro j
    obtain ⟨q,hq⟩ := hs j
    rcases erase_cases d q with hqd|⟨i,hi⟩
    · obtain ⟨i,hi⟩ := (erase_cases d t).resolve_left h
      exact ⟨i,by change π (d.succAbove i)=j; rw [hi,ht,← hqd,hq]⟩
    · exact ⟨i,by simpa [hi] using hq⟩
  refine ⟨A.gs.length,⟨A.gs,props.1,le_rfl,?_⟩,?_⟩
  · intro c
    obtain ⟨w,hw,H⟩ := hout c
    have hv := props.2.2 w hw
    have sem (i : Fin n) : (get A.vals w).eval (run A.gs (oneHot i)) = F (π (d.succAbove i)) c := by
      have he := restr_eval n (n+1) gs R (oneHot i) (oneHot (d.succAbove i)) (hot_len i)
        (hot_len _) (by simp [R,eraseVals]) (by simp [R,seq])
        (by simpa [R] using erase_valid d) (by simpa [R,run] using erase_hot d i) hg w hw
      exact he.trans (H (d.succAbove i))
    cases he : get A.vals w with
    | const b =>
      obtain ⟨x,y,hxy⟩ := mixed c
      obtain ⟨i,hi⟩ := sh x
      obtain ⟨j,hj⟩ := sh y
      have a := sem i
      have b' := sem j
      rw [he] at a b'
      exact (hxy ((show b = F x c by simpa [Val.eval,Function.comp_def] using hi ▸ a).symm.trans
        (show b = F y c by simpa [Val.eval,Function.comp_def] using hj ▸ b'))).elim
    | wire j =>
      refine ⟨j,?_ ,?_⟩
      · change Valid (n+A.gs.length) (get A.vals w) at hv
        rw [he] at hv
        exact hv
      · intro i; simpa [he,Val.eval] using sem i
  · have hs' : A.gs.length + A.removed = gs.length := by
      simpa [A,R] using restr_size n gs R
    by_cases is : live F (π d)
    · obtain ⟨c,hc⟩ := is
      obtain ⟨w,hw,hout⟩ := hout c
      have off : ∃ e : Fin (n+1), F (π e) c=false := by
        obtain ⟨x,y,hn⟩ := mixed c
        obtain ⟨i,hi⟩ := hs x
        obtain ⟨j,hj⟩ := hs y
        cases hx : F x c
        · exact ⟨i,hi.symm ▸ hx⟩
        · exact ⟨j,hj.symm ▸ (Bool.eq_false_iff.mpr (fun he => hn (hx.trans he.symm)))⟩
      have pin := has_pin d w gs hg hw hout hc t h ht off
      have zero : get R.vals d.val = .const false := by change get (eraseVals d) d.val = _; rw [eraseAt,if_pos rfl]
      have pos : 0 < A.removed := keeps_old_zero n (n+1) gs R hg (by simp [R,eraseVals]) d.isLt zero pin
      rw [if_pos (show live F (π d) from ⟨c,hc⟩)]
      omega
    · rw [if_neg is]
      omega

theorem adding_one {n m p : ℕ} (π : Fin (n+1) → Fin m) (F : Fin m → Fin p → Bool)
    (d t : Fin (n+1)) (h : t≠d) (ht : π t = π d)
    (hs : Function.Surjective π) (mixed : ∀ c, ∃ x y, F x c ≠ F y c)
    (k : ℕ) (has : fits F (π ∘ d.succAbove) k) :
    fits F π (k + (if live F (π d) then 1 else 0)) := by
  classical
  obtain ⟨t',Ht⟩ := (erase_cases d t).resolve_left h
  obtain ⟨gs,hg,hk,outs⟩ := has
  let b := live F (π d)
  let B : List Gate := if b then [make false t.val d.val] else []
  have lengthB : B.length = if b then 1 else 0 := by
    by_cases hb : b <;> simp [B,hb]
  have seqB : seq (n+1) B := by
    by_cases hb : b
    · rw [show B=[make false t.val d.val] by simp [B,hb]]
      apply seq_cons.mpr
      refine ⟨⟨by simp [make],by simp [make],?_⟩,by simp [seq]⟩
      intro w hw
      simp only [make,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact t.isLt
      · exact d.isLt
    · simp [B,hb,seq]
  let N := n+1+B.length
  let enc (i : Fin n) : Val :=
    if b ∧ i=t' then .wire (n+1) else .wire (d.succAbove i).val
  let R : State := ⟨B,List.ofFn enc,0⟩
  let A := restr (n+1) gs R
  have M (i : Fin n) : get R.vals i.val = enc i := by
    change get (List.ofFn enc) i.val = _
    rw [get,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
    simp
  have V : ∀ i<n, Valid N (get R.vals i) := by
    intro i hi
    change Valid N (get R.vals (⟨i,hi⟩ : Fin n).val)
    rw [M]
    unfold enc
    split
    · rename_i he
      simp [Valid,N,lengthB,he.1]
    · simp only [Valid,N]
      have lt := (d.succAbove (⟨i,hi⟩ : Fin n)).isLt
      omega
  have acc := continuous R (n+1) n gs seqB (by simp [R]) V hg
  have sizeA : A.gs.length ≤ k+(if b then 1 else 0) := by
    have hh := restr_size (n+1) gs R
    change A.gs.length+A.removed=B.length+0+gs.length at hh
    rw [lengthB] at hh
    omega
  refine ⟨A.gs,acc.1,sizeA,?_⟩
  intro c
  obtain ⟨w,hw,hW⟩ := outs c
  have valid := acc.2.2 w hw
  let getw := get A.vals w
  have htarg (j : Fin (n+1)) :
      getw.eval (run A.gs (oneHot j)) = F (π j) c := by
    let pick (j : Fin (n+1)) (h : j≠d) : Fin n :=
      Classical.choose ((erase_cases d j).resolve_left h)
    let y := if hj : j=d then
        if b then oneHot t' else List.replicate n false
      else oneHot (pick j hj)
    have ly : y.length=n := by
      by_cases hj : j=d
      · simp only [y,dif_pos hj]
        split <;> simp only [hot_len,List.length_replicate]
      · simp only [y,dif_neg hj,hot_len]
    have eqMain (i : Fin n) :
        (enc i).eval (run B (oneHot j)) = y.getD i.val false := by
      have wireRead (u : Fin (n+1)) :
          (run B (oneHot j)).getD u.val false = decide (u=j) := by
        rw [run_old _ _ (by rw [hot_len]; exact u.isLt),hot_at]
      have gateRead (hb : b) :
          (run B (oneHot j)).getD (n+1) false = (decide (t=j) || decide (d=j)) := by
        have eqB : B=[make false t.val d.val] := by simp [B,hb]
        rw [eqB]
        change (step (oneHot j) _).getD _ _ = _
        have hz := step_new (oneHot j) (make false t.val d.val)
        rw [hot_len j] at hz
        rw [hz]
        change ((oneHot j).getD t.val false || ((oneHot j).getD d.val false || false)) = _
        rw [hot_at,hot_at,Bool.or_false]
      unfold enc
      by_cases hj : j=d
      · subst j
        simp only [y,dif_pos rfl]
        by_cases hb : b
        · rw [if_pos hb,hot_at]
          by_cases hi : i=t'
          · rw [if_pos ⟨hb,hi⟩]
            change (run B (oneHot d)).getD (n+1) false = _
            rw [gateRead hb]
            simp [hi]
          · rw [if_neg (fun h => hi h.2)]
            change (run B (oneHot d)).getD (d.succAbove i).val false = _
            rw [wireRead]
            simp [hi,Fin.succAbove_ne]
        · rw [if_neg hb,if_neg (fun h => hb h.1)]
          change (run B (oneHot d)).getD (d.succAbove i).val false = _
          rw [wireRead]
          simp [Fin.succAbove_ne,List.getD_replicate]
      · have hpick : d.succAbove (pick j hj)=j := Classical.choose_spec ((erase_cases d j).resolve_left hj)
        simp only [y,dif_neg hj,hot_at]
        by_cases hb : b ∧ i=t'
        · rw [if_pos hb]
          change (run B (oneHot j)).getD (n+1) false = _
          rw [gateRead hb.1]
          have hg : d≠j := fun h => hj h.symm
          have e : t=j ↔ i=pick j hj := by
            constructor
            · intro he
              exact Fin.succAbove_right_injective ((congrArg d.succAbove hb.2).trans
                (Ht.trans (he.trans hpick.symm)))
            · intro he
              exact Ht.symm.trans ((congrArg d.succAbove (hb.2.symm.trans he)).trans hpick)
          simp [hg,e]
        · rw [if_neg hb]
          change (run B (oneHot j)).getD (d.succAbove i).val false = _
          rw [wireRead]
          have e : d.succAbove i = j ↔ i=pick j hj := by
            constructor
            · intro h
              exact Fin.succAbove_right_injective (h.trans hpick.symm)
            · intro h
              exact (congrArg d.succAbove h).trans hpick
          simp [e]
    have agrees : (getw.eval (run A.gs (oneHot j))) = (run gs y).getD w false := by
      apply restr_eval (n+1) n gs R (oneHot j) y (hot_len _) ly (by simp [R]) seqB V _ hg w hw
      intro i hi
      change (get R.vals (⟨i,hi⟩ : Fin n).val).eval _ = _
      rw [M]
      exact eqMain _
    rw [agrees]
    by_cases hj : j=d
    · subst j
      simp only [y,dif_pos rfl]
      by_cases hb : b
      · rw [if_pos hb,hW]
        simp [Function.comp_def,Ht,ht]
      · rw [if_neg hb]
        have no : F (π d) c = false := by
          cases hh : F (π d) c
          · rfl
          · exact (hb ⟨c,hh⟩).elim
        rw [no]
        obtain ⟨j',hj'⟩ : ∃ i : Fin n, F (π (d.succAbove i)) c = false := ⟨t',by rw [Ht,ht,no]⟩
        have hzero := eval_mono gs (List.replicate n false) (oneHot j') (by simp [hot_len])
          (fun k _ => by simp [List.getD_replicate]) (by simpa using hg) w (by simpa using hw)
        rw [hW,Function.comp_apply,hj'] at hzero
        cases he : (run gs (List.replicate n false)).getD w false <;>
          simp_all [show ¬ (true ≤ false) by decide]
    · simp only [y,dif_neg hj,hW,Function.comp_apply]
      have hpick : d.succAbove (pick j hj)=j := Classical.choose_spec ((erase_cases d j).resolve_left hj)
      rw [hpick]
  cases he : getw with
  | wire v =>
    have hv : Valid (n+1+A.gs.length) getw := valid
    rw [he] at hv
    exact ⟨v,hv,fun i => by simpa [he,Val.eval] using htarg i⟩
  | const k =>
    obtain ⟨x,z,hxz⟩ := mixed c
    obtain ⟨i,hi⟩ := hs x
    obtain ⟨j,hj⟩ := hs z
    have a := htarg i
    have b := htarg j
    rw [he,hi] at a
    rw [he,hj] at b
    exact (hxz (a.symm.trans b)).elim

theorem live_count {n m p : ℕ} (π : Fin n → Fin m) (F : Fin m → Fin p → Bool)
    (hs : Function.Surjective π) :
    ((univ : Finset (Fin m)).filter (live F)).card ≤
      ((univ : Finset (Fin n)).filter (fun i => live F (π i))).card := by
  classical
  apply card_le_card_of_surjOn π
  intro j hj
  obtain ⟨i,hi⟩ := hs j
  exact ⟨i,by simpa [hi] using (mem_filter.mp hj).2,hi⟩

theorem dropSurj {n m : ℕ} (π : Fin (n+1) → Fin m) (d t : Fin (n+1))
    (hs : Function.Surjective π) (h : t≠d) (ht : π t = π d) :
    Function.Surjective (π ∘ d.succAbove) := by
  intro j
  obtain ⟨q,hq⟩ := hs j
  rcases erase_cases d q with hqd|⟨i,hi⟩
  · obtain ⟨i,hi⟩ := (erase_cases d t).resolve_left h
    exact ⟨i,by change π (d.succAbove i)=j; rw [hi,ht,← hqd,hq]⟩
  · exact ⟨i,by simpa [hi] using hq⟩

theorem dropCost {n m p : ℕ} (π : Fin (n+1) → Fin m) (F : Fin m → Fin p → Bool)
    (d t : Fin (n+1)) (hs : Function.Surjective π) (h : t≠d) (ht : π t = π d) :
    extra π F = extra (π ∘ d.succAbove) F + (if live F (π d) then 1 else 0) := by
  classical
  let S := (univ : Finset (Fin (n+1))).filter (fun i => live F (π i))
  let T := (univ : Finset (Fin n)).filter (fun i => live F (π (d.succAbove i)))
  have H : T.card = (S.erase d).card := by
    apply card_bij (fun i _ => d.succAbove i)
    · intro i hi
      exact mem_erase.mpr ⟨Fin.succAbove_ne _ _,by simpa [S,T] using (mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact Fin.succAbove_right_injective he
    · intro j hj
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
      exact ⟨i,by simpa [T,hi] using (mem_filter.mp (mem_erase.mp hj).2).2,hi⟩
  have b := live_count (π ∘ d.succAbove) F (dropSurj π d t hs h ht)
  change ((univ : Finset (Fin m)).filter (live F)).card ≤ T.card at b
  have K : S.card = T.card + (if live F (π d) then 1 else 0) := by
    by_cases hh : live F (π d)
    · rw [if_pos hh,H,card_erase_add_one (by simp [S,hh])]
    · rw [if_neg hh,H,erase_eq_of_notMem (by simp [S,hh]),add_zero]
  change S.card-((univ : Finset (Fin m)).filter (live F)).card =
      T.card-((univ : Finset (Fin m)).filter (live F)).card + _
  omega

def transport {n m : ℕ} (e : Fin n ≃ Fin m) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map fun k => if hk : k<n then (e ⟨k,hk⟩).val else m+(k-n)⟩

theorem relabel {n m p : ℕ} (e : Fin n ≃ Fin m) (F : Fin m → Fin p → Bool) (k : ℕ) :
    fits F e k ↔ fits F (fun j : Fin m => j) k := by
  have size : n=m := by simpa using Fintype.card_congr e
  subst m
  let swapWire (p : Fin n ≃ Fin n) (u : ℕ) := if h : u<n then (p ⟨u,h⟩).val else u
  have sBound (p : Fin n ≃ Fin n) (u t : ℕ) (hu : u<n+t) :
      swapWire p u<n+t := by
    unfold swapWire
    split
    · rename_i h
      exact (p ⟨u,h⟩).isLt.trans_le (Nat.le_add_right n t)
    · exact hu
  have slist (p : Fin n ≃ Fin n) (gs : List Gate) :
      gs.map (transport p) =
        gs.map (fun g => ⟨g.op,g.inputs.map (swapWire p)⟩) := by
    apply List.map_congr_left
    intro g _
    unfold transport
    congr 1
    apply List.map_congr_left
    intro u _
    unfold swapWire
    split <;> simp_all <;> omega
  have zeroOnly (p : Fin n ≃ Fin n) (hn : n=0) (gs : List Gate) :
      gs.map (transport p) = gs := by
    rw [slist]
    have h : swapWire p = id := by
      funext u
      unfold swapWire
      exact dif_neg (by omega)
    simp [h]
  have transform (p : Fin n ≃ Fin n) (gs : List Gate) (i : Fin n) (h : seq n gs) :
      seq n (gs.map (transport p)) ∧
      ∀ w<n+gs.length, (run (gs.map (transport p)) (oneHot (p i))).getD (swapWire p w) false =
        (run gs (oneHot i)).getD w false := by
    let ren : Gate → Gate := fun g => ⟨g.op,g.inputs.map (swapWire p)⟩
    rw [slist p gs]
    constructor
    · intro j
      have hj : j.val < gs.length := by simpa using j.isLt
      have eq : (List.map ren gs)[j.val] = ren gs[j.val] := List.getElem_map ren
      change GateOK _ (List.map ren gs)[j.val]
      rw [eq]
      have H := h ⟨j.val,hj⟩
      refine ⟨H.1,by simpa [ren] using H.2.1,?_⟩
      intro u hu
      change u ∈ gs[j.val].inputs.map (swapWire p) at hu
      obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hu
      exact sBound p u j.val (H.2.2 _ hu')
    · have gen (gs : List Gate) (x y : List Bool)
          (N : ℕ) (xb : x.length=n+N) (yb : y.length=n+N)
          (well : seq (n+N) gs)
          (sim : ∀ w<n+N, x.getD (swapWire p w) false = y.getD w false) :
          ∀ w<n+N+gs.length, (run (gs.map ren) x).getD (swapWire p w) false =
            (run gs y).getD w false := by
        induction gs generalizing x y N with
        | nil => simpa [run] using sim
        | cons G gs ih =>
          obtain ⟨gok,rest⟩ := seq_cons.mp well
          have a : (step x (ren G)).length = n+(N+1) := by simp [step,xb,Nat.add_assoc]
          have b : (step y G).length = n+(N+1) := by simp [step,yb,Nat.add_assoc]
          have agree : ∀ w<n+(N+1), (step x (ren G)).getD (swapWire p w) false =
              (step y G).getD w false := by
            intro w hw
            by_cases hw' : w<n+N
            · rw [step_old _ _ (xb.symm ▸ sBound p w N hw'),step_old _ _ (yb.symm ▸ hw')]
              exact sim w hw'
            · have he : w=n+N := by omega
              have eq : swapWire p w = w := by unfold swapWire; exact dif_neg (by omega)
              rw [eq,he,show (step x (ren G)).getD (n+N) false =
                  (ren G).op.eval ((ren G).inputs.map (fun i => x.getD i false)) by rw [← xb,step_new],
                show (step y G).getD (n+N) false = G.op.eval _ by rw [← yb,step_new]]
              change G.op.eval ((G.inputs.map (swapWire p)).map _) = _
              rw [List.map_map]
              congr 1
              apply List.map_congr_left
              intro u hu
              exact sim u (gok.2.2 u hu)
          intro w hw
          exact ih (step x (ren G)) (step y G) (N+1) a b
            (by simpa [Nat.add_assoc] using rest) agree w (by simp at hw; omega)
      intro w hw
      apply gen gs (oneHot (p i)) (oneHot i) 0 (by simp [hot_len]) (by simp [hot_len])
        (by simpa using h) _ w (by simpa using hw)
      intro u hu
      have hu' : u<n := by simpa using hu
      let j : Fin n := ⟨u,hu'⟩
      have eq : swapWire p u = (p j).val := dif_pos hu'
      rw [eq,hot_at]
      change decide (p j=p i) = (oneHot i).getD j.val false
      rw [hot_at]
      simp
  constructor
  · rintro ⟨gs,hg,hk,hout⟩
    refine ⟨gs.map (transport e),?_,by simpa using hk,?_⟩
    · cases n with
      | zero => rwa [zeroOnly e rfl]
      | succ n => exact (transform e gs 0 hg).1
    · intro c
      obtain ⟨w,hw,ho⟩ := hout c
      refine ⟨swapWire e w,by simpa using sBound e w gs.length hw,?_⟩
      intro j
      have e' := (transform e gs (e.symm j) hg).2 w hw
      rw [e.apply_symm_apply] at e'
      exact e'.trans (by simpa using ho (e.symm j))
  · rintro ⟨gs,hg,hk,hout⟩
    refine ⟨gs.map (transport e.symm),?_,by simpa using hk,?_⟩
    · cases n with
      | zero => rwa [zeroOnly e.symm rfl]
      | succ n => exact (transform e.symm gs 0 hg).1
    · intro c
      obtain ⟨w,hw,ho⟩ := hout c
      refine ⟨swapWire e.symm w,by simpa using sBound e.symm w gs.length hw,?_⟩
      intro j
      have e' := (transform e.symm gs (e j) hg).2 w hw
      rw [e.symm_apply_apply] at e'
      exact e'.trans (ho (e j))

theorem main {m p : ℕ} (F : Fin m → Fin p → Bool) (mixed : ∀ c, ∃ x y, F x c ≠ F y c)
    {n : ℕ} (π : Fin n → Fin m) (hs : Function.Surjective π) (k : ℕ) :
    fits F π k ↔ ∃ h, fits F (fun j : Fin m => j) h ∧ h+extra π F ≤ k := by
  classical
  have grow {a : ℕ} {p' : Fin a → Fin m} {u v : ℕ} (huv : u≤v) :
      fits F p' u → fits F p' v := by
    rintro ⟨gs,hg,hk,ho⟩
    exact ⟨gs,hg,hk.trans huv,ho⟩
  by_cases inj : Function.Injective π
  · let e := Equiv.ofBijective π ⟨inj,hs⟩
    have cost : extra π F = 0 := by
      have equ : ((univ : Finset (Fin n)).filter (fun i => live F (π i))).card =
          ((univ : Finset (Fin m)).filter (live F)).card := by
        apply card_bij (fun i _ => π i)
        · intro i hi; simpa using (mem_filter.mp hi).2
        · intro i _ j _ he; exact inj he
        · intro j hj
          obtain ⟨i,hi⟩ := hs j
          exact ⟨i,by simpa [hi] using (mem_filter.mp hj).2,hi⟩
      unfold extra
      have A : ((univ : Finset (Fin n)).filter (fun i => live F (π i))).card =
          ((univ : Finset (Fin m)).filter (live F)).card := equ
      exact Nat.sub_eq_zero_of_le A.le
    rw [cost]
    constructor
    · intro h
      exact ⟨k,(relabel e F k).mp h,by simp⟩
    · rintro ⟨l,hl,hb⟩
      exact (relabel e F k).mpr (grow (by simpa using hb) hl)
  · cases n with
    | zero => exact (inj (fun i => i.elim0)).elim
    | succ n =>
      have ha : ∃ d t : Fin (n+1), t≠d ∧ π t=π d := by
        by_contra! h
        exact inj (fun a b e => by
          by_contra hne
          exact h b a hne e)
      obtain ⟨d,t,hd,ht⟩ := ha
      let ρ := π ∘ d.succAbove
      let q := if live F (π d) then 1 else 0
      have sur : Function.Surjective ρ := dropSurj π d t hs hd ht
      have cost : extra π F=extra ρ F+q := dropCost π F d t hs hd ht
      constructor
      · intro h
        obtain ⟨l,hl,bl⟩ := erase_one π F d t hd ht hs mixed k h
        obtain ⟨u,hu,bu⟩ := (main F mixed ρ sur l).mp hl
        exact ⟨u,hu,by omega⟩
      · rintro ⟨u,hu,bu⟩
        have hl := (main F mixed ρ sur (u+extra ρ F)).mpr ⟨u,hu,le_rfl⟩
        have H : fits F π (u+extra ρ F+q) :=
          adding_one π F d t hd ht hs mixed _ hl
        exact grow (by omega) H
termination_by n

theorem fits_eq {a m p : ℕ} (F : Fin m → Fin p → Bool) (label : Fin a → Fin m) (k : ℕ) :
    fits F label k ↔
      ∃ C : Circuit, Monotone2 C ∧ ReadsBack a C ∧ C.size ≤ k ∧
        ∀ c : Fin p, ∃ w < a+C.size, ∀ i : Fin a,
          (C.wires (List.ofFn (fun j : Fin a => decide (j=i)))).getD w false = F (label i) c := by
  constructor
  · rintro ⟨gs,hg,hk,ho⟩
    have ok := circuit_of_ok hg 0
    exact ⟨⟨gs,0⟩,ok.1,ok.2,hk,ho⟩
  · rintro ⟨C,hc,hb,hk,ho⟩
    exact ⟨C.gates,ok_of_circuit C hc hb,hk,ho⟩

end PEqualNP.Outside.L_lib_2248_aux

theorem PEqualNP.Outside.L_lib_2248 :
    ∀ (n m p : ℕ) (π : Fin n → Fin m) (F : Fin m → Fin p → Bool),
  Function.Surjective π → (∀ c, ∃ x y, F x c ≠ F y c) →
  let live := fun j : Fin m => ∃ c, F j c = true
  let extra := (Finset.univ.filter (fun i : Fin n => live (π i))).card -
    (Finset.univ.filter live).card
  let fits := fun (a : ℕ) (label : Fin a → Fin m) (k : ℕ) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack a C ∧ C.size ≤ k ∧
      ∀ c : Fin p, ∃ w < a+C.size, ∀ i : Fin a,
        (C.wires (List.ofFn (fun j : Fin a => decide (j = i)))).getD w false = F (label i) c
  ∀ k, fits n π k ↔ ∃ h, fits m (fun j => j) h ∧ h+extra ≤ k := by
  intro n m p π F hs hm lv ex fs k
  have ef (a : ℕ) (label : Fin a → Fin m) (b : ℕ) :
      fs a label b ↔ PEqualNP.Outside.L_lib_2248_aux.fits F label b :=
    (PEqualNP.Outside.L_lib_2248_aux.fits_eq F label b).symm
  have e : ex = PEqualNP.Outside.L_lib_2248_aux.extra π F := by
    unfold PEqualNP.Outside.L_lib_2248_aux.extra
    congr 1 <;> apply congrArg Finset.card <;> apply Finset.ext <;>
      intro i <;> simp [ex,lv,PEqualNP.Outside.L_lib_2248_aux.live]
  simp_rw [ef,e]
  exact PEqualNP.Outside.L_lib_2248_aux.main F hm π hs k
