import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2471_aux

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

def gate (isAnd : Bool) (a b : Nat) : Gate := ⟨if isAnd then .and else .or, [a,b]⟩
def val (w : List Bool) (i : Nat) : Bool := w.getD i false
def evalGate (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map (val w))
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [evalGate w g]) w
def vals (w : List Bool) (l : List Nat) : List Bool := l.map (val w)
def pins (gs : List Gate) (o : List Nat) : List Nat := gs.flatMap Gate.inputs ++ o

def goodGate (lo top : Nat) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 ∧
    ∀ i ∈ g.inputs, lo ≤ i ∧ i < top

def good (lo : Nat) : Nat → List Gate → Prop
  | _, [] => True
  | top, g::gs => goodGate lo top g ∧ good lo (top+1) gs

theorem gate_good (op : Bool) {lo top a b : Nat} (ha : lo ≤ a ∧ a < top)
    (hb : lo ≤ b ∧ b < top) : goodGate lo top (gate op a b) := by
  cases op <;> simp [goodGate,gate,ha,hb]

theorem good_append {lo top : Nat} {gs hs : List Gate}
    (hg : good lo top gs) (hh : good lo (top+gs.length) hs) : good lo top (gs++hs) := by
  induction gs generalizing top with
  | nil => simpa using hh
  | cons g gs ih =>
    refine ⟨hg.1, ih hg.2 ?_⟩
    rw [show top+1+gs.length = top+(g::gs).length by simp; omega]
    exact hh

theorem good_mono {lo hi a b : Nat} {gs : List Gate}
    (hlo : lo ≤ hi) (hab : a ≤ b) (h : good hi a gs) : good lo b gs := by
  induction gs generalizing a b with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨⟨h.1.1,h.1.2.1, fun i hi =>
      ⟨hlo.trans (h.1.2.2 i hi).1,(h.1.2.2 i hi).2.trans_le hab⟩⟩,
      ih (Nat.add_le_add_right hab 1) h.2⟩

theorem good_get {lo top : Nat} {gs : List Gate} (hg : good lo top gs)
    (j : Nat) (hj : j < gs.length) :
    goodGate lo (top+j) (gs.getD j ⟨.or, []⟩) := by
  induction gs generalizing top j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero => exact hg.1
    | succ j =>
      have he : top+(j+1) = top+1+j := by omega
      rw [he]
      exact ih hg.2 j (by simpa using hj)

theorem good_inputs {lo top : Nat} {gs : List Gate} (h : good lo top gs) :
    (gs.flatMap Gate.inputs).length = 2*gs.length := by
  induction gs generalizing top with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, h.1.2.1, ih h.2]
    omega

theorem toAO {lo top o : Nat} {gs : List Gate} (h : good lo top gs) :
    PEqualNP.TopForm.IsAO2 top (⟨gs,o⟩ : Circuit) := by
  have allG (g : Gate) (hg : g ∈ gs) : ∃ j, goodGate lo (top+j) g := by
    obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hg
    have he := good_get h j hj
    refine ⟨j,?_⟩
    rwa [List.getD_eq_getElem _ _ hj, hj'] at he
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨_,hh⟩ := allG g hg
    exact hh.1
  · intro j hj i hi
    exact ((good_get h j hj).2.2 i hi).2
  · intro g hg
    obtain ⟨_,hh⟩ := allG g hg
    exact hh.2.1

theorem run_nil (w : List Bool) : run [] w = w := rfl
theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g::gs) w = run gs (w++[evalGate w g]) := rfl
theorem run_append (gs hs : List Gate) (w : List Bool) :
    run (gs++hs) w = run hs (run gs w) := List.foldl_append
theorem run_len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem val_run (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    val (run gs w) i = val w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons,ih (w++[_]) (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem vals_run (gs : List Gate) (w : List Bool) (xs : List Nat)
    (h : ∀ i ∈ xs, i < w.length) : vals (run gs w) xs = vals w xs := by
  apply List.map_congr_left
  intro i hi
  exact val_run gs w (h i hi)

theorem eval_and (w : List Bool) (a b : Nat) :
    evalGate w (gate true a b) = (val w a && val w b) := by
  simp [evalGate,gate,GateOp.eval]
theorem eval_or (w : List Bool) (a b : Nat) :
    evalGate w (gate false a b) = (val w a || val w b) := by
  simp [evalGate,gate,GateOp.eval]

theorem val_new (w : List Bool) (b : Bool) : val (w++[b]) w.length = b := by
  unfold val
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem values_one (o : Bool) {a b : Nat} (w : List Bool) :
    val (run [gate o a b] w) w.length =
      (if o then val w a && val w b else val w a || val w b) := by
  rw [run_cons,run_nil,val_new]
  cases o
  · exact eval_or _ _ _
  · exact eval_and _ _ _

structure Box (lo top : Nat) (ins : List Nat) where
  gs : List Gate
  outs : List Nat
  wf : good lo top gs
  bounds : ∀ i ∈ outs, lo ≤ i ∧ i < top+gs.length
  insUsed : ∀ i ∈ ins, i ∈ pins gs outs
  trim : ∀ j < gs.length, top+j ∈ pins gs outs

def idle {lo top : Nat} (xs : List Nat) (h : ∀ i ∈ xs, lo ≤ i ∧ i < top) :
    Box lo top xs :=
  ⟨[],xs,trivial,h,fun _ hi => by simpa [pins] using hi, fun _ hj => by simp at hj⟩

def node {lo top a b : Nat} (op : Bool) (ha : lo ≤ a ∧ a < top) (hb : lo ≤ b ∧ b < top) :
    Box lo top [a,b] where
  gs := [gate op a b]
  outs := [top]
  wf := ⟨gate_good op ha hb,trivial⟩
  bounds := by simp; omega
  insUsed := by simp [pins,gate]
  trim := by
    intro j hj
    have hj' : j = 0 := by simp at hj; omega
    simp [pins,gate,hj']

theorem pins_left {gs hs : List Gate} {u v : List Nat} {k : Nat}
    (huse : ∀ j ∈ u, j ∈ pins hs v) (hk : k ∈ pins gs u) : k ∈ pins (gs++hs) v := by
  simp only [pins,List.mem_append,List.flatMap_append] at hk ⊢
  exact hk.elim (fun h => Or.inl (Or.inl h)) (fun h => by
    have hh := huse k h
    simp only [pins,List.mem_append] at hh
    exact hh.elim (fun h => Or.inl (Or.inr h)) Or.inr)

theorem pins_right {gs hs : List Gate} {v : List Nat} {k : Nat}
    (hk : k ∈ pins hs v) : k ∈ pins (gs++hs) v := by
  simp only [pins,List.mem_append,List.flatMap_append] at hk ⊢
  tauto

def serial {lo top : Nat} {ins : List Nat} (A : Box lo top ins)
    (B : Box lo (top+A.gs.length) A.outs) : Box lo top ins where
  gs := A.gs++B.gs
  outs := B.outs
  wf := good_append A.wf B.wf
  bounds := by simpa only [List.length_append,Nat.add_assoc] using B.bounds
  insUsed := fun i hi => pins_left B.insUsed (A.insUsed i hi)
  trim := by
    intro k hk
    by_cases ka : k < A.gs.length
    · exact pins_left B.insUsed (A.trim k ka)
    · have kb : k-A.gs.length < B.gs.length := by simp at hk; omega
      have h := pins_right (gs:=A.gs) (B.trim _ kb)
      simpa only [show top+A.gs.length+(k-A.gs.length) = top+k by omega] using h

def parallel {lo top : Nat} {ins ins' : List Nat} (A : Box lo top ins)
    (B : Box lo (top+A.gs.length) ins') : Box lo top (ins++ins') where
  gs := A.gs++B.gs
  outs := A.outs++B.outs
  wf := good_append A.wf B.wf
  bounds := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · have h := A.bounds i hi
      simp only [List.length_append]
      omega
    · simpa only [List.length_append,Nat.add_assoc] using B.bounds i hi
  insUsed := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · have h := A.insUsed i hi
      simp only [pins,List.flatMap_append,List.mem_append] at h ⊢
      tauto
    · have h := B.insUsed i hi
      simp only [pins,List.flatMap_append,List.mem_append] at h ⊢
      tauto
  trim := by
    intro k hk
    by_cases ka : k < A.gs.length
    · have h := A.trim k ka
      simp only [pins,List.flatMap_append,List.mem_append] at h ⊢
      tauto
    · have kb : k-A.gs.length < B.gs.length := by simp at hk; omega
      have h := B.trim _ kb
      rw [show top+A.gs.length+(k-A.gs.length) = top+k by omega] at h
      simp only [pins,List.flatMap_append,List.mem_append] at h ⊢
      tauto

def setInputs {lo top : Nat} {x y : List Nat} (A : Box lo top x)
    (h : ∀ j ∈ y, j ∈ x) : Box lo top y :=
  ⟨A.gs,A.outs,A.wf,A.bounds,fun j hj => A.insUsed j (h j hj),A.trim⟩

theorem parallel_vals {lo top : Nat} {ins ins' : List Nat} (A : Box lo top ins)
    (B : Box lo (top+A.gs.length) ins') (w : List Bool) (hw : w.length = top) :
    vals (run (parallel A B).gs w) (parallel A B).outs =
      vals (run A.gs w) A.outs ++ vals (run B.gs (run A.gs w)) B.outs := by
  change vals (run (A.gs++B.gs) w) (A.outs++B.outs) = _
  rw [run_append]
  unfold vals
  rw [List.map_append]
  change vals (run B.gs (run A.gs w)) A.outs ++ _ = _
  have hh := vals_run B.gs (run A.gs w) A.outs (by
    intro j hj
    rw [run_len,hw]
    exact (A.bounds j hj).2)
  rw [hh]
  rfl

theorem orChain {lo : Nat} (xs : List Nat) :
    ∀ (top : Nat), (∀ i ∈ xs, lo ≤ i ∧ i < top) → xs ≠ [] →
    ∃ (A : Box lo top xs) (o : Nat), A.outs = [o] ∧ A.gs.length+1 = xs.length ∧
      ∀ w : List Bool, w.length = top → val (run A.gs w) o = (vals w xs).any id := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro top h _
    have ha := h a (by simp)
    by_cases hx : xs = []
    · subst xs
      exact ⟨idle [a] h, a, rfl, rfl, fun _ _ => by simp [idle, vals, run_nil]⟩
    obtain ⟨A,o,ho,hlen,hw⟩ := ih top (fun i hi => h i (List.mem_cons_of_mem _ hi)) hx
    let J := parallel (idle [a] (by simpa using ha)) A
    have hout : J.outs = [a,o] := by change [a]++A.outs = _; rw [ho]; rfl
    have hJ : J.gs = A.gs := rfl
    let u := top+J.gs.length
    have ha' : lo ≤ a ∧ a < u := ⟨ha.1,by dsimp [u]; omega⟩
    have ho' : lo ≤ o ∧ o < u := J.bounds _ (by rw [hout]; simp)
    let K := node false ha' ho'
    let B : Box lo u J.outs := setInputs K (by rw [hout]; exact fun _ h => h)
    refine ⟨serial J B,u,rfl,?_,?_⟩
    · change (J.gs++[gate false a o]).length+1 = _
      rw [hJ]; simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · intro w hw'
      change val (run (J.gs++[gate false a o]) w) u = _
      rw [hJ,run_append]
      have he : (run A.gs w).length = u := by rw [run_len,hw',← hJ]
      rw [← he,values_one,val_run A.gs w (by omega),hw w hw']
      simp [vals]

theorem groups {lo : Nat} (xss : List (List Nat)) :
    ∀ (top : Nat), (∀ xs ∈ xss, xs ≠ [] ∧ ∀ i ∈ xs, lo ≤ i ∧ i < top) →
    ∃ A : Box lo top xss.flatten, A.outs.length = xss.length ∧
      A.gs.length + xss.length = (xss.map List.length).sum ∧
      ∀ w : List Bool, w.length = top →
        vals (run A.gs w) A.outs = xss.map (fun xs => (vals w xs).any id) := by
  induction xss with
  | nil => exact fun top _ => ⟨idle [] (by simp),rfl,rfl,fun _ _ => rfl⟩
  | cons xs xss ih =>
    intro top h
    obtain ⟨A,o,ho,hAl,hAs⟩ := orChain xs top (h xs (by simp)).2 (h xs (by simp)).1
    obtain ⟨B,hBl,hBg,hBs⟩ := ih (top+A.gs.length) (by
      intro ys hy
      obtain ⟨hne,hb⟩ := h ys (List.mem_cons_of_mem _ hy)
      exact ⟨hne, fun i hi => ⟨(hb i hi).1,(hb i hi).2.trans_le (by omega)⟩⟩)
    refine ⟨parallel A B, ?_, ?_, ?_⟩
    · change (A.outs++B.outs).length = (xs::xss).length
      simp [ho,hBl]
    · change (A.gs++B.gs).length + (xs::xss).length = _
      simp only [List.length_append,List.length_cons,List.map_cons,List.sum_cons]
      omega
    · intro w hw
      rw [parallel_vals A B w hw,hBs _ (by rw [run_len,hw]),ho]
      have hv : xss.map (fun ys => (vals (run A.gs w) ys).any id) =
          xss.map (fun ys => (vals w ys).any id) := by
        apply List.map_congr_left
        intro ys hy
        rw [vals_run]
        intro i hi
        rw [hw]
        exact ((h ys (List.mem_cons_of_mem _ hy)).2 i hi).2
      rw [hv]
      simp [vals,hAs w hw]

def stat (keep : Bool) (bs : List Bool) : List Bool :=
  if keep then [decide (0 < bs.count true),decide (2 ≤ bs.count true)]
  else [decide (2 ≤ bs.count true)]

def firstStats {lo top x y : Nat} (keep : Bool) (hx : lo ≤ x ∧ x < top)
    (hy : lo ≤ y ∧ y < top) : Box lo top [x,y] :=
  if keep then
    { gs := [gate false x y,gate true x y]
      outs := [top,top+1]
      wf := ⟨gate_good false hx hy, gate_good true ⟨hx.1,by omega⟩ ⟨hy.1,by omega⟩, trivial⟩
      bounds := by simp; omega
      insUsed := by simp [pins,gate]
      trim := by
        intro j hj
        simp at hj
        interval_cases j <;> simp [pins,gate] }
  else node true hx hy

theorem firstStats_spec {lo top x y : Nat} (keep : Bool) (hx : lo ≤ x ∧ x < top)
    (hy : lo ≤ y ∧ y < top) :
    let A := firstStats keep hx hy
    A.outs.length = (if keep then 2 else 1) ∧
    A.gs.length+(if keep then 4 else 5) = 6 ∧
    ∀ w : List Bool, w.length=top → vals (run A.gs w) A.outs = stat keep (vals w [x,y]) := by
  cases keep
  · refine ⟨rfl,rfl,fun w hw => ?_⟩
    change [val (run [gate true x y] w) top] = _
    rw [← hw,values_one]
    cases hx' : val w x <;> cases hy' : val w y <;> simp [stat,vals,hx',hy']
  · refine ⟨rfl,rfl,fun w hw => ?_⟩
    let u := run [gate false x y] w
    have hu : u.length = top+1 := by rw [run_len,hw]; rfl
    have hu₁ : val u top = (val w x || val w y) := by
      simpa [hw,u] using (values_one false (a:=x) (b:=y) w)
    change [val (run ([gate false x y]++[gate true x y]) w) top,
      val (run ([gate false x y]++[gate true x y]) w) (top+1)] = _
    rw [run_append]
    change [val (run [gate true x y] u) top,val (run [gate true x y] u) (top+1)] = _
    rw [val_run _ _ (by omega : top < u.length), hu₁, ← hu,values_one]
    rw [val_run [gate false x y] w (by omega : x < w.length),
        val_run [gate false x y] w (by omega : y < w.length)]
    cases hx' : val w x <;> cases hy' : val w y <;> simp [stat,vals,hx',hy']

def extraGates (keep : Bool) (top p t x : Nat) : List Gate :=
  [gate true p x, gate false t top] ++ if keep then [gate false p x] else []
def extraOut (keep : Bool) (top : Nat) : List Nat :=
  if keep then [top+2,top+1] else [top+1]

def moreStats {lo top p t x : Nat} (keep : Bool)
    (hp : lo ≤ p ∧ p < top) (ht : lo ≤ t ∧ t < top) (hx : lo ≤ x ∧ x < top) :
    Box lo top [p,t,x] where
  gs := extraGates keep top p t x
  outs := extraOut keep top
  wf := by
    have hl : lo ≤ top := by omega
    have h₁ := gate_good true hp hx
    have h₂ : goodGate lo (top+1) (gate false t top) :=
      gate_good false ⟨ht.1,by omega⟩ ⟨hl,by omega⟩
    have h₃ : goodGate lo (top+1+1) (gate false p x) :=
      gate_good false ⟨hp.1,by omega⟩ ⟨hx.1,by omega⟩
    cases keep
    · exact ⟨h₁,h₂,trivial⟩
    · exact ⟨h₁,h₂,h₃,trivial⟩
  bounds := by
    have hl : lo ≤ top := by omega
    cases keep <;> simp [extraGates,extraOut] <;> omega
  insUsed := by
    cases keep <;> simp [extraGates,extraOut,gate,pins]
  trim := by
    intro j hj
    cases keep <;> simp [extraGates] at hj <;> interval_cases j <;>
      simp [extraGates,extraOut,pins,gate]

theorem moreStats_vals (keep : Bool) {top p t x : Nat} (w : List Bool) (h : w.length = top)
    (hp : p < top) (ht : t < top) (hx : x < top) :
    vals (run (extraGates keep top p t x) w) (extraOut keep top) =
      (if keep then [val w p || val w x, val w t || (val w p && val w x)]
      else [val w t || (val w p && val w x)]) := by
  let u := run [gate true p x] w
  let v := run [gate false t top] u
  have hu : u.length=top+1 := by rw [run_len,h]; rfl
  have hv : v.length=top+2 := by rw [run_len,hu]; rfl
  have h₁ : val u top = (val w p && val w x) := by
    simpa [h,u] using (values_one true (a:=p) (b:=x) w)
  have h₂ : val v (top+1) = (val w t || (val w p && val w x)) := by
    rw [← hu]
    change val (run [gate false t top] u) u.length = _
    rw [values_one,h₁]
    have e : val u t = val w t := val_run _ _ (by omega)
    simp [e]
  have hrun : run [gate true p x, gate false t top] w = v := by
    exact run_append [gate true p x] [gate false t top] w
  cases keep
  · simp only [extraGates, extraOut, Bool.false_eq_true, ite_false, List.append_nil,hrun,vals,List.map_cons,List.map_nil,h₂]
  · simp only [extraGates, extraOut, ite_true,run_append,hrun,vals,List.map_cons,List.map_nil]
    rw [val_run [gate false p x] v (by omega : top+1 < v.length), h₂, ← hv,values_one]
    have e (j : Nat) (hj : j < top) : val v j = val w j := by
      change val (run [gate false t top] u) j = _
      rw [val_run _ _ (by omega : j < u.length)]
      exact val_run _ _ (by omega)
    simp [e p hp,e x hx]

theorem stat_step (keep b : Bool) (z : List Bool) :
    (if keep then [decide (0 < z.count true) || b,
        decide (2 ≤ z.count true) || (decide (0 < z.count true) && b)]
      else [decide (2 ≤ z.count true) || (decide (0 < z.count true) && b)]) =
    stat keep (z++[b]) := by
  cases b
  · have hh : (z++[false]).count true = z.count true := by simp [List.count_append]
    cases keep <;> simp [stat,hh]
  · have hh : (z++[true]).count true = z.count true+1 := by simp [List.count_append]
    have h₀ : 0 < z.count true+1 := by omega
    have h₂ : 2 ≤ z.count true+1 ↔ 0 < z.count true := by omega
    have h₃ : 2 ≤ z.count true → 0 < z.count true := by omega
    cases keep <;> by_cases h : 0 < z.count true <;>
      simp [stat,hh,h₀,h₂,h,show ¬ 0 < z.count true → ¬ 2 ≤ z.count true from mt h₃]

theorem makeStats {lo : Nat} (xs : List Nat) :
    ∀ top : Nat, (∀ i ∈ xs, lo ≤ i ∧ i < top) → 2 ≤ xs.length → ∀ keep : Bool,
    ∃ A : Box lo top xs,
      A.outs.length = (if keep then 2 else 1) ∧
      A.gs.length+(if keep then 4 else 5) = 3*xs.length ∧
      ∀ w : List Bool, w.length = top →
        vals (run A.gs w) A.outs = stat keep (vals w xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    intro top h hl keep
    have hx : lo ≤ x ∧ x < top := h x (by simp)
    have hxs (i : Nat) (hi : i ∈ xs) : lo ≤ i ∧ i < top := h i (List.mem_append_left _ hi)
    by_cases h₁ : xs.length = 1
    · obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp h₁
      exact ⟨firstStats keep (hxs y (by simp)) hx,firstStats_spec keep (hxs y (by simp)) hx⟩
    have h₂ : 2 ≤ xs.length := by simp at hl; omega
    obtain ⟨A,hAo,hAg,hAs⟩ := ih top hxs h₂ true
    have hLen : A.outs.length=2 := hAo
    obtain ⟨p,t,hpt⟩ : ∃ p t, A.outs = [p,t] := by
      generalize ee : A.outs = l at hLen
      rcases l with _ | ⟨p,l⟩
      · simp at hLen
      rcases l with _ | ⟨t,l⟩
      · simp at hLen
      have e : l=[] := by simpa using hLen
      subst l
      exact ⟨p,t,rfl⟩
    let J := parallel A (idle [x] (by simp; omega : ∀ i ∈ [x], lo ≤ i ∧ i < top+A.gs.length))
    have ho : J.outs = [p,t,x] := by change A.outs++[x] = _; rw [hpt]; rfl
    let u := top+J.gs.length
    have hp : lo ≤ p ∧ p < u := J.bounds p (by rw [ho]; simp)
    have ht : lo ≤ t ∧ t < u := J.bounds t (by rw [ho]; simp)
    have hx' : lo ≤ x ∧ x < u := J.bounds x (by rw [ho]; simp)
    let K := moreStats keep hp ht hx'
    let D : Box lo u J.outs := setInputs K (by rw [ho]; exact fun _ hi => hi)
    refine ⟨serial J D, ?_, ?_, ?_⟩
    · change (extraOut keep u).length = _
      cases keep <;> rfl
    · change (J.gs++extraGates keep u p t x).length+_ = _
      have hg : J.gs.length = A.gs.length := by change (A.gs++[]).length = _; simp
      rw [List.length_append,hg]
      cases keep <;> simp [extraGates] <;> simp at hAg <;> omega
    · intro w hw
      have hs := parallel_vals A (idle [x] (by simp; omega :
        ∀ i ∈ [x], lo ≤ i ∧ i < top+A.gs.length)) w hw
      change vals (run J.gs w) J.outs =
        vals (run A.gs w) A.outs ++ vals (run A.gs w) [x] at hs
      rw [ho,hAs w hw,vals_run A.gs w [x] (by simp [hw,hx.2])] at hs
      have hs₁ : val (run J.gs w) p = decide (0 < (vals w xs).count true) := by
        simpa [vals,stat] using congrArg (fun l : List Bool => l.getD 0 false) hs
      have hs₂ : val (run J.gs w) t = decide (2 ≤ (vals w xs).count true) := by
        simpa [vals,stat] using congrArg (fun l : List Bool => l.getD 1 false) hs
      have hs₃ : val (run J.gs w) x = val w x := val_run _ _ (by omega)
      change vals (run (J.gs++extraGates keep u p t x) w) (extraOut keep u) = _
      rw [run_append,moreStats_vals keep _ (by rw [run_len,hw]) hp.2 ht.2 hx'.2, hs₁,hs₂,hs₃]
      exact (stat_step keep (val w x) (vals w xs)).trans (by simp [vals])

theorem grid (n r c : Nat) (hr : 0 < r) (hc : 0 < c) (hm : max r c ≤ n) (hn : n ≤ r*c) :
    ∃ f : Fin n → Fin r × Fin c, Function.Injective f ∧
      Function.Surjective (fun i => (f i).1) ∧ Function.Surjective (fun i => (f i).2) := by
  classical
  let m := max r c
  let g (i : Fin m) : Fin r × Fin c :=
    (⟨i.val % r,Nat.mod_lt _ hr⟩,⟨i.val % c,Nat.mod_lt _ hc⟩)
  have hf : Function.Injective g := by
    intro i j e
    apply Fin.ext
    rcases le_total r c with hrc | hcr
    · have hi : i.val < c := by simpa [m,max_eq_right hrc] using i.isLt
      have hj : j.val < c := by simpa [m,max_eq_right hrc] using j.isLt
      have he : i.val % c = j.val % c := congrArg (fun p : Fin r × Fin c => p.2.val) e
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
    · have hi : i.val < r := by simpa [m,max_eq_left hcr] using i.isLt
      have hj : j.val < r := by simpa [m,max_eq_left hcr] using j.isLt
      have he : i.val % r = j.val % r := congrArg (fun p : Fin r × Fin c => p.1.val) e
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  let E : Fin m ↪ Fin r × Fin c := ⟨g,hf⟩
  let U := Finset.univ.map E
  have hu : U.card = m := by simp [U]
  obtain ⟨V,hUV,_,hV⟩ := Finset.exists_subsuperset_card_eq (n:=n) (Finset.subset_univ U)
    (hu.symm ▸ hm) (by simpa using hn)
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hV)).symm
  have hg (i : Fin m) : g i ∈ V := hUV (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h), ?_, ?_⟩
  · intro i
    let j : Fin m := ⟨i.val,i.isLt.trans_le (le_max_left r c)⟩
    refine ⟨e.symm ⟨g j,hg j⟩, ?_⟩
    change (e (e.symm ⟨g j,hg j⟩)).val.1 = i
    rw [e.apply_symm_apply]
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · intro i
    let j : Fin m := ⟨i.val,i.isLt.trans_le (le_max_right r c)⟩
    refine ⟨e.symm ⟨g j,hg j⟩, ?_⟩
    change (e (e.symm ⟨g j,hg j⟩)).val.2 = i
    rw [e.apply_symm_apply]
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

def fiber {n r : Nat} (f : Fin n → Fin r) (a : Fin r) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = a
noncomputable def bags {n r : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat) : List (List Nat) :=
  List.ofFn (fun a => (fiber f a).toList.map wire)

theorem bags_mem {n r : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat) (i : Fin n) :
    wire i ∈ (bags f wire).flatten := by
  apply List.mem_flatten.mpr
  refine ⟨(fiber f (f i)).toList.map wire, ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨f i,rfl⟩
  · exact List.mem_map.mpr ⟨i,by simp [fiber],rfl⟩

theorem bags_bound {n r lo top : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat)
    (hf : Function.Surjective f) (hw : ∀ i, lo ≤ wire i ∧ wire i < top) :
    ∀ xs ∈ bags f wire, xs ≠ [] ∧ ∀ i ∈ xs, lo ≤ i ∧ i < top := by
  intro xs hxs
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hxs
  obtain ⟨y,hy⟩ := hf a
  refine ⟨?_,?_⟩
  · intro he
    have huv : wire y ∈ (fiber f a).toList.map wire := List.mem_map.mpr ⟨y,by simp [fiber,hy],rfl⟩
    rw [he] at huv
    simp at huv
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact hw j

theorem sum_ofFn {n : Nat} (f : Fin n → Nat) : (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem bag_cost {n r : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat) :
    ((bags f wire).map List.length).sum = n := by
  unfold bags
  rw [List.map_ofFn,sum_ofFn]
  simp only [Function.comp_def,List.length_map,Finset.length_toList,fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem bag_word {n r : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat) (w : List Bool) (x y : Fin n)
    (hw : ∀ i, val w (wire i) = decide (i=x ∨ i=y)) :
    (bags f wire).map (fun xs => (vals w xs).any id) =
      List.ofFn (fun a => decide (f x=a ∨ f y=a)) := by
  unfold bags
  rw [List.map_ofFn]
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,List.any_eq_true,id_eq,vals,List.map_map,List.mem_map,
    Finset.mem_toList,fiber,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨v,⟨i,hi,rfl⟩,hv⟩
    rw [hw,decide_eq_true_eq] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  · intro h
    rcases h with h | h
    · exact ⟨_,⟨x,h,rfl⟩,by simp [hw]⟩
    · exact ⟨_,⟨y,h,rfl⟩,by simp [hw]⟩

theorem count_ofFn {n : Nat} (g : Fin n → Bool) :
    (List.ofFn g).count true = ∑ i, (g i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    have h : ((List.ofFn (fun i : Fin n => g i.succ))).count true = ∑ i : Fin n, (g i.succ).toNat :=
      ih _
    cases g 0 <;> simp [h,Bool.toNat_false,Bool.toNat_true,Nat.add_comm]

theorem bag_threshold {n r : Nat} (f : Fin n → Fin r) (x y : Fin n) :
    stat false (List.ofFn (fun a => decide (f x=a ∨ f y=a))) =
      [decide (f x ≠ f y)] := by
  rw [stat]
  have h : (List.ofFn (fun a => decide (f x=a ∨ f y=a))).count true =
      ({f x, f y} : Finset (Fin r)).card := by
    rw [count_ofFn]
    have he (i : Fin r) :
        (decide (f x=i ∨ f y=i)).toNat = if i ∈ ({f x, f y} : Finset (Fin r)) then 1 else 0 := by
      have ht : (f x=i ∨ f y=i) ↔ i ∈ ({f x,f y} : Finset (Fin r)) := by simp [eq_comm]
      by_cases h₀ : f x=i ∨ f y=i
      · rw [ite_eq_left (ht.mp h₀),decide_eq_true h₀]
        rfl
      · have hf : decide (f x=i ∨ f y=i) = false := by simp [h₀]
        rw [ite_eq_right (mt ht.mpr h₀),hf]
        rfl
    have hset : (Finset.univ.filter (fun i => i ∈ ({f x,f y} : Finset (Fin r)))) = {f x,f y} := by
      ext i
      simp
    simp_rw [he]
    simp only [Finset.sum_boole,hset]
    rfl
  rw [h]
  by_cases hf : f x = f y <;> simp [hf]

theorem coordinate {n r lo top : Nat} (f : Fin n → Fin r) (wire : Fin n → Nat)
    (hr : 2 ≤ r) (hf : Function.Surjective f) (hw : ∀ i, lo ≤ wire i ∧ wire i < top) :
    ∃ (A : Box lo top (bags f wire).flatten) (o : Nat), A.outs = [o] ∧
      A.gs.length+5 = n+2*r ∧
      ∀ (w : List Bool) (x y : Fin n), w.length = top →
        (∀ i, val w (wire i) = decide (i=x ∨ i=y)) →
        val (run A.gs w) o = decide (f x ≠ f y) := by
  obtain ⟨G,hGo,hGc,hGv⟩ := groups (bags f wire) top (bags_bound f wire hf hw)
  have ho : G.outs.length=r := by simpa [bags] using hGo
  have hG : G.gs.length+r=n := by
    rw [bag_cost] at hGc
    simpa [bags] using hGc
  obtain ⟨T,hTo,hTc,hTv⟩ := makeStats G.outs (top+G.gs.length) G.bounds (by omega) false
  obtain ⟨o,hO⟩ := List.length_eq_one_iff.mp hTo
  refine ⟨serial G T,o,hO,?_,?_⟩
  · change (G.gs++T.gs).length+5 = _
    simp only [List.length_append]
    have hT : T.gs.length+5 = 3*r := by simpa [ho] using hTc
    omega
  · intro w x y hlen hwire
    have he := hTv (run G.gs w) (by rw [run_len,hlen])
    rw [hGv w hlen,bag_word f wire w x y hwire,bag_threshold f x y,hO] at he
    change val (run (G.gs++T.gs) w) o = _
    rw [run_append]
    exact List.cons.inj he |>.1

def cellGate {n : Nat} (i : Fin n) : Gate := gate false i.val (n+i.val)
def tailName {n h : Nat} (i : Fin (n-h)) : Fin n :=
  ⟨h+i.val,by have := i.isLt; omega⟩
def raw (n h : Nat) : List Gate :=
  List.ofFn (fun i : Fin n => cellGate i) ++ List.ofFn (fun i : Fin (n-h) => cellGate (tailName i))
def lid {n : Nat} (i : Fin n) : Nat := n+n+i.val
def rid {n : Nat} (h : Nat) (i : Fin n) : Nat :=
  if i.val<h then lid i else n+n+n+(i.val-h)
def start (n h : Nat) : Nat := n+n+(raw n h).length

theorem raw_len (n h : Nat) : (raw n h).length = n+(n-h) := by simp [raw]

theorem raw_mem {n h : Nat} {g : Gate} (hg : g ∈ raw n h) : ∃ i : Fin n, g = cellGate i := by
  unfold raw at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨i,rfl⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨tailName i,rfl⟩

theorem raw_input_lt {n h : Nat} (g : Gate) (hg : g ∈ raw n h) :
    ∀ j ∈ g.inputs, j < n+n := by
  obtain ⟨i,rfl⟩ := raw_mem hg
  have hi := i.isLt
  simp [cellGate,gate]
  omega

theorem allGood {lo top : Nat} {gs : List Gate} (h : ∀ g ∈ gs, goodGate lo top g) :
    good lo top gs := by
  induction gs generalizing top with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨h g (by simp), ih ?_⟩
    intro u hu
    obtain ⟨a,b,c⟩ := h u (List.mem_cons_of_mem _ hu)
    exact ⟨a,b,fun i hi => ⟨(c i hi).1,by have := (c i hi).2; omega⟩⟩

theorem raw_good (n h : Nat) : good 0 (n+n) (raw n h) := by
  apply allGood
  intro g hg
  obtain ⟨i,rfl⟩ := raw_mem hg
  have hi := i.isLt
  exact gate_good false ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem static_run (gs : List Gate) (w : List Bool)
    (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) (b : List Bool) :
    run gs (w++b) = w++b++gs.map (evalGate w) := by
  induction gs generalizing b with
  | nil => simp [run_nil]
  | cons g gs ih =>
    have hh : evalGate (w++b) g = evalGate w g := by
      unfold evalGate
      congr 1
      apply List.map_congr_left
      intro i hi
      exact List.getD_append _ _ _ _ (h g (by simp) i hi)
    rw [run_cons,hh,List.append_assoc,ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp [List.append_assoc]

theorem get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

theorem cell_eval {n : Nat} (x y i : Fin n) :
    evalGate (PEqualNP.Represents.oneEach x y) (cellGate i) = decide (i=x ∨ i=y) := by
  let a := List.ofFn (fun j : Fin n => decide (j=x))
  let b := List.ofFn (fun j : Fin n => decide (j=y))
  have hlen : a.length=n := List.length_ofFn
  have h₁ : val (a++b) i.val = decide (i=x) := by
    unfold val
    rw [List.getD_append _ _ _ _ (by simpa [hlen] using i.isLt)]
    exact get_ofFn _ i _
  have h₂ : val (a++b) (n+i.val) = decide (i=y) := by
    unfold val
    rw [List.getD_append_right _ _ _ _ (by omega),show n+i.val-a.length=i.val by omega]
    exact get_ofFn _ i _
  change evalGate (a++b) (gate false i.val (n+i.val)) = _
  rw [eval_or,h₁,h₂]
  apply Bool.eq_iff_iff.mpr
  simp

theorem raw_spec {n h : Nat} (x y : Fin n) :
    let w := run (raw n h) (PEqualNP.Represents.oneEach x y)
    w.length = start n h ∧
      (∀ i : Fin n, val w (lid i) = decide (i=x ∨ i=y)) ∧
      (∀ i : Fin n, val w (rid h i) = decide (i=x ∨ i=y)) := by
  let w := PEqualNP.Represents.oneEach x y
  have hlen : w.length=n+n := by simp [w,PEqualNP.Represents.oneEach]
  have hs : run (raw n h) w = w++(raw n h).map (evalGate w) := by
    simpa using static_run (raw n h) w (by
      intro g hg i hi
      rw [hlen]
      exact raw_input_lt _ hg i hi) []
  have hsf : run (raw n h) w =
      w++(List.ofFn (fun i : Fin n => evalGate w (cellGate i)) ++
        List.ofFn (fun i : Fin (n-h) => evalGate w (cellGate (tailName i)))) := by
    rw [hs,raw,List.map_append,List.map_ofFn,List.map_ofFn]
    rfl
  have hl (i : Fin n) : val (run (raw n h) w) (lid i) = decide (i=x ∨ i=y) := by
    unfold val lid
    rw [hsf,List.getD_append_right _ _ _ _ (by omega),show n+n+i.val-w.length=i.val by omega]
    rw [List.getD_append _ _ _ _ (by simpa using i.isLt),get_ofFn]
    exact cell_eval x y i
  refine ⟨by rw [run_len,hlen]; rfl, hl, ?_⟩
  intro i
  by_cases hi : i.val<h
  · simpa [rid,hi] using hl i
  · rw [rid,ite_eq_right hi]
    unfold val
    rw [hsf,List.getD_append_right _ _ _ _ (by omega),show n+n+n+(i.val-h)-w.length=n+(i.val-h) by omega]
    rw [List.getD_append_right _ _ _ _ (by simp),show n+(i.val-h)-(List.ofFn (fun j : Fin n =>
      evalGate w (cellGate j))).length=i.val-h by simp]
    let j : Fin (n-h) := ⟨i.val-h,by have := i.isLt; omega⟩
    change (List.ofFn (fun a : Fin (n-h) => evalGate w (cellGate (tailName a)))).getD j.val false = _
    rw [get_ofFn,show tailName j = i from Fin.ext (by change h+(i.val-h)=i.val; omega)]
    exact cell_eval x y i

theorem wire_bounds (n h : Nat) (i : Fin n) :
    (n+n ≤ lid i ∧ lid i < start n h) ∧ (n+n ≤ rid h i ∧ rid h i < start n h) := by
  have hi := i.isLt
  simp only [lid,rid,start,raw_len]
  split <;> omega

theorem all_cells {n h j : Nat} (hj : j < (raw n h).length) :
    (∃ i : Fin n, lid i = n+n+j) ∨ ∃ i : Fin n, rid h i = n+n+j := by
  by_cases h₀ : j<n
  · exact Or.inl ⟨⟨j,h₀⟩,rfl⟩
  · have he : h ≤ h+(j-n) ∧ h+(j-n) < n := by rw [raw_len] at hj; omega
    let i : Fin n := ⟨h+(j-n),he.2⟩
    right
    refine ⟨i,?_⟩
    have hi : ¬ i.val<h := by change ¬h+(j-n)<h; omega
    rw [rid,ite_eq_right hi]
    change n+n+n+(h+(j-n)-h) = n+n+j
    omega

theorem total_counts (N K : Nat) (xs : List Nat) :
    (∑ j ∈ Finset.range K, xs.count (N+j)) ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have he (j : Nat) : (a::xs).count (N+j) = xs.count (N+j) + (if N+j=a then 1 else 0) := by
      by_cases h : N+j=a
      · simp [List.count_cons,h,Nat.add_comm]
      · simp [List.count_cons,h,Ne.symm h]
    simp_rw [he,Finset.sum_add_distrib]
    have hh : (∑ j ∈ Finset.range K, if N+j=a then 1 else 0) ≤ 1 := by
      have h (j : Nat) : (if N+j=a then 1 else 0) ≤ if j=a-N then 1 else 0 := by
        by_cases h : N+j=a
        · have he : j=a-N := by omega
          rw [ite_eq_left h,ite_eq_left he]
        · simp [h]
      calc
        _ ≤ ∑ j ∈ Finset.range K, (if j=a-N then 1 else 0) := Finset.sum_le_sum (fun j _ => h j)
        _ ≤ _ := by simp; split <;> decide
    simp only [List.length_cons]
    omega

theorem reused_bound (N K : Nat) (xs : List Nat) (h : ∀ j < K, 0 < xs.count (N+j)) :
    K + ((Finset.range K).filter (fun j => 2 ≤ xs.count (N+j))).card ≤ xs.length := by
  have hl : (∑ j ∈ Finset.range K, (1+(if 2 ≤ xs.count (N+j) then 1 else 0))) ≤
      ∑ j ∈ Finset.range K, xs.count (N+j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hh := h j (Finset.mem_range.mp hj)
    split <;> omega
  apply le_trans _ (total_counts N K xs)
  simpa [Finset.sum_add_distrib] using hl

theorem build {n r c h : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (hmax : max r c ≤ n)
    (hn : n ≤ r*c) (hh : h ≤ n) :
    ∃ C : Circuit, PEqualNP.TopForm.IsAO2 (n+n) C ∧ C.output < n+n+C.size ∧
    (∀ i j : Fin n, C.eval (PEqualNP.Represents.oneEach i j) = decide (i ≠ j)) ∧
    C.size = 4*n + 2*(r+c) - (h+9) ∧
    (∀ j : Fin C.size, 0 < (pins C.gates [C.output]).count (n+n+j.val)) ∧
    ((Finset.range C.size).filter (fun j => 2 ≤ (pins C.gates [C.output]).count (n+n+j))).card ≤
      h + 2*(r+c-4) := by
  obtain ⟨f,hinj,hfr,hfc⟩ := grid n r c (by omega) (by omega) hmax hn
  let left := fun i => (f i).1
  let right := fun i => (f i).2
  obtain ⟨A,a,ha,hA,heA⟩ := coordinate left lid hr hfr (fun i => (wire_bounds n h i).1)
  obtain ⟨B,b,hb,hB,heB⟩ := coordinate right (rid h) hc hfc (top:=start n h+A.gs.length) (by
    intro i
    obtain ⟨h₁,h₂⟩ := (wire_bounds n h i).2
    exact ⟨h₁,by omega⟩)
  let J := parallel A B
  have ho : J.outs = [a,b] := by change A.outs++B.outs = _; rw [ha,hb]; rfl
  let K := node false (J.bounds a (by rw [ho]; simp)) (J.bounds b (by rw [ho]; simp))
  let D : Box (n+n) (start n h+J.gs.length) J.outs :=
    setInputs K (by rw [ho]; exact fun _ hi => hi)
  let M := serial J D
  let o := start n h+J.gs.length
  have hMo : M.outs=[o] := rfl
  have hMl : M.gs.length = A.gs.length+B.gs.length+1 := by
    change ((A.gs++B.gs)++[gate false a b]).length = _
    simp [Nat.add_assoc]
  let C : Circuit := ⟨raw n h++M.gs,o⟩
  have hcl : C.size=(raw n h).length+M.gs.length := List.length_append
  have huse (j : Nat) (hj : j < C.size) : n+n+j ∈ pins C.gates [C.output] := by
    change n+n+j ∈ pins (raw n h++M.gs) [o]
    apply pins_right (gs:=raw n h)
    rw [← hMo]
    by_cases h₁ : j < (raw n h).length
    · rcases all_cells h₁ with ⟨i,hi⟩ | ⟨i,hi⟩
      · rw [← hi]
        exact M.insUsed _ (List.mem_append_left _ (bags_mem left lid i))
      · rw [← hi]
        exact M.insUsed _ (List.mem_append_right _ (bags_mem right (rid h) i))
    · have h₂ : j-(raw n h).length < M.gs.length := by omega
      have hg := M.trim _ h₂
      have he : start n h+(j-(raw n h).length)=n+n+j := by unfold start; omega
      rwa [he] at hg
  have hextra : ((Finset.range C.size).filter (fun j => 2 ≤ (pins C.gates [C.output]).count (n+n+j))).card ≤
      h + 2*(r+c-4) := by
    have hcnt (j : Nat) : (pins C.gates [C.output]).count (n+n+j) =
        (pins M.gs [o]).count (n+n+j) := by
      have hz : ((raw n h).flatMap Gate.inputs).count (n+n+j) = 0 := by
        apply List.count_eq_zero.mpr
        intro hj
        obtain ⟨g,hg,hi⟩ := List.mem_flatMap.mp hj
        have hf := raw_input_lt _ hg _ hi
        omega
      change (pins (raw n h++M.gs) [o]).count _ = _
      rw [pins,List.flatMap_append,List.append_assoc,List.count_append,hz,Nat.zero_add]
      rfl
    have hPos (j : Nat) (hj : j<C.size) : 0 < (pins M.gs [o]).count (n+n+j) := by
      rw [← hcnt]
      exact List.count_pos_iff.mpr (huse j hj)
    have he := reused_bound (n+n) C.size (pins M.gs [o]) hPos
    simp only [hcnt]
    have hlen : (pins M.gs [o]).length=2*M.gs.length+1 := by
      have he := good_inputs M.wf
      simp [pins,he]
    rw [hlen] at he
    have hc' := hcl
    rw [raw_len] at hc'
    omega
  refine ⟨C, toAO (good_append (raw_good n h) (good_mono (Nat.zero_le _) le_rfl M.wf)),
    ?_, ?_, ?_, fun j => List.count_pos_iff.mpr (huse j.val j.isLt), hextra⟩
  · have hd := M.bounds o (by rw [hMo]; simp)
    change o < n+n+C.size
    rcases hd with ⟨_,hd⟩
    unfold start at hd
    omega
  · intro x y
    let w := run (raw n h) (PEqualNP.Represents.oneEach x y)
    obtain ⟨hw,hl,hr⟩ := raw_spec (h:=h) x y
    have vA : val (run A.gs w) a = decide (left x ≠ left y) := heA w x y hw hl
    have vB : val (run B.gs (run A.gs w)) b = decide (right x ≠ right y) :=
      heB (run A.gs w) x y (by rw [run_len,hw])
        (fun i => (val_run A.gs w (by rw [hw]; exact (wire_bounds n h i).2.2)).trans (hr i))
    have vJ := parallel_vals A B w hw
    change vals (run J.gs w) J.outs =
      vals (run A.gs w) A.outs ++ vals (run B.gs (run A.gs w)) B.outs at vJ
    rw [ho,ha,hb] at vJ
    have v₁ : val (run J.gs w) a = decide (left x ≠ left y) := by
      simpa [vals,vA] using congrArg (fun l : List Bool => l.getD 0 false) vJ
    have v₂ : val (run J.gs w) b = decide (right x ≠ right y) := by
      simpa [vals,vB] using congrArg (fun l : List Bool => l.getD 1 false) vJ
    change val (run (raw n h++(J.gs++[gate false a b])) (PEqualNP.Represents.oneEach x y)) o = _
    rw [run_append,run_append]
    change val (run [gate false a b] (run J.gs w)) o = _
    have hlo : (run J.gs w).length=o := by rw [run_len,hw]
    rw [← hlo, values_one, v₁,v₂]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (hl | hr') he <;> subst y <;> contradiction
    · intro hn'
      by_contra h'
      push Not at h'
      exact hn' (hinj (Prod.ext h'.1 h'.2))
  · rw [hcl,raw_len,hMl]
    omega

end PEqualNP.Outside.L_lib_2471_aux

theorem PEqualNP.Outside.L_lib_2471 :
    ∀ (n r c h : ℕ), 2 ≤ r → 2 ≤ c → max r c ≤ n → n ≤ r*c → h ≤ n →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.TopForm.IsAO2 (n+n) C ∧ C.output < n+n+C.size ∧
    (∀ i j : Fin n, C.eval (PEqualNP.Represents.oneEach i j) = decide (i ≠ j)) ∧
    C.size = 4*n + 2*(r+c) - (h+9) ∧
    let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    (∀ j : Fin C.size, 0 < pins.count (n+n+j.val)) ∧
    ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+n+j))).card ≤
      h + 2*(r+c-4) := by
  intro n r c h
  exact L_lib_2471_aux.build
