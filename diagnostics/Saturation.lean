import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619

namespace PEqualNP.Outside.L_pcx_620
open PEqualNP.Outside.L_pcx_619

namespace Trace
open Moves Clamp Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
abbrev Ports (k : Nat) := Fin (k+1)

def lookup (p : Ports k → V) (v : V) := (List.finRange (k+1)).find? (fun i => p i == v)
def tag (p : Ports k → V) (e : V × Bool) := (lookup p e.1).map (fun i => (i,e.2))
def project (p : Ports k → V) (u : List (V × Bool)) := u.filterMap (tag p)

lemma lookup_spec (p : Ports k → V) (inj : Function.Injective p) (i : Ports k) (v : V) :
    lookup p v = some i ↔ p i = v := by
  constructor
  · intro eq
    simpa only [beq_iff_eq] using List.find?_some eq
  · rintro rfl
    cases eq : lookup p (p i) with
    | none =>
      have no := List.find?_eq_none.mp eq i (List.mem_finRange i)
      simp at no
    | some j =>
      have h : p j = p i := by simpa only [beq_iff_eq] using List.find?_some eq
      rw [inj h]

lemma recorded (p : Ports k → V) (inj : Function.Injective p)
    (u : List (V × Bool)) (i : Ports k) :
    displacement (project p u) i = displacement u (p i) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    obtain ⟨v,b⟩ := e
    cases eq : lookup p v with
    | none =>
      have ne : v ≠ p i := fun h => by have := (lookup_spec p inj i v).2 h.symm; simp_all
      simpa [project,tag,eq,displacement,ne] using ih
    | some j =>
      have hj := (lookup_spec p inj j v).1 eq
      have test : j=i ↔ v=p i := by rw [← hj]; exact inj.eq_iff.symm
      simpa [project,tag,eq,displacement,test] using ih

lemma project_append (p : Ports k → V) (u v : List (V × Bool)) :
    project p (u++v) = project p u ++ project p v := by simp [project]

lemma projected_prefix (p : Ports k → V) (u : List (V × Bool)) (r : Nat) :
    (project p u).take (project p (u.take r)).length = project p (u.take r) := by
  conv_lhs => rw [← List.take_append_drop r u,project_append]
  simp

def portsAt (H : V → ℤ) (p : Ports k → V) (w : List (Ports k × Bool)) (t : Nat)
    (i : Ports k) := H (p i) + 2 * displacement (w.take t) i

noncomputable def profile (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) (v : V) :=
  (List.range t).foldl (fun a j => min (hi G p (portsAt H p w (j+1)) v)
    (max (lo G p (portsAt H p w (j+1)) v) a)) (H v)

lemma profile_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    profile G H p w (t+1) = clip G p (portsAt H p w (t+1)) (profile G H p w t) := by
  funext v
  simp [profile,clip,List.range_succ]

def norm (X Y : V → ℤ) := ∑ v, (X v-Y v).natAbs

noncomputable def variation (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :=
  ((List.range t).map (fun j => norm (profile G H p w (j+1)) (profile G H p w j))).sum

lemma var_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    variation G H p w (t+1) = variation G H p w t +
      norm (profile G H p w (t+1)) (profile G H p w t) := by
  simp [variation,List.range_succ]

lemma clamp_cost (G : SimpleGraph V) (p : Ports k → V) (h : Ports k → ℤ)
    (X Y : V → ℤ) (a : ∀ v, lo G p h v ≤ X v ∧ X v ≤ hi G p h v) :
    norm (clip G p h Y) Y + norm X (clip G p h Y) = norm X Y := by
  unfold norm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have bounds := a v
  unfold clip
  omega

lemma changed_norm (X Y Z : V → ℤ) (v : V)
    (jump : (X v-Y v).natAbs=2) (others : ∀ j, j≠v → X j=Y j) :
    norm X Z ≤ norm Y Z + 2 := by
  calc
    _ ≤ ∑ j, ((Y j-Z j).natAbs + (if j=v then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases eq : j=v
      · subst j; simp; omega
      · simp [eq,others _ eq]
    _ = _ := by simp [norm,Finset.sum_add_distrib]

lemma ports_sample (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat)
    (ok : fits G p (portsAt H p w t)) :
    profile G H p w t ∘ p = portsAt H p w t := by
  funext i
  cases t with
  | zero => simp [profile,portsAt,displacement]
  | succ j => rw [Function.comp_apply,profile_succ]; exact at_port G conn p _ ok _ i

lemma profile_unit (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat) :
    unit G (profile G H p w t) ∧ ∀ v, profile G H p w t v % 2 = H v % 2 := by
  induction t with
  | zero => exact ⟨initial,fun _ => rfl⟩
  | succ t ih =>
    rw [profile_succ]
    apply clip_unit conn p initial ih.1 _ _ ih.2
    intro i
    unfold portsAt
    omega

end Trace

namespace Trace
open Moves Clamp Physical Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem lower_bound (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (u : List (V × Bool)) (ok : legal G H u) :
    let w := project p u
    (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*u.length := by
  let w := project p u
  let q := fun r => (project p (u.take r)).length
  let X := sample H u
  let Y := profile G H p w
  let C := variation G H p w
  have portEq (r : Nat) : portsAt H p w (q r) = X r ∘ p := by
    funext i
    unfold portsAt
    rw [show w.take (q r) = project p (u.take r) from projected_prefix p u r,recorded p inj]
    rfl
  have valid (r : Nat) (hr : r ≤ u.length) : unit G (X r) := prefix_tight G H u initial ok r hr
  have fit (r : Nat) (hr : r ≤ u.length) : fits G p (portsAt H p w (q r)) := by
    rw [portEq]
    exact fun i j => (dist_info conn (valid r hr) (p i) (p j)).1
  have inv (r : Nat) (hr : r ≤ u.length) :
      (∀ t ≤ q r, fits G p (portsAt H p w t)) ∧ C (q r) + norm (X r) (Y (q r)) ≤ 2*r := by
    induction r with
    | zero =>
      have q0 : q 0=0 := rfl
      refine ⟨fun t ht => ?_,?_⟩
      · have eq : t=q 0 := by omega
        rw [eq]; exact fit 0 hr
      · simp [q0,C,variation,norm,X,Y,profile,sample,Raise.height,displacement]
    | succ r ih =>
      have lt : r<u.length := by omega
      obtain ⟨oldfit,oldcost⟩ := ih (by omega)
      have small : q (r+1)=q r ∨ q (r+1)=q r+1 := by
        unfold q
        rw [List.take_succ_eq_append_getElem lt,project_append]
        cases h : tag p u[r] <;> simp [project,h]
      have step : norm (X (r+1)) (Y (q r)) ≤ norm (X r) (Y (q r)) + 2 := by
        apply changed_norm _ _ _ u[r].1
        · change (sample H u (r+1) _ - sample H u r _).natAbs=2
          rw [next H u r lt]
          cases h : u[r].2 <;> simp [h] <;> omega
        · intro j hj
          change sample H u (r+1) j = sample H u r j
          rw [next H u r lt]
          simp [Ne.symm hj]
      refine ⟨fun t ht => ?_,?_⟩
      · by_cases eq : t=q (r+1)
        · rw [eq]; exact fit (r+1) hr
        · exact oldfit t (by omega)
      · rcases small with same | inc
        · rw [same]; omega
        · have a (v : V) := inside conn (valid (r+1) hr) p v
          have price := clamp_cost G p (portsAt H p w (q (r+1))) (X (r+1)) (Y (q r))
            (by rw [portEq]; exact a)
          rw [inc] at price ⊢
          change norm (clip G p _ _) _ + norm _ (clip G p _ _) = _ at price
          rw [← profile_succ] at price
          change norm (Y (q r+1)) (Y (q r)) + norm (X (r+1)) (Y (q r+1)) = _ at price
          have ds : C (q r+1) = C (q r) + norm (Y (q r+1)) (Y (q r)) := var_succ _ _ _ _ _
          omega
  have final := inv u.length (Nat.le_refl _)
  have last : q u.length = w.length := by simp [q,w]
  rw [last] at final
  exact ⟨final.1,by change C w.length ≤ _; omega⟩

end Trace

namespace Trace
open Moves Clamp Raise Trips Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

lemma up_count (vertices : List V) (v : V) :
    displacement (vertices.map (fun j => (j,true))) v = (vertices.count v : ℤ) := by
  induction vertices with
  | nil => rfl
  | cons i vs ih =>
    simp only [List.map_cons,List.count_cons,Nat.cast_add]
    change (if i=v then (1:ℤ) else 0) + displacement _ _ = _
    rw [ih]
    by_cases h : i=v <;> simp [h,beq_iff_eq] <;> omega

theorem ascent (G : SimpleGraph V) (H x y : V → ℤ)
    (a : tight G H x) (b : tight G H y) (le : ∀ v, x v ≤ y v) :
    ∃ vs : List V, Trip G H x y (vs.map (fun v => (v,true))) ∧
      vs.length=remaining x y ∧ ∀ v, (vs.count v : ℤ)=y v-x v := by
  obtain ⟨vs,len,route⟩ := shortest_raise G H x y a b le
  have trip := from_route G H x y vs route
  refine ⟨vs,trip,len,fun v => ?_⟩
  have h := congrFun trip.finish v
  change x v + displacement _ v = y v at h
  rw [up_count] at h
  omega

lemma projected_list (p : Ports k → V) (b : Bool) (vs : List V) :
    project p (vs.map (fun v => (v,b))) = (vs.filterMap (lookup p)).map (fun i => (i,b)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases eq : lookup p v <;> simpa [project,tag,eq] using ih

lemma lookup_count (p : Ports k → V) (inj : Function.Injective p) (vs : List V)
    (i : Ports k) : (vs.filterMap (lookup p)).count i = vs.count (p i) := by
  rw [List.count_filterMap,List.count_eq_countP]
  apply congrArg (fun f => vs.countP f)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,lookup_spec p inj]
  exact eq_comm

lemma one_record (p : Ports k → V) (inj : Function.Injective p) (vs : List V)
    (i : Ports k) (b : Bool) (cnt : ∀ j, vs.count (p j) = if j=i then 1 else 0) :
    project p (vs.map (fun v => (v,b))) = [(i,b)] := by
  let l := vs.filterMap (lookup p)
  have c (j : Ports k) : l.count j = if j=i then 1 else 0 := (lookup_count p inj vs j).trans (cnt j)
  have all : ∀ j∈l, i=j := by
    intro j hj
    by_contra ne
    have z := c j
    simp [Ne.symm ne] at z
    exact (List.count_pos_iff.mpr hj).ne' z
  have len := (List.count_eq_length.mpr all)
  have one : l.count i=1 := by simpa using c i
  have eq := List.replicate_count_eq_of_count_eq_length len
  rw [one] at eq
  rw [projected_list,show vs.filterMap (lookup p) = [i] from eq.symm]
  rfl

theorem phase (G : SimpleGraph V) (H x y : V → ℤ) (p : Ports k → V)
    (inj : Function.Injective p) (a : tight G H x) (b : tight G H y)
    (i : Ports k) (s : Bool)
    (mon : ∀ v, if s then x v ≤ y v else y v ≤ x v)
    (delta : ∀ j, y (p j)-x (p j) = if j=i then (if s then 1 else -1) else 0) :
    ∃ u, Trip G H x y u ∧ project p u = [(i,s)] ∧
      2*u.length = norm (height H y) (height H x) := by
  cases s with
  | true =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G H x y a b mon
    refine ⟨_,trip,one_record p inj vs i true (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases eq : j=i <;> simp [eq] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.true_eq,if_true] at z
      unfold height
      omega
  | false =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G (fun v => -H v) (fun v => -x v) (fun v => -y v)
      ((neg_tight _ _ _).mpr a) ((neg_tight _ _ _).mpr b) (fun v => neg_le_neg (mon v))
    have tr := flip_trip trip
    have eq : ((vs.map (fun v => (v,true))).map Trips.flip) = vs.map (fun v => (v,false)) := by
      simp [List.map_map,Function.comp_def,Trips.flip]
    rw [eq] at tr
    refine ⟨_,tr,one_record p inj vs i false (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases e : j=i <;> simp [e] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.false_eq_true,if_false] at z
      unfold height
      omega

end Trace

namespace Trace
open Clamp Moves Raise Trips Physical Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem construct (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (ok : ∀ t ≤ w.length, fits G p (portsAt H p w t)) :
    ∃ u, project p u = w ∧ legal G H u ∧ 2*u.length = variation G H p w w.length := by
  let Y := profile G H p w
  let h := portsAt H p w
  let x := fun t v => (Y t v-H v)/2
  have yh (t : Nat) : height H (x t) = Y t := by
    funext v
    have par := (profile_unit G H p w initial conn t).2 v
    change Y t v % 2 = H v % 2 at par
    change H v + 2*((Y t v-H v)/2) = Y t v
    omega
  have tightX (t : Nat) : tight G H (x t) := by
    intro v z e
    rw [yh]
    exact (profile_unit G H p w initial conn t).1 v z e
  have hp (t : Nat) (ht : t ≤ w.length) (i : Ports k) : Y t (p i) = h t i :=
    congrFun (ports_sample G H p w initial conn t (ok t ht)) i
  have start : x 0 = fun _ => 0 := by
    funext v
    change (H v - H v)/2=0
    simp
  have build (t : Nat) (ht : t ≤ w.length) :
      ∃ u, Trip G H (fun _ => 0) (x t) u ∧ project p u = w.take t ∧
        2*u.length=variation G H p w t := by
    induction t with
    | zero =>
      refine ⟨[],⟨?_,?_⟩,rfl,rfl⟩
      · rw [start,shift_nil]
      · intro j; simpa [shift_nil,tight,height,unit] using initial
    | succ t ih =>
      have lt : t<w.length := by omega
      obtain ⟨u,trip,pr,cost⟩ := ih (by omega)
      let e := w[t]
      have dp (i : Ports k) : h (t+1) i = h t i + (if e.1=i then (if e.2 then 2 else -2) else 0) :=
        next (H ∘ p) w t lt i
      have old (v : V) (i : Ports k) :
          h t i - G.dist (p i) v ≤ Y t v ∧ Y t v ≤ h t i + G.dist (p i) v := by
        have a := abs_le.mp (dist_info conn (profile_unit G H p w initial conn t).1 (p i) v).1
        rw [← hp t (by omega) i]
        change -(G.dist (p i) v : ℤ) ≤ Y t (p i)-Y t v ∧
          Y t (p i)-Y t v ≤ (G.dist (p i) v : ℤ) at a
        omega
      have dir (v : V) : if e.2 then x t v ≤ x (t+1) v else x (t+1) v ≤ x t v := by
        have step : Y (t+1) v = min (hi G p (h (t+1)) v) (max (lo G p (h (t+1)) v) (Y t v)) :=
          congrFun (profile_succ G H p w t) v
        have a := congrFun (yh t) v
        have b := congrFun (yh (t+1)) v
        unfold height at a b
        cases sign : e.2 with
        | true =>
          have ub : Y t v ≤ hi G p (h (t+1)) v := by
            apply le_inf'
            intro i _
            have q := (old v i).2
            have d := dp i
            simp only [sign,if_true] at d
            split at d <;> omega
          simp only [if_true]
          omega
        | false =>
          have lb : lo G p (h (t+1)) v ≤ Y t v := by
            apply sup'_le
            intro i _
            have q := (old v i).1
            have d := dp i
            simp only [sign,Bool.false_eq_true,if_false] at d
            split at d <;> omega
          simp only [Bool.false_eq_true,if_false]
          omega
      have delta (j : Ports k) : x (t+1) (p j)-x t (p j) =
          if j=e.1 then (if e.2 then 1 else -1) else 0 := by
        have a := congrFun (yh t) (p j)
        have b := congrFun (yh (t+1)) (p j)
        unfold height at a b
        rw [hp t (by omega)] at a
        rw [hp (t+1) ht] at b
        have d := dp j
        by_cases eq : j=e.1 <;> cases sign : e.2 <;> simp [eq,Ne.symm,sign] at a b d ⊢ <;> omega
      obtain ⟨v,vtrip,vpr,vlen⟩ := phase G H _ _ p inj (tightX t) (tightX (t+1)) e.1 e.2 dir delta
      refine ⟨u++v,concatenate trip vtrip,?_,?_⟩
      · rw [project_append,pr,vpr,List.take_succ_eq_append_getElem lt]
      · rw [yh,yh] at vlen
        rw [List.length_append,var_succ]
        change 2*(u.length+v.length) = variation G H p w t + norm (Y (t+1)) (Y t)
        omega
  obtain ⟨u,trip,pr,cost⟩ := build w.length (Nat.le_refl _)
  refine ⟨u,by simpa using pr,?_,cost⟩
  intro j _ v z adj
  have good := trip.every j
  have zero (l : List (V × Bool)) : shifted (fun _ => 0) l = displacement l := by
    funext a; simp [shifted]
  rw [zero] at good
  exact legal_mod good v z adj

theorem exact_budget (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (b : Nat) :
    (∃ u : List (V × Bool), u.length ≤ b ∧ project p u = w ∧ legal G H u) ↔
      (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*b := by
  constructor
  · rintro ⟨u,ub,rfl,ok⟩
    obtain ⟨fit,cost⟩ := lower_bound G H p conn inj initial u ok
    exact ⟨fit,by omega⟩
  · rintro ⟨fit,budget⟩
    obtain ⟨u,recorded,ok,cost⟩ := construct G H p conn inj initial w fit
    exact ⟨u,by omega,recorded,ok⟩

end Trace

namespace Trace
open Clamp Physical Moves
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

def language (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V) : Set (List (Ports k × Bool)) :=
  {w | ∃ u, project p u = w ∧ legal G H u}
def positive (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V) : Set (List (Ports k × Bool)) :=
  {w | w∈language G H p ∧ ∀ e∈w, e.2=true}

theorem mem_language (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (hu : unit G H) (w : List (Ports k × Bool)) :
    w∈language G H p ↔ ∀ t≤w.length, fits G p (portsAt H p w t) := by
  constructor
  · rintro ⟨u,rfl,ok⟩
    exact (lower_bound G H p conn inj hu u ok).1
  · intro fit
    obtain ⟨u,hw,ok,_⟩ := construct G H p conn inj hu w fit
    exact ⟨u,hw,ok⟩

theorem profile_eq_language (G : SimpleGraph V) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (H K : V → ℤ)
    (hu : unit G H) (ku : unit G K) (delta : ∀ i j, H (p i)-H (p j)=K (p i)-K (p j)) :
    language G H p = language G K p := by
  ext w
  rw [mem_language G H p conn inj hu,mem_language G K p conn inj ku]
  have eq (t) (i j : Ports k) : portsAt H p w t i-portsAt H p w t j=portsAt K p w t i-portsAt K p w t j := by
    have := delta i j
    unfold portsAt
    omega
  simp only [fits,eq]
end Trace
end PEqualNP.Outside.L_pcx_620
namespace PEqualNP.Outside.L_pcx_620.Trace
open PEqualNP.Outside.L_pcx_619
open Moves Raise Physical Trips Clamp
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {k : Nat}
theorem saturate (G : SimpleGraph V) (p : Ports k → V) (conn : G.Connected) (inj : Function.Injective p)
    (H L : V→ℤ) (hu : unit G H) (lu : unit G L) :
    ∃ w ∈ positive G H p, ∀ i j, portsAt H p w w.length i - portsAt H p w w.length j =
      L (p i) - L (p j) := by
  classical
  let o : V := Classical.choice inferInstance
  let d := H o-L o
  let m := (Finset.univ : Finset V).sup (fun v=> (H v-(L v+d)).toNat)
  let Y (v : V) := L v+d+2*(m:ℤ)
  let y (v : V) := (Y v-H v)/2
  have high (v : V) : H v≤Y v := by
    have cmp : (H v-(L v+d)).toNat≤m := Finset.le_sup (f:=fun a => (H a-(L a+d)).toNat) (Finset.mem_univ v)
    dsimp [Y]
    omega
  have eq (v : V) : H v+2*y v=Y v := by
    have hh := (dist_info conn hu v o).2
    have hl := (dist_info conn lu v o).2
    dsimp [y,Y,d]
    omega
  have init : tight G H (fun _=>0) := by simpa [tight,height,unit] using hu
  have final : tight G H y := by
    intro v z adj
    change |(H v+2*y v)-(H z+2*y z)|=1
    rw [eq,eq]
    simpa [Y] using lu v z adj
  obtain ⟨vs,trip,_,_⟩ := ascent G H (fun _=>0) y init final (by
    intro v
    have h := high v
    dsimp [y]
    omega)
  let u := vs.map (fun v=>(v,true))
  let w := project p u
  have ok : legal G H u := by
    intro t ht v z e
    have h := trip.every t
    have zero (l : List (V × Bool)) : shifted (fun _=>0) l=displacement l := by
      funext a;simp [shifted]
    rw [zero] at h
    exact legal_mod h v z e
  have pos : ∀ a∈w, a.2=true := by
    dsimp [w,u]
    rw [projected_list]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rfl
  refine ⟨w,⟨⟨u,rfl,ok⟩,pos⟩,?_⟩
  have endpoint (i : Ports k) : portsAt H p w w.length i=Y (p i) := by
    have done := congrFun trip.finish (p i)
    have disp : displacement u (p i)=y (p i) := by simpa [shifted,u] using done
    simp only [portsAt,List.take_length,w,recorded p inj,disp,eq]
  intro i j
  rw [endpoint,endpoint]
  dsimp [Y]
  omega

theorem ordered_le (G : SimpleGraph V) (p : Ports k → V) (conn : G.Connected) (inj : Function.Injective p)
    (H K L : V→ℤ) (hu : unit G H) (ku : unit G K) (lu : unit G L)
    (incl : positive G H p ⊆ positive G K p) (a b : Ports k)
    (metric : (G.dist (p b) (p a) : ℤ)=L (p b)-L (p a)) :
    K (p b)-K (p a)≤H (p b)-H (p a) := by
  obtain ⟨w,hw,ep⟩ := saturate G p conn inj H L hu lu
  have mem := (incl hw).1
  have fit := (mem_language G K p conn inj ku w).mp mem w.length le_rfl b a
  have eq := ep b a
  rw [metric] at fit
  have hi := (abs_le.mp fit).2
  unfold portsAt at eq hi
  omega
end PEqualNP.Outside.L_pcx_620.Trace
