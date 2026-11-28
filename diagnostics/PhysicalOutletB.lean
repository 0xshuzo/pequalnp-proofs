import PEqualNP.Outside.L_meta_9772

namespace PEqualNP.Outside.L_meta_9806.CoreTap
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def raw : Fin 12 → Fin 14 := ![4,1,5,2,6,3,7,11,8,12,9,13]
def proj (x : Fin 14 → Bool) (i : Fin 12) := x (raw i)
def ren (i : Nat) := if h : i<12 then (raw ⟨i,h⟩).val else i+2
theorem ren_lt (i : Fin 12) : ren i.val<14 := by
  rw [ren,dif_pos i.isLt]
  exact (raw i).isLt
theorem ren_ge {i : Nat} (h : 12 ≤ i) : ren i=i+2 := by simp [ren,show ¬i<12 by omega]
theorem ren_raw (i : Fin 12) : ren i.val=(raw i).val := by simp [ren,i.isLt]

theorem getD_ge (w : List Bool) (i : Nat) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

def gstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem gstep_length (w : List Bool) (g : Gate) : (gstep w g).length = w.length + 1 := by
  simp [gstep]

theorem gstep_getD_lt (w : List Bool) (g : Gate) {i : ℕ} (h : i < w.length) :
    (gstep w g).getD i false = w.getD i false :=
  List.getD_append _ _ _ _ h

theorem gstep_getD_last (w : List Bool) (g : Gate) :
    (gstep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [gstep, List.getD_eq_getElem?_getD]

theorem gstep_or (w : List Bool) (a b : ℕ) :
    (gstep w ⟨.or, [a, b]⟩).getD w.length false = (w.getD a false || w.getD b false) := by
  rw [gstep_getD_last]; simp [GateOp.eval]

theorem fold_length (gs : List Gate) : ∀ w : List Bool,
    (gs.foldl gstep w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih => intro w; rw [List.foldl_cons, ih, gstep_length, List.length_cons]; omega

theorem fold_getD_lt (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl gstep w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i h
    rw [List.foldl_cons, ih _ _ (by rw [gstep_length]; omega), gstep_getD_lt _ _ h]

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

-- A gate with its wires renamed.
def renGate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩

-- The wire list `w'` carries every wire of `w` at its renamed place.
def Agree (w w' : List Bool) : Prop :=
  w'.length = w.length + 2 ∧ 12 ≤ w.length ∧ ∀ i, w'.getD (ren i) false = w.getD i false

-- Evaluating gates on `w` and the renamed gates on `w'` keeps the two wire lists in agreement.
theorem agree_fold (gs : List Gate) : ∀ w w' : List Bool, Agree w w' →
    Agree (gs.foldl gstep w) ((gs.map renGate).foldl gstep w') := by
  induction gs with
  | nil => intro w w' h; exact h
  | cons g gs ih =>
    rintro w w' ⟨hl, h12, hr⟩
    refine ih _ _ ⟨by rw [gstep_length, gstep_length, hl], by rw [gstep_length]; omega,
      fun i => ?_⟩
    rcases lt_trichotomy i w.length with hi | rfl | hi
    · have hi' : ren i < w'.length := by
        by_cases h : i < 12
        · exact (ren_lt ⟨i, h⟩).trans_le (by omega)
        · rw [ren_ge (by omega)]; omega
      rw [gstep_getD_lt _ _ hi', gstep_getD_lt _ _ hi, hr]
    · rw [ren_ge h12, ← hl, gstep_getD_last, gstep_getD_last]
      simp only [renGate, List.map_map, Function.comp_def, hr]
    · rw [ren_ge (by omega), getD_ge _ _ (by rw [gstep_length]; omega),
        getD_ge _ _ (by rw [gstep_length]; omega)]



theorem base_agree (x : Fin 14 → Bool) : Agree (List.ofFn (proj x)) (List.ofFn x) := by
  refine ⟨by simp,by simp,fun i => ?_⟩
  by_cases hi : i<12
  · let j : Fin 12 := ⟨i,hi⟩
    change (List.ofFn x).getD (ren j.val) false = _
    rw [ren_raw,getD_ofFn _ _ (raw j).isLt,getD_ofFn _ _ hi]
    rfl
  · rw [ren_ge (by omega),getD_ge _ _ (by simp; omega),getD_ge _ _ (by simp; omega)]
def tail (C : Circuit) (tap : Nat) : List Gate :=
  [⟨.or,[0,ren tap]⟩,⟨.and,[10,14+C.size]⟩,⟨.or,[ren C.output,14+C.size+1]⟩]
def liftC (C : Circuit) (tap : Nat) : Circuit :=
  ⟨C.gates.map renGate ++ tail C tap,14+C.size+2⟩
theorem cost (C : Circuit) (tap : Nat) : (liftC C tap).size=C.size+3 := by simp [liftC,Circuit.size,tail]
theorem fan (C : Circuit) (tap : Nat) (h : FanInTwo C) : FanInTwo (liftC C tap) := by
  intro g hg
  change g∈C.gates.map renGate ++ tail C tap at hg
  rcases List.mem_append.mp hg with a|a
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    simpa [renGate] using h u hu
  · simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> simp
theorem gstep_and (w : List Bool) (a b : Nat) :
    (gstep w ⟨.and,[a,b]⟩).getD w.length false = (w.getD a false && w.getD b false) := by
  rw [gstep_getD_last]; simp [GateOp.eval]

theorem lift_eval (C : Circuit) (tap : Nat) (valid : C.output < 12+C.size) (x : Fin 14 → Bool) :
    (liftC C tap).eval (List.ofFn x) =
      (C.eval (List.ofFn (proj x)) || (x 10 && (x 0 || (C.wires (List.ofFn (proj x))).getD tap false))) := by
  let W := (C.gates.map renGate).foldl gstep (List.ofFn x)
  let z := 14+C.size
  have hw : W.length=z := by simp [W,z,fold_length,Circuit.size]
  obtain ⟨_,_,hr⟩ := agree_fold C.gates _ _ (base_agree x)
  have old : W.getD (ren C.output) false=C.eval (List.ofFn (proj x)) := hr _
  have tp : W.getD (ren tap) false=(C.wires (List.ofFn (proj x))).getD tap false := hr _
  have pin (i : Fin 14) : W.getD i.val false=x i := by
    change ((C.gates.map renGate).foldl gstep (List.ofFn x)).getD _ false=_
    rw [fold_getD_lt _ _ _ (by simp),getD_ofFn _ _ i.isLt]
  have ok : ren C.output<W.length := by
    rw [hw]
    by_cases h : C.output<12
    · have H : ren C.output < 14 := ren_lt ⟨C.output,h⟩; dsimp [z]; omega
    · rw [ren_ge (by omega)]; dsimp [z]; omega
  let W1 := gstep W ⟨.or,[0,ren tap]⟩
  let W2 := gstep W1 ⟨.and,[10,z]⟩
  have l1 : W1.length=z+1 := by change (gstep W _).length=_; rw [gstep_length,hw]
  have l2 : W2.length=z+2 := by change (gstep W1 _).length=_; rw [gstep_length,l1]
  have out1 : W1.getD (ren C.output) false=C.eval (List.ofFn (proj x)) := (gstep_getD_lt _ _ ok).trans old
  have out2 : W2.getD (ren C.output) false=C.eval (List.ofFn (proj x)) :=
    (gstep_getD_lt _ _ (by omega : ren C.output<W1.length)).trans out1
  have raw10 : W1.getD 10 false = x 10 :=
    (gstep_getD_lt _ _ (by dsimp [z] at hw; omega : 10<W.length)).trans (pin 10)
  have q1 : W1.getD z false=(x 0 || (C.wires (List.ofFn (proj x))).getD tap false) := by
    change (gstep W _).getD z false=_
    have p0 : W.getD 0 false=x 0 := pin 0
    rw [←hw,gstep_or,p0,tp]
  have q2 : W2.getD (z+1) false=(x 10 && (x 0 || (C.wires (List.ofFn (proj x))).getD tap false)) := by
    change (gstep W1 _).getD (z+1) false=_
    rw [←l1,gstep_and,raw10,q1]
  change ((C.gates.map renGate ++ tail C tap).foldl gstep (List.ofFn x)).getD (z+2) false=_
  rw [List.foldl_append]
  change (gstep W2 ⟨.or,[ren C.output,z+1]⟩).getD (z+2) false=_
  rw [←l2,gstep_or,out2,q2]
def small (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def target (x : Fin 14 → Bool) := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
theorem decomposition (x : Fin 14 → Bool) : target x = (small (proj x) || (x 10 && (x 0 || (x 4 || x 5)))) := by
  change ((x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)) = ((x 4 && x 11) || (x 4 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 5 && x 12) || (x 5 && x 9) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 6 && x 11) || (x 6 && x 8) || (x 6 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 10 && (x 0 || (x 4 || x 5))))
  simp only [Bool.and_or_distrib_left] <;> ac_rfl
theorem tap_suffices (C : Circuit) (tap : Nat) (ok : FanInTwo C) (size : C.size≤21)
    (valid : C.output<12+C.size) (ev : ∀y : Fin 12 → Bool,C.eval (List.ofFn y)=small y)
    (second : ∀y : Fin 12 → Bool,small y=false →
       (C.wires (List.ofFn y)).getD tap false=(y 0 || y 2)) :
    HasCircuitSize 14 target 24 := by
  refine ⟨liftC C tap,fan C tap ok,by rw [cost]; omega,?_⟩
  intro x
  rw [lift_eval C tap valid x,ev,decomposition]
  cases h : small (proj x) with
  | true => simp
  | false =>
    rw [second (proj x) h]
    rfl
theorem lift_mono (C : Circuit) (tap : Nat) (h : Monotone2 C) : Monotone2 (liftC C tap) := by
  intro g hg
  change g∈C.gates.map renGate ++ tail C tap at hg
  rcases List.mem_append.mp hg with a|a
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    simpa [renGate] using h u hu
  · simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> simp

def helpful (C : Circuit) (tap : Nat) := (∀y : Fin 12 → Bool,C.eval (List.ofFn y)=small y) ∧
  ∀y : Fin 12 → Bool,small y=false → (C.wires (List.ofFn y)).getD tap false=(y 0 || y 2)
def es : List (Fin 14 × Fin 14) := [(0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def natEdges : List (Nat × Nat) := [(0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem target_form (x : Fin 14 → Bool) : target x=true ↔
    ∃u v : Fin 14,(u.val,v.val)∈natEdges ∧ x u=true ∧ x v=true := by
  have form : target x=es.any (fun p => x p.1 && x p.2) := by
    simp only [target,es,List.any,Bool.or_false] <;> ac_rfl
  have ident : ∀u v : Fin 14,(u,v)∈es ↔ (u.val,v.val)∈natEdges := by decide +kernel
  rw [form,List.any_eq_true]
  constructor
  · rintro ⟨⟨u,v⟩,h,hx⟩
    exact ⟨u,v,(ident u v).mp h,(Bool.and_eq_true_iff.mp hx).1,(Bool.and_eq_true_iff.mp hx).2⟩
  · rintro ⟨u,v,h,hu,hv⟩
    exact ⟨(u,v),(ident u v).mpr h,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩
theorem output_valid (C : Circuit) (tap : Nat) (h : helpful C tap) : C.output<12+C.size := by
  by_contra! large
  let x : Fin 12 → Bool := fun i => decide (i=0 ∨ i=7)
  have edge : small x=true := by rfl
  have ev := h.1 x
  change (C.gates.foldl gstep (List.ofFn x)).getD C.output false=small x at ev
  rw [getD_ge _ _ (by simpa [fold_length,Circuit.size] using large),edge] at ev
  contradiction
theorem joint_lower (C : Circuit) (tap : Nat) (m : Monotone2 C) (h : helpful C tap) : 22≤C.size := by
  by_contra! short
  have eq (x : Fin 14 → Bool) : (liftC C tap).eval (List.ofFn x) = target x := by
    rw [lift_eval C tap (output_valid C tap h) x,h.1,decomposition]
    cases z : small (proj x) with
    | true => simp
    | false => rw [h.2 (proj x) z]; rfl
  apply PEqualNP.Outside.L_meta_9772
  refine ⟨liftC C tap,lift_mono C tap m,by rw [cost]; omega,?_⟩
  intro x
  rw [eq]
  exact target_form x


namespace Conduit

-- At a fixed pure-input assignment the two new raw inputs can be sent only
-- through a single Boolean port. The decoder itself may be arbitrary.
theorem twoMaps (f g : Bool → Bool) (lo hi : Bool)
    (a : f lo=false) (b : g lo=false) (c : f hi=true) (d : g hi=true) :
    ∀ z, f z=g z := by
  intro z
  cases lo <;> cases hi <;> cases z <;> simp_all

def leafProfile (t x y : Bool) := y && (x || t)
theorem contrast {A : Type} (tap src : A → Bool) (valid : A → Prop)
    (wave : Bool → Bool → Bool → Bool) (out : A → Bool → Bool)
    (eqn : ∀ a, valid a → ∀ x y, out a (wave x y (src a)) = leafProfile (tap a) x y)
    (a b : A) (ha : valid a) (hb : valid b) (equal : src a=src b) : tap a=tap b := by
  have ea := eqn a ha
  have eb := eqn b hb
  rw [equal] at ea
  have al : out a (wave false false (src b))=false := by simpa [leafProfile] using ea false false
  have bl : out b (wave false false (src b))=false := by simpa [leafProfile] using eb false false
  have ah : out a (wave true true (src b))=true := by simpa [leafProfile] using ea true true
  have bh : out b (wave true true (src b))=true := by simpa [leafProfile] using eb true true
  have mid := twoMaps (out a) (out b) _ _ al bl ah bh (wave false true (src b))
  rw [ea false true,eb false true] at mid
  simpa [leafProfile] using mid

theorem locked {A : Type} (tap src : A → Bool) (valid : A → Prop)
    (wave : Bool → Bool → Bool → Bool) (out : A → Bool → Bool)
    (eqn : ∀ a, valid a → ∀ x y, out a (wave x y (src a)) = leafProfile (tap a) x y)
    (p q : A) (vp : valid p) (vq : valid q) (tp : tap p=false) (tq : tap q=true)
    (ordered : src p=true → src q=true) : ∀ a, valid a → src a=tap a := by
  have diff : src p ≠ src q := by
    intro e
    have u := contrast tap src valid wave out eqn p q vp vq e
    simp [tp,tq] at u
  have two : src p=false ∧ src q=true := by
    cases hp : src p <;> cases hq : src q <;> simp_all
  intro a ha
  cases hs : src a
  · have h := contrast tap src valid wave out eqn a p ha vp (hs.trans two.1.symm)
    rw [h,tp]
  · have h := contrast tap src valid wave out eqn a q ha vq (hs.trans two.2.symm)
    rw [h,tq]

def original (s : Fin 12 → Bool) := s 0 || s 2
def zeroRow : Fin 12 → Bool := fun _ => false
def oneRow : Fin 12 → Bool := fun i => decide (i=0)
theorem original_price (C : Circuit) (port : Nat) (mon : Monotone2 C)
    (correct : ∀ s : Fin 12 → Bool, C.eval (List.ofFn s)=small s)
    (wave : Bool → Bool → Bool → Bool) (out : (Fin 12 → Bool) → Bool → Bool)
    (neutral : ∀ s : Fin 12 → Bool, small s=false → ∀ x y,
      out s (wave x y ((C.wires (List.ofFn s)).getD port false)) = leafProfile (original s) x y)
    (order : (C.wires (List.ofFn zeroRow)).getD port false=true →
      (C.wires (List.ofFn oneRow)).getD port false=true) : 22 ≤ C.size := by
  apply joint_lower C port mon
  refine ⟨correct,?_⟩
  exact locked original (fun s => (C.wires (List.ofFn s)).getD port false) (fun s => small s=false)
    wave out neutral zeroRow oneRow (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) order

def ordered (w z : List Bool) := w.length=z.length ∧ ∀ i, w.getD i false=true → z.getD i false=true
theorem gateOrdered {w z : List Bool} (h : ordered w z) (ins : List Nat) (op : GateOp)
    (m : op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) :
    op.eval (ins.map fun j => w.getD j false)=true → op.eval (ins.map fun j => z.getD j false)=true := by
  rcases m with rfl | rfl
  · simp only [GateOp.eval,List.all_map,Function.comp_def,id_eq,List.all_eq_true]
    exact fun ok i hi => h.2 i (ok i hi)
  · simp only [GateOp.eval,List.any_map,Function.comp_def,id_eq,List.any_eq_true]
    rintro ⟨i,hi,hy⟩
    exact ⟨i,hi,h.2 i hy⟩
theorem stepOrdered {w z : List Bool} (h : ordered w z) (g : Gate)
    (m : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) : ordered (gstep w g) (gstep z g) := by
  refine ⟨by simpa only [gstep_length] using congrArg (fun v : Nat => v+1) h.1,?_⟩
  intro i
  by_cases lo : i<w.length
  · rw [gstep_getD_lt _ _ lo,gstep_getD_lt _ _ (lo.trans_le (Nat.le_of_eq h.1))]
    exact h.2 i
  by_cases eq : i=w.length
  · rw [eq,gstep_getD_last,show w.length=z.length from h.1,gstep_getD_last]
    exact gateOrdered h _ _ m
  · have big : (gstep w g).length ≤ i := by rw [gstep_length]; omega
    rw [getD_ge _ _ big]
    exact fun h => Bool.noConfusion h
theorem foldedOrdered (gs : List Gate) (m : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp))
    {w z : List Bool} (h : ordered w z) : ordered (gs.foldl gstep w) (gs.foldl gstep z) := by
  induction gs generalizing w z with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun v hv => m v (by simp [hv])) (stepOrdered h g (m g (by simp)))
theorem physicalOrder (C : Circuit) (m : Monotone2 C) (j : Nat) :
    (C.wires (List.ofFn zeroRow)).getD j false=true → (C.wires (List.ofFn oneRow)).getD j false=true := by
  have base : ordered (List.ofFn zeroRow) (List.ofFn oneRow) := by
    refine ⟨by simp,?_⟩
    intro i
    by_cases hi : i<12
    · rw [getD_ofFn zeroRow i hi]
      exact fun h => Bool.noConfusion h
    · have large : (List.ofFn zeroRow).length ≤ i := by simpa using Nat.le_of_not_gt hi
      rw [getD_ge _ _ large]
      exact fun h => Bool.noConfusion h
  exact (foldedOrdered C.gates (fun g hg => (m g hg).1) base).2 j
theorem purePrice (C : Circuit) (j : Nat) (m : Monotone2 C)
    (correct : ∀ s : Fin 12 → Bool, C.eval (List.ofFn s)=small s)
    (wave : Bool → Bool → Bool → Bool) (out : (Fin 12 → Bool) → Bool → Bool)
    (graft : ∀ s : Fin 12 → Bool, small s=false → ∀ x y,
      out s (wave x y ((C.wires (List.ofFn s)).getD j false)) = leafProfile (original s) x y) :
    22 ≤ C.size :=
  original_price C j m correct wave out graft (physicalOrder C m j)


def watch (stop : Option Nat) (d : List Bool) (g : Gate) : List Bool :=
  d ++ [if stop=some d.length then false else g.inputs.any (fun i => d.getD i false)]
def agrees (d a b : List Bool) : Prop :=
  a.length=d.length ∧ b.length=d.length ∧ ∀ i, d.getD i false=false → a.getD i false=b.getD i false
theorem track (stop : Option Nat) (gs : List Gate) {d a b : List Bool} (initial : agrees d a b)
    (anchor : ∀ i, stop=some i → (gs.foldl gstep a).getD i false=(gs.foldl gstep b).getD i false) :
    agrees (gs.foldl (watch stop) d) (gs.foldl gstep a) (gs.foldl gstep b) := by
  induction gs generalizing d a b with
  | nil => exact initial
  | cons g gs ih =>
    apply ih (anchor:=anchor)
    obtain ⟨al,bl,eqs⟩ := initial
    refine ⟨by simp [watch,gstep_length,al],by simp [watch,gstep_length,bl],?_⟩
    intro i dh
    by_cases early : i<d.length
    · rw [gstep_getD_lt _ _ (show i<a.length by omega),gstep_getD_lt _ _ (show i<b.length by omega)]
      apply eqs i
      simpa only [watch,List.getD_append _ _ _ _ early] using dh
    by_cases atEnd : i=d.length
    · subst i
      by_cases hit : stop=some d.length
      · have h := anchor d.length hit
        change (gs.foldl gstep (gstep a g)).getD d.length false=(gs.foldl gstep (gstep b g)).getD d.length false at h
        rwa [fold_getD_lt _ _ _ (by rw [gstep_length]; omega),
             fold_getD_lt _ _ _ (by rw [gstep_length]; omega)] at h
      · have dep : g.inputs.any (fun i => d.getD i false)=false := by
          simpa [watch,hit,List.getD_eq_getElem?_getD] using dh
        have args : (g.inputs.map fun i => a.getD i false)=(g.inputs.map fun i => b.getD i false) := by
          apply List.map_congr_left
          intro i hi
          apply eqs i
          by_contra hn
          have yes : d.getD i false=true := by cases h : d.getD i false <;> simp_all
          have present : g.inputs.any (fun i => d.getD i false)=true := List.any_eq_true.mpr ⟨i,hi,yes⟩
          simp [present] at dep
        calc
          (gstep a g).getD d.length false = g.op.eval (g.inputs.map fun i => a.getD i false) := by rw [← al,gstep_getD_last]
          _ = g.op.eval (g.inputs.map fun i => b.getD i false) := congrArg _ args
          _ = (gstep b g).getD d.length false := by rw [← bl,gstep_getD_last]
    · have la : (gstep a g).length ≤ i := by rw [gstep_length]; omega
      have lb : (gstep b g).length ≤ i := by rw [gstep_length]; omega
      rw [getD_ge _ _ la,getD_ge _ _ lb]
def seed (dirty : Fin 14 → Bool) (stop : Option Nat) : List Bool :=
  List.ofFn fun i => if stop=some i.val then false else dirty i
def tainted (C : Circuit) (dirty : Fin 14 → Bool) (stop : Option Nat) (v : Nat) :=
  (C.gates.foldl (watch stop) (seed dirty stop)).getD v false
def signal (C : Circuit) (v : Nat) (x : Fin 14 → Bool) := (C.wires (List.ofFn x)).getD v false

theorem clean_signal (C : Circuit) (dirty : Fin 14 → Bool) (stop : Option Nat) (v : Nat)
    (x y : Fin 14 → Bool) (same : ∀ i, dirty i=false → x i=y i)
    (anch : ∀ i, stop=some i → signal C i x=signal C i y) (clean : tainted C dirty stop v=false) :
    signal C v x=signal C v y := by
  have init : agrees (seed dirty stop) (List.ofFn x) (List.ofFn y) := by
    refine ⟨by simp [seed],by simp [seed],?_⟩
    intro i h
    by_cases hi : i<14
    · by_cases st : stop=some i
      · have r := anch i st
        change (C.gates.foldl gstep (List.ofFn x)).getD i false=(C.gates.foldl gstep (List.ofFn y)).getD i false at r
        rwa [fold_getD_lt _ _ _ (by simpa using hi),fold_getD_lt _ _ _ (by simpa using hi)] at r
      · rw [getD_ofFn x i hi,getD_ofFn y i hi]
        apply same
        unfold seed at h
        rw [getD_ofFn _ i hi,if_neg st] at h
        exact h
    · rw [getD_ge _ _ (show (List.ofFn x).length ≤ i from by simpa using Nat.le_of_not_gt hi),getD_ge _ _ (show (List.ofFn y).length ≤ i from by simpa using Nat.le_of_not_gt hi)]
  exact (track stop C.gates init anch).2.2 v clean

def frame (s : Fin 12 → Bool) (x y : Bool) : Fin 14 → Bool :=
  ![x,s 1,s 3,s 5,s 0,s 2,s 4,s 6,s 8,s 10,y,s 7,s 9,s 11]
def outerDirty (i : Fin 14) := decide (i=0 ∨ i=10)
def innerDirty (i : Fin 14) := !outerDirty i
theorem frameOuter (s : Fin 12 → Bool) (x y u v : Bool) (i : Fin 14)
    (clean : outerDirty i=false) : frame s x y i=frame s u v i := by
  fin_cases i <;> simp_all [outerDirty,frame]
theorem frameInner (s t : Fin 12 → Bool) (x y : Bool) (i : Fin 14)
    (clean : innerDirty i=false) : frame s x y i=frame t x y i := by
  fin_cases i <;> simp_all [innerDirty,outerDirty,frame]

-- The exclusive wire hypotheses below are decidable graph sweeps on the actual
-- circuit program. The tap match is required only with the two external pins zero.
theorem outer_link (C : Circuit) (z : Nat) (closed : tainted C outerDirty (some z) C.output=false)
    (s : Fin 12 → Bool) (x y u v : Bool) (match' : signal C z (frame s x y)=signal C z (frame s u v)) :
    C.eval (List.ofFn (frame s x y))=C.eval (List.ofFn (frame s u v)) := by
  apply clean_signal C outerDirty (some z) C.output _ _ (frameOuter s x y u v) _ closed
  intro i h
  obtain rfl := Option.some.inj h
  exact match'
theorem inner_link (C : Circuit) (z j : Nat) (closed : tainted C innerDirty (some j) z=false)
    (s t : Fin 12 → Bool) (x y : Bool) (match' : signal C j (frame s x y)=signal C j (frame t x y)) :
    signal C z (frame s x y)=signal C z (frame t x y) := by
  apply clean_signal C innerDirty (some j) z _ _ (frameInner s t x y) _ closed
  intro i h
  obtain rfl := Option.some.inj h
  exact match'
theorem tap_clean (C : Circuit) (j : Nat) (closed : tainted C outerDirty none j=false)
    (s : Fin 12 → Bool) (x y : Bool) :
    signal C j (frame s x y)=signal C j (frame s false false) := by
  apply clean_signal C outerDirty none j _ _ (frameOuter s x y false false) _ closed
  intro i h
  cases h


theorem factors {A Q : Type} (f : A → Bool) (key : A → Q)
    (same : ∀ a b, key a=key b → f a=f b) :
    ∃ h : Q → Bool, ∀ a, h (key a)=f a := by
  classical
  let g (q : Q) := if h : ∃ a, key a=q then f h.choose else false
  refine ⟨g,?_⟩
  intro a
  have ex : ∃ b, key b=key a := ⟨a,rfl⟩
  simp only [g,dif_pos ex]
  exact same _ a ex.choose_spec

theorem frameGraph (s : Fin 12 → Bool) (x y : Bool) :
    target (frame s x y) = (small s || leafProfile (original s) x y) := by
  have meet : proj (frame s x y)=s := by funext i; fin_cases i <;> rfl
  rw [decomposition,meet]
  rfl

-- All three exclusivity assumptions can be checked by a forward traversal
-- of the physical circuit. The final match compares only the neutral face.
theorem physicalOutlet (C D : Circuit) (z j port : Nat) (m : Monotone2 D)
    (base : ∀ s : Fin 12 → Bool, D.eval (List.ofFn s)=small s)
    (correct : ∀ x : Fin 14 → Bool, C.eval (List.ofFn x)=target x)
    (cutOut : tainted C outerDirty (some z) C.output=false)
    (cutIn : tainted C innerDirty (some j) z=false)
    (cleanTap : tainted C outerDirty none j=false)
    (neutral : ∀ s : Fin 12 → Bool, signal C j (frame s false false)=(D.wires (List.ofFn s)).getD port false) :
    22 ≤ D.size := by
  let src (s : Fin 12 → Bool) := (D.wires (List.ofFn s)).getD port false
  let wire (a : (Fin 12 → Bool) × Bool × Bool) := signal C z (frame a.1 a.2.1 a.2.2)
  let readOut (a : (Fin 12 → Bool) × Bool × Bool) := C.eval (List.ofFn (frame a.1 a.2.1 a.2.2))
  have tapping (s : Fin 12 → Bool) (x y : Bool) : signal C j (frame s x y)=src s :=
    (tap_clean C j cleanTap s x y).trans (neutral s)
  obtain ⟨g,hg⟩ := factors wire (fun a => (src a.1,a.2)) (by
    rintro ⟨s,x,y⟩ ⟨t,u,v⟩ h
    change (src s,(x,y))=(src t,(u,v)) at h
    obtain ⟨ports,axy⟩ := Prod.mk.inj h
    obtain ⟨hx,hy⟩ := Prod.mk.inj axy
    subst u
    subst v
    exact inner_link C z j cutIn s t x y ((tapping s x y).trans (ports.trans (tapping t x y).symm)))
  obtain ⟨d,hd⟩ := factors readOut (fun a => (a.1,wire a)) (by
    rintro ⟨s,x,y⟩ ⟨t,u,v⟩ h
    change (s,wire (s,x,y))=(t,wire (t,u,v)) at h
    obtain ⟨eqs,w⟩ := Prod.mk.inj h
    subst t
    exact outer_link C z cutOut s x y u v w)
  apply purePrice D port m base (fun x y b => g (b,x,y)) (fun s b => d (s,b))
  intro s hs x y
  calc
    d (s,g (src s,x,y)) = d (s,wire (s,x,y)) := congrArg (fun b => d (s,b)) (hg (s,x,y))
    _ = readOut (s,x,y) := hd (s,x,y)
    _ = target (frame s x y) := correct _
    _ = leafProfile (original s) x y := by simp [frameGraph,hs]

def sample25 : Circuit := ⟨[⟨.or,[4,5]⟩,⟨.or,[0,14]⟩,⟨.and,[10,15]⟩,⟨.or,[11,13]⟩,⟨.and,[4,17]⟩,⟨.or,[7,9]⟩,⟨.or,[19,13]⟩,⟨.and,[1,20]⟩,⟨.or,[12,9]⟩,⟨.and,[5,22]⟩,⟨.or,[8,12]⟩,⟨.or,[24,13]⟩,⟨.and,[2,25]⟩,⟨.or,[11,8]⟩,⟨.or,[27,9]⟩,⟨.and,[6,28]⟩,⟨.or,[7,11]⟩,⟨.or,[30,12]⟩,⟨.and,[3,31]⟩,⟨.or,[18,21]⟩,⟨.or,[33,23]⟩,⟨.or,[34,26]⟩,⟨.or,[35,29]⟩,⟨.or,[36,32]⟩,⟨.or,[37,16]⟩],38⟩
theorem sample_cuts : tainted sample25 outerDirty (some 16) sample25.output=false ∧
    tainted sample25 innerDirty (some 14) 16=false ∧ tainted sample25 outerDirty none 14=false := by decide +kernel

end Conduit
end PEqualNP.Outside.L_meta_9806.CoreTap
