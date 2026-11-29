import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.LeafPrefix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def raw : Fin 13 → Fin 16 := ![11,10,7,13,8,9,12,15,3,5,6,2,1]
def start (x : Fin 14 → Bool) : List Bool :=
  (List.ofFn x) ++ [x 0 && x 10, x 4 || (x 0 && x 10)]
def proj (x : Fin 14 → Bool) (i : Fin 13) := (start x).getD (raw i).val false
def ren (i : Nat) := if h : i<13 then (raw ⟨i,h⟩).val else i+3
theorem ren_lt (i : Fin 13) : ren i.val<16 := by
  rw [ren,dif_pos i.isLt]
  exact (raw i).isLt
theorem ren_ge {i : Nat} (h : 13 ≤ i) : ren i=i+3 := by simp [ren,show ¬i<13 by omega]
theorem ren_raw (i : Fin 13) : ren i.val=(raw i).val := by simp [ren,i.isLt]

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
  w'.length = w.length + 3 ∧ 13 ≤ w.length ∧ ∀ i, w'.getD (ren i) false = w.getD i false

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
        by_cases h : i < 13
        · exact (ren_lt ⟨i, h⟩).trans_le (by omega)
        · rw [ren_ge (by omega)]; omega
      rw [gstep_getD_lt _ _ hi', gstep_getD_lt _ _ hi, hr]
    · rw [ren_ge h12, ← hl, gstep_getD_last, gstep_getD_last]
      simp only [renGate, List.map_map, Function.comp_def, hr]
    · rw [ren_ge (by omega), getD_ge _ _ (by rw [gstep_length]; omega),
        getD_ge _ _ (by rw [gstep_length]; omega)]



theorem base_agree (x : Fin 14 → Bool) : Agree (List.ofFn (proj x)) (start x) := by
  refine ⟨by simp [start],by simp,fun i => ?_⟩
  by_cases hi : i<13
  · let j : Fin 13 := ⟨i,hi⟩
    change (start x).getD (ren j.val) false = _
    rw [ren_raw,getD_ofFn _ _ hi]
    rfl
  · rw [ren_ge (by omega),getD_ge _ _ (by simp [start]; omega),getD_ge _ _ (by simp; omega)]

def headG : List Gate := [⟨.and,[0,10]⟩,⟨.or,[4,14]⟩]
def liftC (C : Circuit) : Circuit := ⟨headG ++ C.gates.map renGate, ren C.output⟩
theorem cost (C : Circuit) : (liftC C).size=C.size+2 := by simp [liftC,Circuit.size,headG,Nat.add_comm] <;> omega
theorem fan (C : Circuit) (h : FanInTwo C) : FanInTwo (liftC C) := by
  intro g hg
  change g ∈ headG ++ C.gates.map renGate at hg
  rcases List.mem_append.mp hg with a|a
  · simp only [headG,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl <;> simp
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    simpa [renGate] using h u hu

theorem starting (x : Fin 14 → Bool) : headG.foldl gstep (List.ofFn x) = start x := by
  simp [headG,gstep,GateOp.eval,start,List.getD_eq_getElem?_getD,List.getElem?_append]

theorem evaluate (C : Circuit) (x : Fin 14 → Bool) :
    (liftC C).eval (List.ofFn x) = C.eval (List.ofFn (proj x)) := by
  change ((headG ++ C.gates.map renGate).foldl gstep (List.ofFn x)).getD (ren C.output) false = _
  rw [List.foldl_append, starting]
  exact (agree_fold C.gates _ _ (base_agree x)).2.2 C.output
def donor (x : Fin 13 → Bool) := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 2 && x 8) || (x 2 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def target (x : Fin 14 → Bool) := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
theorem semantics (x : Fin 14 → Bool) : donor (proj x) = target x := by
  have orig (i : Fin 14) : (start x).getD i.val false = x i := by
    rw [start,List.getD_append _ _ _ _ (by simpa using i.isLt),getD_ofFn _ _ i.isLt]
  have last : (start x).getD 15 false = (x 4 || (x 0 && x 10)) := by
    simp [start,List.getD_eq_getElem?_getD,List.getElem?_append]
  have q0 : proj x 0 = x 11 := orig 11
  have q1 : proj x 1 = x 10 := orig 10
  have q2 : proj x 2 = x 7 := orig 7
  have q3 : proj x 3 = x 13 := orig 13
  have q4 : proj x 4 = x 8 := orig 8
  have q5 : proj x 5 = x 9 := orig 9
  have q6 : proj x 6 = x 12 := orig 12
  have q7 : proj x 7 = (x 4 || (x 0 && x 10)) := last
  have q8 : proj x 8 = x 3 := orig 3
  have q9 : proj x 9 = x 5 := orig 5
  have q10 : proj x 10 = x 6 := orig 6
  have q11 : proj x 11 = x 2 := orig 2
  have q12 : proj x 12 = x 1 := orig 1
  simp only [donor,target,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12]
  cases a : x 0 <;> cases b : x 10 <;> simp [a,b] <;> ac_rfl
theorem transfer {k : Nat} (h : HasCircuitSize 13 donor k) : HasCircuitSize 14 target (k+2) := by
  obtain ⟨C,hc,hs,ev⟩ := h
  exact ⟨liftC C,fan C hc,by rw [cost]; omega,fun x => (evaluate C x).trans ((ev _).trans (semantics x))⟩

theorem twentyFour (h : HasCircuitSize 13 donor 22) : HasCircuitSize 14 target 24 := transfer h
end PEqualNP.Outside.L_meta_9806.LeafPrefix
