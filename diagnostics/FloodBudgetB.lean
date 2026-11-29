import PEqualNP.Outside.L_meta_25875

namespace RobustPins
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
abbrev V := Fin 64
def bits (v : V) := (Finset.univ : Finset (Fin 6)).filter (fun i => v.val.testBit i.val)
def G (u v : V) := ((bits u ∩ bits v).card % 2 == 1)
def edit (Z : Finset Nat) (g : Gate) : Gate :=
  match g.op,g.inputs with
  | .and,[a,b] => if a ∈ Z ∨ b ∈ Z then ⟨.or,[]⟩ else g
  | .or,[a,b] => if a ∈ Z then ⟨.or,[b]⟩ else if b ∈ Z then ⟨.or,[a]⟩ else g
  | .not,_ => ⟨.not,g.inputs.take 1⟩
  | _,_ => g
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def zeros (Z : Finset Nat) (w : List Bool) := ∀ i ∈ Z, i<w.length ∧ w.getD i false = false
theorem keep (Z : Finset Nat) (w : List Bool) (g : Gate) (h : zeros Z w) : zeros Z (step w g) := by
  intro i hi
  obtain ⟨lt,val⟩ := h i hi
  constructor
  · simp [step]; omega
  · simpa [step,List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using val
theorem sameStep (Z : Finset Nat) (w : List Bool) (g : Gate) (h : zeros Z w) :
    step w (edit Z g) = step w g := by
  have val (i : Nat) (hi : i∈Z) : w[i]?.getD false = false := by
    simpa only [List.getD_eq_getElem?_getD] using (h i hi).2
  obtain ⟨op,ls⟩ := g
  cases op <;> cases ls with
  | nil => rfl
  | cons a ls =>
    cases ls with
    | nil => rfl
    | cons b ls =>
      cases ls with
      | nil =>
        all_goals by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z <;>
          simp [edit,step,GateOp.eval,ha,hb,List.getD_eq_getElem?_getD,val]
      | cons c ls => rfl
theorem run (Z : Finset Nat) (L : List Gate) (w : List Bool) (h : zeros Z w) :
    (L.map (edit Z)).foldl step w = L.foldl step w := by
  induction L generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.foldl_cons,sameStep Z w g h,ih _ (keep Z w g h)]
def transformed (Z : Finset Nat) (C : Circuit) : Circuit := ⟨C.gates.map (edit Z),C.output⟩
theorem arity (Z : Finset Nat) (g : Gate) (h : g.inputs.length ≤ 2) : (edit Z g).inputs.length ≤ 2 := by
  obtain ⟨op,ls⟩ := g
  cases op <;> cases ls with
  | nil => simp [edit]
  | cons a ls =>
    cases ls with
    | nil => simp [edit]
    | cons b ls =>
      cases ls with
      | nil =>
        all_goals by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z <;> simp [edit,ha,hb]
      | cons c ls => simp at h

end RobustPins
namespace RobustPins
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def forced (Z : Finset Nat) (g : Gate) : Bool :=
  match g.op,g.inputs with
  | .and,[a,b] => decide (a∈Z ∨ b∈Z)
  | .or,[a,b] => decide (a∈Z ∧ b∈Z)
  | _,_ => false
def next (n : Nat) (Z : Finset Nat) (g : Gate) :=
  if forced Z g then insert n Z else Z
def rewrite (n : Nat) (Z : Finset Nat) : List Gate → List Gate
  | [] => []
  | g::gs => edit Z g :: rewrite (n+1) (next n Z g) gs
lemma lastFalse (Z : Finset Nat) (w : List Bool) (g : Gate) (h : zeros Z w)
    (hit : forced Z g = true) : g.op.eval (g.inputs.map fun i => w.getD i false) = false := by
  have val (i : Nat) (hi : i∈Z) : w[i]?.getD false = false := by
    simpa only [List.getD_eq_getElem?_getD] using (h i hi).2
  obtain ⟨op,ins⟩ := g
  cases op <;> cases ins with
  | nil => simp [forced] at hit
  | cons a ins =>
    cases ins with
    | nil => simp [forced] at hit
    | cons b ins =>
      cases ins with
      | cons c ins => simp [forced] at hit
      | nil =>
        all_goals by_cases ha : a∈Z <;> by_cases hb : b∈Z <;>
          simp_all [forced,GateOp.eval,List.getD_eq_getElem?_getD,val]
lemma keepNext (Z : Finset Nat) (w : List Bool) (g : Gate) (h : zeros Z w) :
    zeros (next w.length Z g) (step w g) := by
  by_cases hit : forced Z g = true
  · simp only [next,hit,ite_true]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨by simp [step],?_⟩
      simp [step,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl w.length),
        lastFalse Z w g h hit]
    · exact keep Z w g h i hi
  · simpa [next,hit] using keep Z w g h
lemma runFlood (L : List Gate) (w : List Bool) (Z : Finset Nat) (h : zeros Z w) :
    (rewrite w.length Z L).foldl step w = L.foldl step w := by
  induction L generalizing w Z with
  | nil => rfl
  | cons g gs ih =>
    simp only [rewrite,List.foldl_cons,sameStep Z w g h]
    have len : (step w g).length = w.length+1 := by simp [step]
    rw [← len]
    exact ih _ _ (keepNext Z w g h)
lemma arities (n : Nat) (Z : Finset Nat) (L : List Gate)
    (ok : ∀ g ∈ L,g.inputs.length ≤ 2) :
    ∀ g ∈ rewrite n Z L,g.inputs.length ≤ 2 := by
  induction L generalizing n Z with
  | nil => simp [rewrite]
  | cons a L ih =>
    intro g hg
    simp only [rewrite,List.mem_cons] at hg
    rcases hg with rfl | h
    · exact arity Z _ (ok a List.mem_cons_self)
    · exact ih _ _ (fun u hu=>ok u (List.mem_cons_of_mem _ hu)) _ h
end RobustPins
namespace RobustPins
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem floodCount (R B : Finset V) (Z : Finset Nat)
    (hr : 61 ≤ R.card) (hb : 61 ≤ B.card)
    (below : ∀ i ∈ Z, i < 128)
    (left : ∀ i ∈ Z, ∀ u ∈ R, i ≠ u.val)
    (right : ∀ i ∈ Z, ∀ v ∈ B, i ≠ 64+v.val)
    (C : Circuit) (ok : FanInTwo C) (reps : Represents G C) :
    11*(R.card+B.card) ≤ 10*((rewrite 128 Z C.gates).countP (fun g=>g.inputs.length==2)) + 34 := by
  let D : Circuit := ⟨rewrite 128 Z C.gates,C.output⟩
  have actual (u v : V) (hu : u∈R) (hv : v∈B) : D.eval (oneEach u v) = G u v := by
    have init : zeros Z (oneEach u v) := by
      intro i hi
      refine ⟨?_,?_⟩
      · simpa only [PEqualNP.Outside.L_meta_25875.CircuitAnalysis.BinarySupport.oneEach_length] using below i hi
      · rw [PEqualNP.Outside.L_meta_25875.CircuitAnalysis.BinarySupport.oneEach_getD]
        simp [left i hi u hu,right i hi v hv]
    have e := congrArg (fun (v : List Bool) => v.getD C.output false) (runFlood C.gates _ Z init)
    have len : (oneEach u v).length=128 := PEqualNP.Outside.L_meta_25875.CircuitAnalysis.BinarySupport.oneEach_length u v
    rw [len] at e
    exact e.trans (reps u v)
  have obs (u v:V) (hu:u∈R) (hv:v∈B) : D.eval ((List.ofFn (fun a:V => decide (a=u))) ++
      List.ofFn (fun a:V => decide (a=v))) = G u v := actual u v hu hv
  have lb := PEqualNP.Outside.L_meta_25875 6 0 0 (fun _ => false) (fun _ => false)
    R B D (by decide) (by change 5+(64-B.card)+0 ≤ 8; omega) (by change 5+(64-R.card)+0 ≤ 8; omega)
  have hh := lb (by
    intro u hu
    have E : B.filter (fun v => D.eval ((List.ofFn (fun a:V => decide (a=u))) ++
        List.ofFn (fun a:V => decide (a=v))) ≠ G u v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; intro v hv; exact not_not_intro (obs u v hu hv)
    simpa [G,bits] using (show (B.filter (fun v => D.eval ((List.ofFn (fun a:V => decide (a=u))) ++
        List.ofFn (fun a:V => decide (a=v))) ≠ G u v)).card ≤ 0 by rw [E]; decide)) (by
    intro v hv
    have E : R.filter (fun u => D.eval ((List.ofFn (fun a:V => decide (a=u))) ++
        List.ofFn (fun a:V => decide (a=v))) ≠ G u v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; intro u hu; exact not_not_intro (obs u v hu hv)
    simpa [G,bits] using (show (R.filter (fun u => D.eval ((List.ofFn (fun a:V => decide (a=u))) ++
        List.ofFn (fun a:V => decide (a=v))) ≠ G u v)).card ≤ 0 by rw [E]; decide)) (by
    intro g hg
    exact arities _ _ C.gates (fun g hg => (ok g hg).2) _ hg)
  exact hh
end RobustPins
