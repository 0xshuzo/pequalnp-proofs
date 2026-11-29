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
          simp_all [edit,step,GateOp.eval,show ∀ i ∈ Z,w.getD i false = false from fun i hi => (h i hi).2]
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
  | nil => decide
  | cons a ls =>
    cases ls with
    | nil => decide
    | cons b ls =>
      cases ls with
      | nil =>
        all_goals by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z <;> simp [edit,ha,hb]
      | cons c ls => simp at h

def untouched (Z : Finset Nat) (g : Gate) := (edit Z g).inputs.length == 2
theorem cleanCount (R B : Finset V) (Z : Finset Nat)
    (hr : 61 ≤ R.card) (hb : 61 ≤ B.card)
    (below : ∀ i ∈ Z, i < 128)
    (left : ∀ i ∈ Z, ∀ u ∈ R, i ≠ u.val)
    (right : ∀ i ∈ Z, ∀ v ∈ B, i ≠ 64+v.val)
    (C : Circuit) (ok : FanInTwo C) (reps : Represents G C) :
    11*(R.card+B.card) ≤ 10*(C.gates.countP (untouched Z)) + 34 := by
  let D := transformed Z C
  have actual (u v : V) (hu : u∈R) (hv : v∈B) : D.eval (oneEach u v) = G u v := by
    have init : zeros Z (oneEach u v) := by
      intro i hi
      refine ⟨?_,?_⟩
      · simpa only [PEqualNP.Outside.L_meta_25875.CircuitAnalysis.BinarySupport.oneEach_length] using below i hi
      · rw [PEqualNP.Outside.L_meta_25875.CircuitAnalysis.BinarySupport.oneEach_getD]
        simp [left i hi u hu,right i hi v hv]
    have e := congrArg (fun (v : List Bool) => v.getD C.output false) (run Z C.gates _ init)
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
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact arity Z _ (ok _ hx).2)
  simpa [D,transformed,untouched,List.countP_map,Function.comp_def] using hh
end RobustPins
