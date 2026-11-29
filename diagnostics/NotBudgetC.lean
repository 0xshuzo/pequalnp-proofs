import PEqualNP.Outside.L_meta_25875

namespace TrueArity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def trim (g : Gate) : Gate := match g.op with
  | .not => ⟨.not,g.inputs.take 1⟩
  | _ => g
def isNot (g : Gate) : Bool := match g.op with | .not => true | _ => false
def fix (C : Circuit) : Circuit := ⟨C.gates.map trim,C.output⟩
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]
theorem eval_trim (w : List Bool) (g : Gate) : step w (trim g) = step w g := by
  obtain ⟨op,ins⟩ := g
  cases op <;> try rfl
  cases ins <;> rfl
theorem eval_map (L : List Gate) (w : List Bool) : (L.map trim).foldl step w = L.foldl step w := by
  induction L generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.foldl_cons,eval_trim,ih]
theorem eval_fix (C : Circuit) (w : List Bool) : (fix C).eval w = C.eval w := by
  change ((C.gates.map trim).foldl step w).getD C.output false = _
  rw [eval_map]; rfl
theorem arity (C : Circuit) (ok : FanInTwo C) : ∀ g ∈ (fix C).gates,g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  have h := (ok t ht).2
  obtain ⟨op,ins⟩ := t
  cases op <;> try exact h
  cases ins <;> simp [trim]
def two (g : Gate) := g.inputs.length == 2
theorem count (L : List Gate) : (L.map trim).countP two + L.countP isNot ≤ L.length := by
  induction L with
  | nil => decide
  | cons g gs ih =>
    have dis : isNot g = true → two (trim g) = false := by
      obtain ⟨op,ins⟩ := g
      cases op <;> cases ins <;> simp [isNot,trim,two]
    simp only [List.map_cons,List.countP_cons,List.length_cons]
    cases hn : isNot g <;> cases ht : two (trim g) <;> simp_all
    all_goals omega
abbrev V := Fin 64
def bits (v : V) := (Finset.univ : Finset (Fin 6)).filter (fun i => v.val.testBit i.val)
def G (u v : V) := ((bits u ∩ bits v).card % 2 == 1)
theorem price (C : Circuit) (ok : FanInTwo C) (reps : Represents G C) :
    138 + C.gates.countP isNot ≤ C.size := by
  let D := fix C
  have actual (u v : V) : D.eval (oneEach u v) = G u v :=
    (eval_fix C _).trans (reps u v)
  have obs (u v:V) : D.eval ((List.ofFn (fun a:V => decide (a = u))) ++
      List.ofFn (fun b:V => decide (b = v))) = G u v := actual u v
  have lower := PEqualNP.Outside.L_meta_25875 6 0 0 (fun _ => false) (fun _ => false)
    Finset.univ Finset.univ D (by decide) (by decide) (by decide)
  have b : 11*(64+64) ≤ 10*(D.gates.countP two)+34 := by
    apply lower
    · intro u _
      apply Nat.le_of_eq
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx ne
      apply ne
      change D.eval (oneEach u x) = ((G u x != false) != false)
      rw [actual]; cases G u x <;> decide
    · intro v _
      apply Nat.le_of_eq
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx ne
      apply ne
      change D.eval (oneEach x v) = ((G x v != false) != false)
      rw [actual]; cases G x v <;> decide
    · exact arity C ok
  have total := count C.gates
  change 11*(64+64) ≤ 10*((C.gates.map trim).countP two)+34 at b
  change 138+C.gates.countP isNot ≤ C.gates.length
  omega
end TrueArity
