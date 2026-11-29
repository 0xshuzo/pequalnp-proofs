import PEqualNP.Defs

namespace PEqualNP.Outside.TwoUnitFiber
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def par (a : V → Bool) (f : Finset V) : Prop := Odd (f.filter (fun v => a v = true)).card

theorem card_sd (s t : Finset V) : (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 : s ∪ t = (symmDiff s t) ∪ (s ∩ t) := by
    ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
  have h3 : Disjoint (symmDiff s t) (s ∩ t) := by
    rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_symmDiff, Finset.mem_inter]; tauto
  rw [h2, Finset.card_union_of_disjoint h3] at h1; omega

def add (a b : V → Bool) (v : V) := xor (a v) (b v)

theorem par_add (a b : V → Bool) (f : Finset V) :
    par (add a b) f ↔ ¬(par a f ↔ par b f) := by
  unfold par
  have hf : f.filter (fun v => add a b v = true) =
      symmDiff (f.filter (fun v => a v = true)) (f.filter (fun v => b v = true)) := by
    ext x
    cases ha : a x <;> cases hb : b x <;>
      simp [Finset.mem_filter, Finset.mem_symmDiff, add, ha, hb]
  rw [hf]
  have := card_sd (f.filter (fun v => a v = true)) (f.filter (fun v => b v = true))
  simp only [Nat.odd_iff] at *
  omega

def twist (a b x : V → Bool) := add (add a b) x

theorem eq_twist (a b x : V → Bool) (q : LinEq V) :
    LinEqSat (twist a b x) q ↔ ((LinEqSat a q ↔ LinEqSat b q) ↔ LinEqSat x q) := by
  change (par (add (add a b) x) q.1 ↔ q.2 = true) ↔
    (((par a q.1 ↔ q.2 = true) ↔ (par b q.1 ↔ q.2 = true)) ↔ (par x q.1 ↔ q.2 = true))
  rw [par_add, par_add]
  tauto


abbrev Key := Bool × Bool
noncomputable def codeBit (a : V → Bool) (q : LinEq V) : Bool := by
  classical exact decide (LinEqSat a q)
noncomputable def sigs (q r : LinEq V) (a : V → Bool) : Key := (codeBit a q, codeBit a r)
theorem bitEq {a b : V → Bool} {q : LinEq V} :
    codeBit a q = codeBit b q ↔ (LinEqSat a q ↔ LinEqSat b q) := by
  classical
  simp [codeBit]

/-- Coordinates fixed on one nonempty fiber are determined by the two-bit signature
on every fiber. The transfer uses the actual semantics of linear equations. -/
theorem determined {q r : LinEq V} {base : V → Bool} (qb : LinEqSat base q)
    (rb : LinEqSat base r) {v : V}
    (rigid : ∀ x, LinEqSat x q → LinEqSat x r → x v = base v)
    {a b : V → Bool} (same : sigs q r a = sigs q r b) : a v = b v := by
  have qa := bitEq.mp (show codeBit a q = codeBit b q from congrArg Prod.fst same)
  have ra := bitEq.mp (show codeBit a r = codeBit b r from congrArg Prod.snd same)
  have eq := rigid (twist a b base) ((eq_twist a b base q).2 (by tauto))
    ((eq_twist a b base r).2 (by tauto))
  change xor (xor (a v) (b v)) (base v) = base v at eq
  cases ha : a v <;> cases hb : b v <;> cases hc : base v <;> simp_all

/-- Saturation of a two-bit output leaves no information about any other input. -/
theorem saturated {X : Type} (input out : X → Key) (repr : Key → X)
    (section_ : ∀ y, input (repr y) = y)
    (decodes : ∀ a b, out a = out b → input a = input b)
    {a b : X} (same : input a = input b) : out a = out b := by
  let f : Key → Key := fun y => out (repr y)
  have inj : Function.Injective f := by
    intro x y eq
    simpa only [section_] using decodes (repr x) (repr y) eq
  have onto : Function.Surjective f := Finite.surjective_of_injective inj
  obtain ⟨x,hx⟩ := onto (out a)
  obtain ⟨y,hy⟩ := onto (out b)
  have ea : x = input a := by simpa only [section_] using decodes (repr x) a hx
  have eb : y = input b := by simpa only [section_] using decodes (repr y) b hy
  exact hx.symm.trans ((congrArg f (ea.trans (same.trans eb.symm))).trans hy)

def dots (i j : V) (xy : Key) (v : V) : Bool :=
  if v = i then xy.1 else if v = j then xy.2 else false

theorem twoRigid {q r : LinEq V} {base : V → Bool} (qb : LinEqSat base q)
    (rb : LinEqSat base r) {i j : V} (ne : i ≠ j)
    (fixed : ∀ x, LinEqSat x q → LinEqSat x r → x i = base i ∧ x j = base j)
    {a b : V → Bool} (hi : a i = b i) (hj : a j = b j) : sigs q r a = sigs q r b := by
  apply saturated (fun x : V → Bool => (x i,x j)) (sigs q r) (dots i j)
  · intro y
    simp [dots,Ne.symm ne]
  · intro a b eq
    exact Prod.ext (determined qb rb (fun x s t => (fixed x s t).1) eq)
      (determined qb rb (fun x s t => (fixed x s t).2) eq)
  · exact Prod.ext hi hj

end PEqualNP.Outside.TwoUnitFiber
