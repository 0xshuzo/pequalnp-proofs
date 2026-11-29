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


def lamp (v w : V) : Bool := decide (w=v)

theorem outsideBit {v : V} {q : LinEq V}
    (h : codeBit (fun _ : V => false) q = codeBit (lamp v) q) : v ∉ q.1 := by
  intro mem
  have eq := bitEq.mp h
  have lit : q.1.filter (fun w => lamp v w = true) = {v} := by
    ext w
    by_cases e : w=v
    · subst w
      simp [lamp,mem]
    · simp [lamp,e]
  rcases q with ⟨S,b⟩
  change S.filter (fun w => lamp v w = true) = {v} at lit
  change (Odd (S.filter (fun _ => false = true)).card ↔ b=true) ↔
    (Odd (S.filter (fun w => lamp v w = true)).card ↔ b=true) at eq
  rw [lit] at eq
  cases b <;> simp at eq

theorem supports {q r : LinEq V} {base : V → Bool} (qb : LinEqSat base q)
    (rb : LinEqSat base r) {i j : V} (ne : i ≠ j)
    (fixed : ∀ x, LinEqSat x q → LinEqSat x r → x i = base i ∧ x j = base j) :
    q.1 ⊆ {i,j} ∧ r.1 ⊆ {i,j} := by
  have outside (v : V) (hi : v ≠ i) (hj : v ≠ j) : v ∉ q.1 ∧ v ∉ r.1 := by
    have z := twoRigid qb rb ne fixed (a:=fun _ => false) (b:=lamp v)
      (by simp [lamp,Ne.symm hi]) (by simp [lamp,Ne.symm hj])
    exact ⟨outsideBit (congrArg Prod.fst z),outsideBit (congrArg Prod.snd z)⟩
  constructor
  · intro v hv
    by_contra e
    have h : v ≠ i ∧ v ≠ j := by simpa using e
    exact (outside v h.1 h.2).1 hv
  · intro v hv
    by_contra e
    have h : v ≠ i ∧ v ≠ j := by simpa using e
    exact (outside v h.1 h.2).2 hv

abbrev Grid := Fin 4 × Fin 3
def triple (i : Fin 4) (w : Bool × Bool × Bool) (v : Grid) : Bool :=
  if v=(i,0) then w.1 else if v=(i,1) then w.2.1 else if v=(i,2) then w.2.2 else false

theorem rowPossible (p : Fin 4) (q r : LinEq Grid) (base : Grid → Bool)
    (qb : LinEqSat base q) (rb : LinEqSat base r) :
    ∃ x, LinEqSat x q ∧ LinEqSat x r ∧ ∃ j : Fin 3, x (p,j) = true := by
  by_contra! neg
  have fixed (j : Fin 3) (x : Grid → Bool) (xq : LinEqSat x q) (xr : LinEqSat x r) :
      x (p,j) = base (p,j) := by
    have h := neg x xq xr j
    have b := neg base qb rb j
    cases a : x (p,j) <;> cases z : base (p,j) <;> simp_all
  have inj : Function.Injective (fun w : Bool × Bool × Bool => sigs q r (triple p w)) := by
    intro a b eq
    have e0 := determined qb rb (fixed 0) eq
    have e1 := determined qb rb (fixed 1) eq
    have e2 := determined qb rb (fixed 2) eq
    apply Prod.ext
    · simpa [triple] using e0
    · apply Prod.ext
      · simpa [triple] using e1
      · simpa [triple] using e2
  have small : (8:Nat) ≤ 4 := by
    simpa [Key] using Fintype.card_le_of_injective _ inj
  omega

theorem collisionSupports (q r : LinEq Grid) (base : Grid → Bool)
    (qb : LinEqSat base q) (rb : LinEqSat base r)
    {i j : Fin 4} (h : Fin 3) (ne : i ≠ j)
    (blocked : ∀ x, LinEqSat x q → LinEqSat x r →
      ¬ClauseSat x {(((i,h):Grid),false),(((j,h):Grid),false)}) :
    q.1 ⊆ {((i,h):Grid),(j,h)} ∧ r.1 ⊆ {((i,h):Grid),(j,h)} := by
  have cell (x : Grid → Bool) (xq : LinEqSat x q) (xr : LinEqSat x r) :
      x (i,h)=true ∧ x (j,h)=true := by
    constructor
    · cases e : x (i,h)
      · exact False.elim (blocked x xq xr ⟨((i,h),false),by simp,e⟩)
      · rfl
    · cases e : x (j,h)
      · exact False.elim (blocked x xq xr ⟨((j,h),false),by simp,e⟩)
      · rfl
  apply supports qb rb (fun e => ne (congrArg Prod.fst e))
  intro x xq xr
  have a:=cell x xq xr
  have b:=cell base qb rb
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

end PEqualNP.Outside.TwoUnitFiber
