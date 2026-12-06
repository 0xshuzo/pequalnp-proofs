import PEqualNP.Defs

namespace MatchingCylinders

variable {Ω : Type*} [Fintype Ω]
noncomputable def mass (c : Ω → ZMod 2) (P : Ω → Prop) : ZMod 2 := by
  classical
  exact ∑ s, if P s then c s else 0

theorem split (c : Ω → ZMod 2) (P : Ω → Prop) (f : Ω → Option Bool) :
    mass c P = mass c (fun s => P s ∧ f s=none) +
      mass c (fun s => P s ∧ f s=some false) + mass c (fun s => P s ∧ f s=some true) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : P s
  · cases v : f s with
    | none => simp [h,v]
    | some b => cases b <;> simp [h,v]
  · simp [h]

theorem massEmpty (c : Ω → ZMod 2) (P : Ω → Prop) (h : ∀ s, ¬ P s) : mass c P=0 := by
  classical
  simp [mass,h]

/-- An odd linear combination of injections cannot place three distinguished
    pigeons in two allowed columns even at the level of its pair marginals. -/
theorem threeIntoTwo (c : Ω → ZMod 2) (f : Ω → Fin 3 → Option Bool)
    (odd : mass c (fun _ => True)=1)
    (collision : ∀ s i j b, i≠j → f s i=some b → f s j≠some b)
    (oneBad : ∀ i, mass c (fun s => f s i=none)=0)
    (pairBad : ∀ i j b, i≠j → mass c (fun s => f s i=some b ∧ f s j=none)=0) : False := by
  let L := fun i : Fin 3 => mass c (fun s => f s i=some false)
  let R := fun i : Fin 3 => mass c (fun s => f s i=some true)
  have row (i : Fin 3) : 1=L i+R i := by
    have h := split c (fun _ => True) (fun s => f s i)
    simpa only [true_and,odd,oneBad,zero_add,L,R] using h
  have equal (i j : Fin 3) (hij : i≠j) : L i=R j := by
    have noSame (a b : Fin 3) (u : Bool) (neq : a≠b) :
        mass c (fun s => f s a=some u ∧ f s b=some u)=0 :=
      massEmpty _ _ (fun s ⟨h1,h2⟩ => collision s a b u neq h1 h2)
    have l := split c (fun s => f s i=some false) (fun s => f s j)
    rw [pairBad i j false hij,noSame i j false hij,zero_add,zero_add] at l
    have r := split c (fun s => f s j=some true) (fun s => f s i)
    rw [pairBad j i true hij.symm,noSame j i true hij.symm,zero_add,add_zero] at r
    calc
      L i = mass c (fun s => f s i=some false ∧ f s j=some true) := l
      _ = mass c (fun s => f s j=some true ∧ f s i=some false) := by
        congr 1; funext s; exact propext and_comm
      _ = R j := r.symm
  have same : L 0=R 0 :=
    (equal 0 1 (by decide)).trans ((equal 2 1 (by decide)).symm.trans (equal 2 0 (by decide)))
  have h := row 0
  rw [←same,←two_mul,show (2 : ZMod 2)=0 by decide,zero_mul] at h
  exact one_ne_zero h

end MatchingCylinders
