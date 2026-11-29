import PEqualNP.Defs

open PEqualNP.ProofComplexity
namespace PEqualNP.Outside.L_pcx_119.DualClause

variable {V : Type} [Fintype V]
abbrev Pt (V : Type) := V → Bool

def Fits (need paid : Pt V → Prop) (D : LinClause V) : Prop :=
  (∀ x, need x → ¬LinClauseSat x D) ∧
  (∀ x, ¬LinClauseSat x D → paid x) ∧ ∃ x,LinClauseSat x D

def Sep (need : Pt V → Prop) (x : Pt V) : Prop :=
  ∃ e : LinEq V, LinEqSat x e ∧ ∀ y,need y → ¬LinEqSat y e

theorem clause_iff (need paid : Pt V → Prop) :
    (∃ D : LinClause V, Fits need paid D) ↔
    (∃ x, Sep need x) ∧ (∀ x, ¬paid x → Sep need x) := by
  classical
  constructor
  · rintro ⟨D,small,large,z,hz⟩
    have yes (x : Pt V) (good : LinClauseSat x D) : Sep need x := by
      obtain ⟨e,he,ex⟩ := good
      exact ⟨e,ex,fun y hy ey => small y hy ⟨e,he,ey⟩⟩
    exact ⟨⟨z,yes z hz⟩,fun x hx => yes x (by by_contra no; exact hx (large x no))⟩
  · rintro ⟨⟨z,ez⟩,avoid⟩
    let D : LinClause V := Finset.univ.filter (fun e => ∀ y, need y → ¬LinEqSat y e)
    have corr (x : Pt V) : LinClauseSat x D ↔ Sep need x := by
      constructor
      · rintro ⟨e,he,hx⟩
        exact ⟨e,hx,(Finset.mem_filter.mp he).2⟩
      · rintro ⟨e,hx,ey⟩
        exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ey⟩,hx⟩
    refine ⟨D,?_,?_,z,(corr z).2 ez⟩
    · rintro x hx sat
      obtain ⟨e,sx,away⟩ := (corr x).1 sat
      exact away x hx sx
    · intro x no
      by_contra bad
      exact no ((corr x).2 (avoid x bad))

/-- Force every point that has neither an earlier supplier nor a compatible
exterior raw supplier into this last line. The result tests all root choices. -/
theorem terminal_dual {F : Type} (prior site paid : Pt V → Prop)
    (rawRoot : F → Pt V → Prop) (f : F) :
    (∃ D : LinClause V,
      Fits (fun x => site x ∨ (¬prior x ∧ ¬rawRoot f x)) paid D) ↔
    let ok := fun (e : LinEq V) =>
      (∀ x, site x → ¬LinEqSat x e) ∧
      (∀ x, LinEqSat x e → prior x ∨ rawRoot f x)
    (∃ x e, LinEqSat x e ∧ ok e) ∧
      (∀ x, ¬paid x → ∃ e, LinEqSat x e ∧ ok e) := by
  classical
  rw [clause_iff]
  have sep (x : Pt V) : Sep (fun y => site y ∨ (¬prior y ∧ ¬rawRoot f y)) x ↔
      ∃ e, LinEqSat x e ∧ (∀ y,site y → ¬LinEqSat y e) ∧
          ∀ y,LinEqSat y e → prior y ∨ rawRoot f y := by
    constructor
    · rintro ⟨e,he,a⟩
      refine ⟨e,he,fun y hy => a y (Or.inl hy),?_⟩
      intro y sy
      by_cases p : prior y
      · exact Or.inl p
      · exact Or.inr (by by_contra n; exact a y (Or.inr ⟨p,n⟩) sy)
    · rintro ⟨e,he,a,b⟩
      refine ⟨e,he,?_⟩
      rintro y (sy|⟨np,nr⟩) sat
      · exact a y sy sat
      · exact (b y sat).elim np nr
  simp only [sep]

end PEqualNP.Outside.L_pcx_119.DualClause
