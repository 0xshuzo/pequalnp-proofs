import PEqualNP.Defs
namespace PEqualNP.Outside.Shared9743
variable {R C J W : Type*}
def hood (K : R→C→Prop) (s : Set R) : Set C := { c | ∃r∈s,K r c }
def raw (om : Set R) (col : Set C) (X : Set R) (Y : Set C) : Prop :=
  (∃r∈X,r∉om) ∨ ∃c∈Y,c∈col
def usable (K : R→C→Prop) (om : Set R) (col : Set C) : Prop := hood K om ⊆ col

/-- Largest permitted omission for a specified collection of consumers and column literals. -/
def allow (K : J→R→C→Prop) (T : Set J) (D : Set C) : Set R :=
  {r | ∀j∈T,∀c,K j r c → c∈D}
def needed (K : J→R→C→Prop) (T : Set J) (A : Set R) : Set C :=
  {c | ∃j∈T,∃r∈A,K j r c}
theorem incidence (K : J→R→C→Prop) (T : Set J) (A : Set R) (D : Set C) :
    needed K T A⊆D ↔ A⊆allow K T D := by
  constructor
  · intro h r hr j hj c k
    exact h ⟨j,hj,r,hr,k⟩
  · rintro h c ⟨j,hj,r,hr,k⟩
    exact h hr j hj c k

theorem normalized (K : J→R→C→Prop) (T : Set J) (orig : Set R) (D : Set C)
    (accepted : ∀j∈T,usable (K j) orig D) :
    let A := allow K T D
    let B := needed K T A
    orig⊆A ∧ B⊆D ∧ A=allow K T B ∧
      (∀j∈T,usable (K j) A B) ∧ (∀ X Y,raw A B X Y → raw orig D X Y) := by
  let A := allow K T D
  let B := needed K T A
  have a : orig⊆A := by
    intro r hr j hj c k
    exact accepted j hj ⟨r,hr,k⟩
  have b : B⊆D := (incidence K T A D).mpr (fun _ x => x)
  have fixed : A=allow K T B := by
    apply Set.Subset.antisymm
    · exact (incidence K T A B).mp (fun _ x => x)
    · intro r hr j hj c k
      exact b (hr j hj c k)
  refine ⟨a,b,fixed,?_,?_⟩
  · intro j hj c h
    obtain ⟨r,hr,k⟩ := h
    exact ⟨j,hj,r,hr,k⟩
  · rintro X Y (⟨r,rx,no⟩|⟨c,cy,yes⟩)
    · exact Or.inl ⟨r,rx,fun p => no (a p)⟩
    · exact Or.inr ⟨c,cy,b yes⟩

/-- A concrete obstruction with three demands although each pair can share a clause. -/
def which (x : Fin 3) : Bool := decide (x=0)
def prot (j : Bool) (x : Fin 3) : Bool := j && decide (x=1)
def incident (x : Fin 3) : Bool := decide (x<2)
def legalGroup (l : List (Fin 3)) : Bool :=
  l.all fun a => l.all fun b => l.all fun c => !(prot (which a) b) || incident c
theorem ternaryWitness :
    legalGroup [0,1] = true ∧ legalGroup [0,2]=true ∧ legalGroup [1,2]=true ∧
      legalGroup [0,1,2]=false := by decide +kernel
end PEqualNP.Outside.Shared9743
