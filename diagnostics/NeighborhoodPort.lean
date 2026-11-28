import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.NeighborhoodPort
variable {V C : Type} [DecidableEq V]

def port (x : V → Bool) (p : V × V) := x p.1 || x p.2
def touches (P : List (V × V)) (v w : V) : Prop := (v,w)∈P ∨ (w,v)∈P
instance (P : List (V × V)) (v w : V) : Decidable (touches P v w) :=
  inferInstanceAs (Decidable (_ ∨ _))
def low (P : List (V × V)) (v w : V) := decide (w ≠ v ∧ touches P v w)
def high (P : List (V × V)) (v w : V) := if w=v then true else low P v w

theorem fixedPorts (P : List (V × V)) (v : V)
    (distinct : ∀ p∈P,p.1 ≠ p.2) (p : V × V) (hp : p∈P) :
    port (low P v) p = port (high P v) p := by
  obtain ⟨a,b⟩ := p
  have ne : a ≠ b := distinct (a,b) hp
  by_cases ha : a=v
  · subst a
    have hb : b ≠ v := Ne.symm ne
    have h : low P v b=true := decide_eq_true ⟨hb,Or.inl hp⟩
    simp [port,high,h,hb]
  · by_cases hb : b=v
    · subst b
      have h : low P v a=true := decide_eq_true ⟨ha,Or.inr hp⟩
      simp [port,high,h,ha]
    · simp [port,high,ha,hb]

/-- The decoder may share its input pairs, perform arbitrary signed computation,
and use arbitrary extra signals independent of this one varying raw input. -/
theorem necessary (P : List (V × V)) (v : V) (near : C → List V)
    (distinct : ∀ p∈P,p.1 ≠ p.2)
    (determined : ∀ x y : V → Bool, (∀ i,i ≠ v → x i=y i) →
      (∀ p∈P, port x p=port y p) → ∀ c, (near c).any x=(near c).any y)
    (c : C) (incident : v∈near c) :
    ∃ w∈near c, w ≠ v ∧ touches P v w := by
  have stay : ∀ i, i ≠ v → low P v i=high P v i := by intro i diff; simp [high,diff]
  have same := determined (low P v) (high P v) stay (fixedPorts P v distinct) c
  have hits : (near c).any (high P v)=true :=
    List.any_eq_true.mpr ⟨v,incident,by simp [high]⟩
  obtain ⟨w,member,on⟩ := List.any_eq_true.mp (same.trans hits)
  exact ⟨w,member,of_decide_eq_true on⟩

def liftRead (P : List (V × V)) (hidden : V → Bool) (x : V → Bool) (v : V) :=
  if hidden v then P.all (fun p => !(decide (p.1=v ∨ p.2=v)) || port x p) else x v

theorem lift_on (P : List (V × V)) (h : V → Bool) (x : V → Bool) (v : V) (on : x v=true) :
    liftRead P h x v=true := by
  cases hv : h v with
  | false => simpa [liftRead,hv] using on
  | true =>
    simp only [liftRead,hv,if_true,List.all_eq_true]
    intro p hp
    by_cases a : p.1=v
    · simp [port,a,on]
    · by_cases b : p.2=v
      · simp [port,b,on]
      · simp [a,b]

theorem lift_witness (P : List (V × V)) (h : V → Bool) (x : V → Bool) (N : V → Prop) (v : V)
    (neighbor : N v) (lifted : liftRead P h x v=true)
    (cover : h v=true → ∃ w, N w ∧ touches P v w) : ∃ w,N w ∧ x w=true := by
  cases hv : x v with
  | true => exact ⟨v,neighbor,hv⟩
  | false =>
    have hidden : h v=true := by cases hh : h v <;> simp_all [liftRead]
    have allP : ∀ p∈P, (!(decide (p.1=v ∨ p.2=v)) || port x p)=true := by
      simpa [liftRead,hidden,List.all_eq_true] using lifted
    obtain ⟨w,near,edge⟩ := cover hidden
    refine ⟨w,near,?_⟩
    rcases edge with e|e
    · simpa [port,hv] using allP (v,w) e
    · simpa [port,hv] using allP (w,v) e

end PEqualNP.Outside.L_meta_9815.NeighborhoodPort
