import PEqualNP.Defs

namespace FanoFallingRail
variable {X : Type*} [Preorder X]
def RailMono (read : X → Prop → Prop) :=
  ∀ {x y : X} {u v : Prop}, x ≤ y → (u → v) → read x u → read y v

/-- A path from a rejected input to an accepted, unmasked input forces the
internal pivot to change from false to true, even with arbitrary fan-out. -/
theorem crosses (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read)
    (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    {x y : X} (xy : x ≤ y) (reject : ¬target x)
    (accept : target y) (clear : ¬outer y) : ¬tap x ∧ tap y := by
  classical
  have rx : read x (¬tap x) := by
    by_contra n
    exact reject ((works x).2 (Or.inr n))
  have ny : ¬read y (¬tap y) := ((works y).1 accept).resolve_left clear
  constructor
  · intro tx
    exact ny (mono xy (fun h => False.elim (h tx)) rx)
  · by_contra ty
    exact ny (mono xy (fun _ => ty) rx)

/-- Wherever every negative input has an unmasked positive extension,
the original positive tap replaces the whole doubly negated arm. -/
theorem bypass (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    (bottom : X) (bot : ∀ x, bottom ≤ x) (zero : ¬target bottom)
    (escape : ∀ x, ¬target x → ∃ y, x ≤ y ∧ target y ∧ ¬outer y) :
    ∀ x, target x ↔ outer x ∨ tap x := by
  classical
  intro x
  constructor
  · intro on
    by_cases hx : outer x
    · exact Or.inl hx
    · exact Or.inr (crosses target outer tap read mono works (bot x) zero on hx).2
  · rintro (paid | tx)
    · exact (works x).2 (Or.inl paid)
    · by_contra off
      obtain ⟨y,xy,positive,clear⟩ := escape x off
      exact (crosses target outer tap read mono works xy off positive clear).1 tx

theorem unmasked (target tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ ¬read x (¬tap x))
    (lo hi : X) (bot : ∀ x, lo ≤ x) (top : ∀ x, x ≤ hi)
    (zero : ¬target lo) (one : target hi) : ∀ x, target x ↔ tap x := by
  have w : ∀ x, target x ↔ False ∨ ¬read x (¬tap x) := by simpa using works
  have b := bypass target (fun _ => False) tap read mono w lo bot zero
    (fun x _ => ⟨hi,top x,one,id⟩)
  simpa using b
end FanoFallingRail
namespace FanoMask
abbrev V := Fin 14
abbrev X := V → Bool
abbrev J := Fin 7
def rhs (k : J) : V := ([7,9,8,12,13,10,11] : List V).getD k.val 0
def lhs (k : J) : V := ⟨k.val,by omega⟩
def mark (k : J) (v : V) := decide (v=lhs k ∨ v=rhs k)
def lift (x : X) (k : J) : X := fun v => x v || mark k v
def outer {m : Nat} (a b : Fin m → V) (x : X) := ∃ t, x (a t)=true ∧ x (b t)=true

theorem disjoint : ∀ (v : V) (j k : J), mark j v=true → mark k v=true → j=k := by decide +kernel

theorem comparable (x : X) (k : J) : x ≤ lift x k := by
  intro v
  exact Bool.le_iff_imp.mpr (fun h => by simp [lift,h])

theorem uncovered {m : Nat} (small : m<7) (a b : Fin m → V) (x : X)
    (negative : ¬outer a b x) : ∃ k : J, ¬outer a b (lift x k) := by
  classical
  by_contra h
  have allK : ∀ k : J, ∃ t : Fin m, lift x k (a t)=true ∧ lift x k (b t)=true := by
    intro k
    by_contra none
    exact h ⟨k,none⟩
  choose pay use using allK
  have inside {v : V} {j k : J} (off : x v=false) (p : lift x j v=true)
      (q : lift x k v=true) : j=k :=
    disjoint v j k (by simpa [lift,off] using p) (by simpa [lift,off] using q)
  have inj : Function.Injective pay := by
    intro j k eqn
    obtain ⟨u,w⟩ := use j
    rw [eqn] at u w
    by_cases ha : x (a (pay k))=true
    · have hb : x (b (pay k))=false := by
        cases z : x (b (pay k))
        · rfl
        · exact False.elim (negative ⟨pay k,ha,z⟩)
      exact inside hb w (use k).2
    · have off : x (a (pay k))=false := by cases z : x (a (pay k)) <;> simp_all
      exact inside off u (use k).1
  have bound := Fintype.card_le_of_injective pay inj
  simp at bound
  omega
def edges : List (V × V) := [(0,7),(0,8),(0,10),(1,7),(1,9),(1,13),(2,8),(2,12),(2,13),(3,7),(3,11),(3,12),(4,10),(4,11),(4,13),(5,9),(5,10),(5,12),(6,8),(6,9),(6,11)]
def f (x : X) := edges.any (fun e => x e.1 && x e.2)
theorem perfect : ∀ k : J, (lhs k,rhs k) ∈ edges := by decide +kernel
theorem onLift (x : X) (k : J) : f (lift x k)=true := by
  apply List.any_eq_true.mpr
  refine ⟨(lhs k,rhs k),perfect k,?_⟩
  simp [lift,mark]

theorem exterior {m : Nat} (small : m < 7) (a b : Fin m → V) (tap : X → Prop)
    (read : X → Prop → Prop) (inc : FanoFallingRail.RailMono read)
    (works : ∀ x, f x=true ↔ outer a b x ∨ ¬read x (¬tap x)) :
    ∀ x, f x=true ↔ outer a b x ∨ tap x := by
  classical
  apply FanoFallingRail.bypass _ _ _ _ inc works (fun _ => false)
    (fun x i => Bool.false_le _) (by decide)
  intro x nf
  have oldOff : ¬outer a b x := fun h => nf ((works x).2 (Or.inl h))
  obtain ⟨k,clear⟩ := uncovered small a b x oldOff
  exact ⟨lift x k,comparable x k,onLift x k,clear⟩
end FanoMask
