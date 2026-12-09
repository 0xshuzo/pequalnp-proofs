import Mathlib
namespace MatchingRectangleFloor.Radial
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Lower incidence sums of a function on the t-subsets. -/
def VanishesDown (t : ℕ) (f : Finset V → ℚ) : Prop :=
  ∀ Z : Finset V, Z.card+1=t → (∑ y∈univ \ Z, f (insert y Z))=0

def RadialAt (t : ℕ) (A : Finset V) (f : Finset V → ℚ) : Prop :=
  ∀ S T : Finset V, S.card=t → T.card=t → (S∩A).card=(T∩A).card → f S=f T

/-- An invariant harmonic kernel column is determined by its single diagonal entry. -/
theorem null_of_diag {t : ℕ} (A : Finset V) (ha : A.card=t) (f : Finset V → ℚ)
    (rad : RadialAt t A f) (down : VanishesDown t f) (diag : f A=0) :
    ∀ S : Finset V, S.card=t → f S=0 := by
  classical
  suffices H : ∀ n (S : Finset V),S.card=t → t-(S∩A).card=n → f S=0 by
    intro S hS
    exact H _ S hS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hs measure
    by_cases contained : S⊆A
    · have eq := eq_of_subset_of_card_le contained (by omega)
      simpa [eq] using diag
    · obtain ⟨x,hx,out⟩ := Finset.not_subset.mp contained
      let Z := S.erase x
      let D := univ \ Z
      have ne : x∉Z := by simp [Z]
      have cz : Z.card+1=t := by dsimp [Z];rw [card_erase_of_mem hx];have := card_pos.mpr ⟨x,hx⟩; omega
      have iz : Z∩A=S∩A := by
        ext y
        by_cases hy : y=x
        · subst y;simp [Z,out]
        · simp [Z,hy]
      have val (y : V) (hy : y∈D) : f (insert y Z) = if y∈A then 0 else f S := by
        have zn : y∉Z := (mem_sdiff.mp hy).2
        have id : (insert y Z).card=t := by rw [card_insert_of_notMem zn];exact cz
        split
        next inside =>
          have il : insert y Z ∩ A = insert y (Z∩A) := by ext i;simp [inside,or_and_right,and_comm]
          have ni : y∉Z∩A := fun e => zn (mem_inter.mp e).1
          have smaller : t-((insert y Z)∩A).card < n := by
            rw [il,card_insert_of_notMem ni,iz]
            have sub : (S∩A).card ≤ Z.card := by rw [←iz];exact card_le_card inter_subset_left
            omega
          exact ih _ smaller _ id rfl
        next outside =>
          apply rad _ _ id hs
          have il : insert y Z ∩ A = Z∩A := by ext i;by_cases e : i=y <;> simp [e,outside]
          rw [il,iz]
      have sum := down Z cz
      change (∑ y∈D,f (insert y Z))=0 at sum
      have form : (∑ y∈D,f (insert y Z)) = ((D.filter fun y => y∉A).card : ℚ)*(f S) := by
        calc
          _ = ∑ y∈D, if y∈A then 0 else f S := sum_congr rfl val
          _ = ∑ _y∈D.filter (fun y => y∉A),f S := by rw [sum_filter];simp
          _ = _ := by simp [nsmul_eq_mul]
      have xx : x∈D.filter (fun y => y∉A) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ne⟩,out⟩
      rw [form] at sum
      exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨x,xx⟩))

end MatchingRectangleFloor.Radial
namespace MatchingRectangleFloor.Radial
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem layer_down {t : ℕ} (g : ℕ → ℚ) (k : ℕ) (hk : Fintype.card V=k)
    (ht : 2*t≤k)
    (rec : ∀ s<t,((t-s : ℕ) : ℚ)*g (s+1)+((k-2*t+s+1 : ℕ) : ℚ)*g s=0)
    (A : Finset V) (ha : A.card=t) :
    VanishesDown t (fun S => g (A∩S).card) := by
  intro Z hz
  let s := (Z∩A).card
  let D := univ\Z
  have sZ : s≤Z.card := card_le_card inter_subset_left
  have st : s<t := by omega
  have plus {y : V} (hy : y∈D) (a : y∈A) : (A∩insert y Z).card=s+1 := by
    have eq : A∩insert y Z=insert y (Z∩A) := by ext i;by_cases h : i=y <;> simp [h,a,and_comm]
    have ni : y∉Z∩A := fun h => (mem_sdiff.mp hy).2 (mem_inter.mp h).1
    rw [eq,card_insert_of_notMem ni]
  have keep {y : V} (hy : y∈D) (a : y∉A) : (A∩insert y Z).card=s := by
    have eq : A∩insert y Z=Z∩A := by ext i;by_cases h : i=y <;> simp [h,a,and_comm]
    rw [eq]
  have pos : D.filter (fun y => y∈A) = A\Z := by ext i;simp [D,and_comm]
  have sizep : (D.filter (fun y => y∈A)).card=t-s := by
    rw [pos]
    have e := card_sdiff_add_card_inter A Z
    rw [inter_comm A Z] at e
    change (A\Z).card+s=A.card at e
    omega
  have sized : D.card+Z.card=k := by
    have e := card_sdiff_add_card_inter (univ : Finset V) Z
    simpa [D,hk] using e
  have sizem : (D.filter (fun y => y∉A)).card=k-2*t+s+1 := by
    have e := card_filter_add_card_filter_not D (fun y => y∈A)
    omega
  change (∑ y∈D,g (A∩insert y Z).card)=0
  calc
    _ = ∑ y∈D, (if y∈A then g (s+1) else 0)+(if y∉A then g s else 0) := by
      apply sum_congr rfl
      intro y hy
      by_cases a : y∈A
      · simp [a,plus hy a]
      · simp [a,keep hy a]
    _ = _ := by
      simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sizep,sizem]
      exact rec s st

end MatchingRectangleFloor.Radial
