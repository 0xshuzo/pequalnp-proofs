import Mathlib
import PEqualNP.Defs

namespace CrownBank17394
abbrev H := Fin 5
variable {A : Type} [DecidableEq A]
def Source (w : H → Finset A) (i : H) (x : Finset A) : Prop :=
  x.card ≤ 1 ∨ ∃ j : H, j < i ∧ x = w j
def Bank (w : H → Finset A) : Prop :=
  ∀ i, ∃ x y, Source w i x ∧ Source w i y ∧ w i = x ∪ y
def Anti {I : Type} (w : I → Finset A) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, w i ⊆ w j → i = j

theorem direct {w : H → Finset A} (bank : Bank w) (i : H)
    (none : ∀ j : H, j < i → w j ⊆ w i → False) : (w i).card ≤ 2 := by
  obtain ⟨x,y,hx,hy,eq⟩ := bank i
  have sm (z : Finset A) (src : Source w i z) (sub : z ⊆ w i) : z.card ≤ 1 := by
    rcases src with h | ⟨j,lt,rfl⟩
    · exact h
    · exact (none j lt sub).elim
  have a := sm x hx (eq ▸ Finset.subset_union_left)
  have b := sm y hy (eq ▸ Finset.subset_union_right)
  have c := Finset.card_union_le x y
  rw [eq]
  omega

theorem five {w : H → Finset A} (bank : Bank w) (J : Finset H) (a : Anti w J)
    (h : J.card = 5) : ∀ i, (w i).card ≤ 2 := by
  have all : J = Finset.univ := Finset.eq_univ_of_card (by simpa using h)
  subst J
  intro i
  apply direct bank
  intro j lt sub
  exact (ne_of_lt lt) (a j (Finset.mem_univ _) i (Finset.mem_univ _) sub)

theorem four {w : H → Finset A} (bank : Bank w) (J : Finset H) (a : Anti w J)
    (h : J.card = 4) :
    (∀ i ∈ J, (w i).card ≤ 3) ∧
    ((∀ i ∈ J, 3 ≤ (w i).card) → ∃ t : A, ∀ i ∈ J, t ∈ w i ∧ (w i).card = 3) := by
  classical
  have hm : (Finset.univ \ J).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),h]
    decide
  obtain ⟨m,om⟩ := Finset.card_eq_one.mp hm
  have prev (i : H) (hi : i ∈ J) (j : H) (lt : j < i) (sub : w j ⊆ w i) : j = m := by
    by_cases hj : j ∈ J
    · exact ((ne_of_lt lt) (a j hj i hi sub)).elim
    · have mem : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
      simpa only [om,Finset.mem_singleton] using mem
  have info (i : H) (hi : i ∈ J) : (w i).card ≤ 2 ∨
      ((w m).card = 2 ∧ w m ⊆ w i ∧ (w i).card = 3) := by
    obtain ⟨x,y,hx,hy,e⟩ := bank i
    have test (z : Finset A) (hz : Source w i z) (sub : z ⊆ w i) :
        z.card ≤ 1 ∨ (z = w m ∧ z.card ≤ 2) := by
      rcases hz with sz | ⟨j,lt,rfl⟩
      · exact Or.inl sz
      · have jm := prev i hi j lt sub
        refine Or.inr ⟨congrArg w jm,direct bank j ?_⟩
        intro k kj sk
        have km := prev i hi k (lt_trans kj lt) (sk.trans sub)
        exact (ne_of_lt kj) (km.trans jm.symm)
    have sx : x ⊆ w i := e ▸ Finset.subset_union_left
    have sy : y ⊆ w i := e ▸ Finset.subset_union_right
    have sz : (w i).card ≤ x.card + y.card := e ▸ Finset.card_union_le x y
    rcases test x hx sx with xx | ⟨ex,xx⟩ <;> rcases test y hy sy with yy | ⟨ey,yy⟩
    · left; omega
    · by_cases low : (w i).card ≤ 2
      · exact Or.inl low
      · right
        rw [ey] at yy sy sz
        exact ⟨by omega,sy,by omega⟩
    · by_cases low : (w i).card ≤ 2
      · exact Or.inl low
      · right
        rw [ex] at xx sx sz
        exact ⟨by omega,sx,by omega⟩
    · left
      rw [ex,ey,Finset.union_idempotent] at e
      simpa only [e,ex] using xx
  constructor
  · intro i hi
    rcases info i hi with h | ⟨_,_,h⟩ <;> omega
  · intro big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have shared (j : H) (hj : j ∈ J) : (w m).card = 2 ∧ w m ⊆ w j ∧ (w j).card = 3 := by
      rcases info j hj with low | d
      · have n := big j hj
        omega
      · exact d
    have e := (shared i hi).1
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < (w m).card)
    exact ⟨t,fun j hj => ⟨(shared j hj).2.1 ht,(shared j hj).2.2⟩⟩

theorem roots {I : Type} [DecidableEq I] {w : H → Finset A} (v : I → Finset A)
    (J : Finset I) (a : Anti v J) (idx : I → H) (eq : ∀ i ∈ J, v i = w (idx i)) :
    (J.image idx).card = J.card ∧ Anti w (J.image idx) := by
  constructor
  · apply Finset.card_image_of_injOn
    intro i hi j hj same
    apply a i hi j hj
    rw [eq i hi,eq j hj,same]
  · intro h hh k hk sub
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [←eq i hi,←eq j hj] at sub
    exact congrArg idx (a i hi j hj sub)
end CrownBank17394
