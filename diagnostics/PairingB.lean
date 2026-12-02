import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
variable {I : Type*} [Fintype I]

def Valid (A : Matrix I I Bool) (p : Equiv.Perm I) := ∀ j, A (p j) j = true
def Paired (A : Matrix I I Bool) (g : Equiv.Perm (I ⊕ I)) := Function.Involutive g ∧
  ∀ j, ∃ i, g (.inl j) = .inr i ∧ A i j = true

def swing (p : Equiv.Perm I) : I ⊕ I → I ⊕ I
  | .inl j => .inr (p j)
  | .inr i => .inl (p.symm i)

theorem swing_swing (p : Equiv.Perm I) : Function.Involutive (swing p) := by
  intro u
  cases u <;> simp [swing]
def doubled (p : Equiv.Perm I) : Equiv.Perm (I ⊕ I) :=
  ⟨swing p,swing p,swing_swing p,swing_swing p⟩
theorem doubled_paired (A : Matrix I I Bool) (p : Equiv.Perm I) (h : Valid A p) :
    Paired A (doubled p) := ⟨swing_swing p,fun j=>⟨p j,rfl,h j⟩⟩

noncomputable def pairingEquiv (A : Matrix I I Bool) :
    {p : Equiv.Perm I // Valid A p} ≃ {g : Equiv.Perm (I ⊕ I) // Paired A g} := by
  classical
  apply Equiv.ofBijective (fun p=>⟨doubled p.val,doubled_paired A p.val p.property⟩)
  constructor
  · intro p q eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e:=congrArg (fun w : {g : Equiv.Perm (I ⊕ I) // Paired A g} => w.val (.inl x)) eq
    exact Sum.inr.inj e
  · rintro ⟨g,inv,good⟩
    have candidates := good
    choose image im_eq ok using candidates
    have inj : Function.Injective image := by
      intro i j eq
      have same : (Sum.inl i : I ⊕ I)=Sum.inl j := by
        apply g.injective
        rw [im_eq i,im_eq j,eq]
      exact Sum.inl.inj same
    let p : Equiv.Perm I := Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩
    have ep (i : I) : p i = image i := rfl
    refine ⟨⟨p,fun j=>by rw [ep];exact ok j⟩,Subtype.ext ?_⟩
    apply Equiv.ext
    intro u
    cases u with
    | inl j => exact (im_eq j).symm
    | inr i =>
      have im : g (.inl (p.symm i)) = .inr i := (im_eq _).trans (congrArg Sum.inr (show image (p.symm i)=i from p.apply_symm_apply i))
      exact (inv (.inl (p.symm i))).symm.trans (congrArg g im)

def indicator (A : Matrix I I Bool) : Matrix I I Nat := fun i j=>if A i j then 1 else 0
theorem count_valid [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {p : Equiv.Perm I // Valid A p} = (indicator A).permanent := by
  classical
  unfold Matrix.permanent
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Valid A p
  · have allA : ∀ j,A (p j) j=true := h
    simp [h,indicator,allA]
  · have bad : ∃ j, A (p j) j = false := by
      unfold Valid at h
      push_neg at h
      obtain ⟨j,hj⟩:=h
      exact ⟨j,by cases e:A (p j) j <;> simp_all⟩
    obtain ⟨j,hj⟩:=bad
    rw [if_neg h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [indicator,hj]
theorem count_paired [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {g : Equiv.Perm (I ⊕ I) // Paired A g} = (indicator A).permanent :=
  (Nat.card_congr (pairingEquiv A)).symm.trans (count_valid A)
end PEqualNP.Outside.L_meta_33605.Reverse
