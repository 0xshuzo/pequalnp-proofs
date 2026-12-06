import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_691.IsolatedEdges
variable {m : Nat}
abbrev E (m : Nat) := Fin m × Fin m
def isolated (y : Finset (E m)) (e : E m) : Prop :=
  e ∈ y ∧ (∀ j, (e.1,j) ∈ y → j = e.2) ∧ (∀ i, (i,e.2) ∈ y → i=e.1)

theorem fixedEdge {x y : Finset (E m)} {e miss : E m} (h : isolated y e)
    (only : ∀ f ∈ x, f ∉ y → f=miss)
    (σ : Equiv.Perm (Fin m)) (complete : ∀ i, (i,σ i) ∈ x) :
    σ e.1 = e.2 := by
  by_contra hn
  let i := σ.symm e.2
  have si : σ i = e.2 := σ.apply_symm_apply _
  have ni : i ≠ e.1 := by
    intro eq
    exact hn (eq ▸ si)
  have left_bad : (e.1,σ e.1) ∉ y := fun z => hn (h.2.1 _ z)
  have right_bad : (i,σ i) ∉ y := by
    rw [si]
    exact fun z => ni (h.2.2 _ z)
  have eq := (only _ (complete _) left_bad).trans (only _ (complete _) right_bad).symm
  exact ni (congrArg Prod.fst eq).symm

theorem missingInMatching {x y : Finset (E m)} {miss : E m}
    (only : ∀ f ∈ x, f ∉ y → f=miss)
    (σ : Equiv.Perm (Fin m)) (complete : ∀ i, (i,σ i) ∈ x)
    (bad : ¬ ∃ π : Equiv.Perm (Fin m), ∀ i, (i,π i) ∈ y) :
    σ miss.1 = miss.2 := by
  classical
  have n : ¬ ∀ i, (i, σ i) ∈ y := fun z => bad ⟨σ,z⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp n
  have eq := only _ (complete _) hi
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  change i=miss.1 at a
  change σ i=miss.2 at b
  simpa only [a] using b

theorem absentEndpoints {x y : Finset (E m)} {e miss : E m} (h : isolated y e)
    (only : ∀ f ∈ x, f ∉ y → f=miss) (notMem : miss ∉ y)
    (σ : Equiv.Perm (Fin m)) (complete : ∀ i, (i,σ i) ∈ x)
    (bad : ¬ ∃ π : Equiv.Perm (Fin m), ∀ i, (i,π i) ∈ y) :
    e ∈ x ∧ miss.1 ≠ e.1 ∧ miss.2 ≠ e.2 := by
  have fixed := fixedEdge h only σ complete
  have lost := missingInMatching only σ complete bad
  have eq_of_first : miss.1 = e.1 → miss = e := by
    intro hh
    apply Prod.ext hh
    exact lost.symm.trans ((congrArg σ hh).trans fixed)
  have no : miss.1 ≠ e.1 := fun he => notMem ((eq_of_first he).symm ▸ h.1)
  refine ⟨?_,no,?_⟩
  · have found := complete e.1
    simpa only [fixed] using found
  · intro he
    exact no (σ.injective (lost.trans (he.trans fixed.symm)))

theorem onlyFromCard {x y : Finset (E m)} (hx : (x \ y).card=1) :
    ∃ miss ∈ x, miss ∉ y ∧ ∀ f ∈ x, f ∉ y → f=miss := by
  classical
  obtain ⟨miss,hm⟩ := Finset.card_eq_one.mp hx
  have h : miss ∈ x \ y := by rw [hm]; exact Finset.mem_singleton_self _
  obtain ⟨xx,yy⟩ := Finset.mem_sdiff.mp h
  refine ⟨miss,xx,yy,?_⟩
  intro f fx fy
  have mem : f ∈ x \ y := Finset.mem_sdiff.mpr ⟨fx,fy⟩
  simpa only [hm, Finset.mem_singleton] using mem
noncomputable def ambiguous (y : Finset (E m)) := by
  classical
  exact y.filter (fun e => ¬isolated y e)

theorem errorsInCore {x y : Finset (E m)} (close : (x \ y).card=1)
    (good : ∃ σ : Equiv.Perm (Fin m), ∀ i, (i,σ i)∈x) :
    y \ x ⊆ ambiguous y := by
  classical
  obtain ⟨a,_,_,uniq⟩ := onlyFromCard close
  obtain ⟨σ,hσ⟩ := good
  intro e he
  obtain ⟨ey,nx⟩ := Finset.mem_sdiff.mp he
  apply Finset.mem_filter.mpr
  refine ⟨ey,?_⟩
  intro iso
  have eq := fixedEdge iso uniq σ hσ
  apply nx
  have mem := hσ e.1
  simpa only [eq, Prod.mk.eta] using mem

def graphOf (σ : Equiv.Perm (Fin m)) : Finset (E m) :=
  Finset.univ.image (fun i => (i,σ i))

theorem graphCard (σ : Equiv.Perm (Fin m)) : (graphOf σ).card=m := by
  classical
  have inj : Function.Injective (fun i : Fin m => (i,σ i)) := fun _ _ h => congrArg Prod.fst h
  simpa [graphOf] using Finset.card_image_of_injective (Finset.univ : Finset (Fin m)) inj

theorem graphPoint {σ : Equiv.Perm (Fin m)} {e : E m} (h : e∈ graphOf σ) :
    σ e.1=e.2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem ambiguityCover {y M : Finset (E m)} {σ : Equiv.Perm (Fin m)}
    (sub : M ⊆ y) (perm : M ⊆ graphOf σ) :
    ambiguous y ⊆ (y \ M) ∪
      ((y \ M).image (fun e => (e.1,σ e.1)) ∪
       (y \ M).image (fun e => (σ.symm e.2,e.2))) := by
  classical
  intro p hp
  obtain ⟨py,hn⟩ := Finset.mem_filter.mp hp
  by_cases pm : p∈M
  · apply Finset.mem_union_right
    have gp := graphPoint (perm pm)
    by_contra! no
    have a : p ∉ (y \ M).image (fun e => (e.1,σ e.1)) := fun h => no (Finset.mem_union_left _ h)
    have b : p ∉ (y \ M).image (fun e => (σ.symm e.2,e.2)) := fun h => no (Finset.mem_union_right _ h)
    apply hn
    refine ⟨py,?_,?_⟩
    · intro j hj
      by_contra nj
      have ex : (p.1,j)∈ y \ M := Finset.mem_sdiff.mpr ⟨hj,fun h => nj ((graphPoint (perm h)).symm.trans gp)⟩
      exact a (Finset.mem_image.mpr ⟨_,ex,Prod.ext rfl gp⟩)
    · intro i hi
      by_contra ni
      have ex : (i,p.2)∈ y \ M := Finset.mem_sdiff.mpr ⟨hi,fun h => ni (σ.injective ((graphPoint (perm h)).trans gp.symm))⟩
      exact b (Finset.mem_image.mpr ⟨_,ex,Prod.ext (σ.symm_apply_eq.mpr gp.symm) rfl⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨py,pm⟩)

theorem ambiguityCard {x y : Finset (E m)} {l g : Nat}
    (close : (x \ y).card=1) (size : y.card=l+g)
    (good : ∃ σ : Equiv.Perm (Fin m), ∀ i, (i,σ i)∈x)
    (bad : ¬∃ π : Equiv.Perm (Fin m), ∀ i, (i,π i)∈y) :
    (ambiguous y).card ≤ 3*(l+g+1-m) := by
  classical
  obtain ⟨a,ax,ay,uniq⟩ := onlyFromCard close
  obtain ⟨σ,hσ⟩ := good
  let M := (graphOf σ).erase a
  have pp : M ⊆ graphOf σ := Finset.erase_subset _ _
  have Y : M ⊆ y := by
    intro e he
    have ne := (Finset.mem_erase.mp he).1
    have g := graphPoint (pp he)
    by_contra ny
    apply ne
    apply uniq _ _ ny
    simpa only [g, Prod.mk.eta] using hσ e.1
  have ha := missingInMatching uniq σ hσ bad
  have ag : a∈graphOf σ := Finset.mem_image.mpr ⟨a.1,Finset.mem_univ _,Prod.ext rfl ha⟩
  have mc : M.card + 1 = m := by
    rw [← graphCard σ]
    exact Finset.card_erase_add_one ag
  have ec := Finset.card_sdiff_of_subset Y
  have price := Finset.card_le_card (ambiguityCover Y pp)
  let Z := y \ M
  let A := Z.image (fun e => (e.1,σ e.1))
  let B := Z.image (fun e => (σ.symm e.2,e.2))
  change (ambiguous y).card ≤ (Z∪(A∪B)).card at price
  have u := Finset.card_union_le Z (A∪B)
  have v := Finset.card_union_le A B
  have aa : A.card ≤ Z.card := Finset.card_image_le
  have bb : B.card ≤ Z.card := Finset.card_image_le
  change Z.card = y.card - M.card at ec
  omega

end PEqualNP.Outside.L_clb_691.IsolatedEdges
