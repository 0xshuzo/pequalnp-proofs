import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2380_aux
attribute [local instance] Classical.propDecidable Classical.decEq
universe u v
variable {I : Type u} {A : Type v} (P : A → Prop)
abbrev Clean (I : Type u) {A : Type v} (P : A → Prop) := I → {a : A // ¬ P a}
abbrev Point (I : Type u) {A : Type v} (P : A → Prop) :=
  Σ i : I, {a : A // P a} × Clean {j : I // j ≠ i} P

def cleanWord (f : Clean I P) (i : I) : A := (f i).val
noncomputable def pointWord (t : Point I P) (j : I) : A :=
  if h:j=t.1 then t.2.1.val else (t.2.2 ⟨j,h⟩).val

theorem pointFlag (t : Point I P) (i : I) : P (pointWord P t i) ↔ i=t.1 := by
  by_cases h:i=t.1
  · simp [pointWord,h,t.2.1.property]
  · simp [pointWord,h,(t.2.2 ⟨i,h⟩).property]

theorem point_inj : Function.Injective (pointWord (I:=I) P) := by
  rintro ⟨i,⟨a,f⟩⟩ ⟨j,⟨b,g⟩⟩ eq
  have atI := (pointFlag P (⟨i,a,f⟩ : Point I P) i).mpr rfl
  rw [eq] at atI
  have same := (pointFlag P (⟨j,b,g⟩ : Point I P) i).mp atI
  change i=j at same
  subst j
  have heads : a=b := Subtype.ext (by simpa [pointWord] using congrFun eq i)
  have tails : f=g := by
    funext q
    apply Subtype.ext
    simpa [pointWord,q.property] using congrFun eq q.val
  subst b; subst g; rfl

abbrev UniqueWord (I : Type u) {A : Type v} (P : A → Prop) := {f : I → A // ∃! i, P (f i)}

noncomputable def pointEquiv : Point I P ≃ UniqueWord I P := by
  classical
  let F (t : Point I P) : UniqueWord I P :=
    ⟨pointWord P t,t.1,(pointFlag P t t.1).mpr rfl,fun j h=>(pointFlag P t j).mp h⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y h; exact point_inj P (congrArg Subtype.val h)
  · rintro ⟨f,i,hi,hu⟩
    let t : Point I P := ⟨i,⟨f i,hi⟩,fun j=>⟨f j,fun h=>j.property (hu j h)⟩⟩
    refine ⟨t,Subtype.ext ?_⟩
    funext j
    by_cases h:j=i
    · subst j; simp [F,t,pointWord]
    · simp [F,t,pointWord,h]

theorem oneCount [Fintype I] [Fintype A] :
    Fintype.card (UniqueWord I P) = Fintype.card I * Fintype.card {a : A // P a} *
      Fintype.card {a : A // ¬ P a} ^ (Fintype.card I - 1) := by
  classical
  rw [←Fintype.card_congr (pointEquiv (I:=I) P)]
  simp only [Point,Fintype.card_sigma,Fintype.card_prod,Clean,Fintype.card_fun]
  have sub (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun j : I => j=i)
  simp [sub,Nat.mul_assoc]

end PEqualNP.Outside.L_lib_2380_aux
