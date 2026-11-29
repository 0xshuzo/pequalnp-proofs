import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17267.Rows
open Finset PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
abbrev Edges (n m : Nat) := Finset (Fin n × Fin m)
def linear {n m} (E : Edges n m) := ∀ a b i j, a≠b → i≠j →
  ¬ ((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)
def budget {n m} (E : Edges n m) (s : Nat) := ∃ A : Finset (Fin n), ∃ B : Finset (Fin m),
  (∀ e∈E, e.1∈A ∨ e.2∈B) ∧ E.card+A.card+B.card ≤ s+1
def active {n m} (E : Edges n m) := E.image Prod.fst
def foldRow {n} (u v i : Fin n) := if i=u then v else i
def foldEdge {n m} (u v : Fin n) (e : Fin n × Fin m) := (foldRow u v e.1,e.2)
def folded {n m} (u v : Fin n) (E : Edges n m) := E.image (foldEdge u v)
def separated {n m} (E : Edges n m) (u v : Fin n) := ∀ a b w, (u,a)∈E → (w,a)∈E →
  (w,b)∈E → (v,b)∈E → False

theorem folded_on {n m} (E : Edges n m) (u v r : Fin n) (i : Fin m) :
    (r,i)∈folded u v E ↔ (r≠u ∧ (r,i)∈E) ∨ (r=v ∧ (u,i)∈E) := by
  constructor
  · intro hit
    obtain ⟨⟨k,j⟩,hk,eq⟩ := Finset.mem_image.mp hit
    have jk : j=i := congrArg Prod.snd eq
    subst j
    have rk : foldRow u v k=r := congrArg Prod.fst eq
    by_cases ku : k=u
    · subst k
      exact Or.inr ⟨(by simpa [foldRow] using rk.symm),hk⟩
    · have kr : k=r := by simpa [foldRow,ku] using rk
      subst r
      exact Or.inl ⟨ku,hk⟩
  · rintro (⟨ne,h⟩ | ⟨rfl,h⟩)
    · exact Finset.mem_image.mpr ⟨(r,i),h,by simp [foldEdge,foldRow,ne]⟩
    · exact Finset.mem_image.mpr ⟨(u,i),h,by simp [foldEdge,foldRow]⟩

theorem keeps_card {n m} (E : Edges n m) (u v : Fin n) (far : separated E u v) :
    (folded u v E).card=E.card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
  have ij : i=j := congrArg Prod.snd eq
  subst j
  have rows : foldRow u v a = foldRow u v b := congrArg Prod.fst eq
  by_cases au : a=u <;> by_cases bu : b=u
  all_goals simp [foldRow,au,bu] at rows
  all_goals first | grind [separated] | skip

theorem keeps_linear {n m} (E : Edges n m) (u v : Fin n) (lin : linear E) (far : separated E u v) :
    linear (folded u v E) := by
  intro a b i j ab ij
  simp only [folded_on]
  grind [linear,separated]

theorem pulls {n m} (E : Edges n m) (u v : Fin n) (far : separated E u v) (s t : ℕ)
    (h : budget (folded u v E) s) (drop : s<t) : budget E t := by
  classical
  obtain ⟨A,B,cover,cost⟩ := h
  refine ⟨insert u A,B,?_,?_⟩
  · intro e he
    have hit := cover (foldEdge u v e) (Finset.mem_image_of_mem _ he)
    by_cases eu : e.1=u
    · simp [eu]
    · simpa [foldEdge,foldRow,eu] using (hit.imp (fun ha => Finset.mem_insert_of_mem ha) id)
  · have upper : (insert u A).card≤A.card+1 := Finset.card_insert_le _ _
    rw [keeps_card E u v far] at cost
    omega

theorem active_fold {n m} (E : Edges n m) (u v : Fin n) (uv : u≠v) (hv : v∈active E) :
    active (folded u v E)=(active E).erase u := by
  classical
  ext r
  have active_on (F : Edges n m) (w : Fin n) : w∈active F ↔ ∃ j, (w,j)∈F := by
    constructor
    · intro h
      obtain ⟨⟨k,j⟩,hin,kval⟩ := Finset.mem_image.mp h
      exact ⟨j,by simpa only [← kval] using hin⟩
    · rintro ⟨j,h⟩
      exact Finset.mem_image.mpr ⟨(w,j),h,rfl⟩
  rw [active_on,Finset.mem_erase,active_on]
  simp only [folded_on]
  have av := (active_on E v).mp hv
  grind

end PEqualNP.Outside.L_meta_17267.Rows
