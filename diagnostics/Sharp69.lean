import PEqualNP.Defs
namespace Lpcx178Sharp69
abbrev Row := Fin 5
abbrev Hole := Fin 4
def branch (c : Row → Bool) : Fin 4 :=
  if (c 0 ^^ c 1 ^^ c 2 ^^ c 3) then (if c 4 then 3 else 2)
  else (if c 0 then 1 else 0)
def paysRow (b : Fin 4) (p : Row) : Bool := (b==0 && p<4) || b==2
def pays (b : Fin 4) (p q : Row) (h : Hole) : Bool :=
  match b.val with
  | 0 => (p<4 && q<4) && (h!=0 || (p!=0 && q!=0))
  | 1 => h==0 && p<4 && q<4 && (p==0 || q==0)
  | 2 => h!=0 || (p<2 && q<2) || (p>=2 && q>=2 && p<4 && q<4)
  | _ => h==0 && (p==4 || q==4)

def sourceCount (b : Fin 4) : Nat :=
  (Finset.univ.filter (fun p : Row => paysRow b p)).card +
  (Finset.univ.filter (fun z : Row × Row × Hole => z.1<z.2.1 ∧ pays b z.1 z.2.1 z.2.2)).card
theorem prices : sourceCount 0=25 ∧ sourceCount 1=3 ∧ sourceCount 2=37 ∧ sourceCount 3=4 := by
  decide +kernel

def mainRow (skip : Row) (i : Fin 4) : Row :=
  ⟨if i.val<skip.val then i.val else i.val+1,by split <;> omega⟩
def other (j : Fin 3) : Hole := ⟨j.val+1,by omega⟩
theorem rowInj : ∀ p : Row, Function.Injective (mainRow p) := by decide +kernel
theorem holes : ∀ h : Hole, h=0 ∨ ∃j,h=other j := by decide +kernel
theorem collision : ∀ f : Fin 4 → Fin 3, ∃ i j, i≠j ∧ f i=f j := by decide +kernel
theorem table : ∀ c : Row → Bool,
    (∃ p q : Row, p≠q ∧ pays (branch c) p q 0=true ∧ c p=true ∧ c q=true) ∨
    ∃ s : Row, (∀ i, paysRow (branch c) (mainRow s i)=true ∧ c (mainRow s i)=false) ∧
      ∀ i j : Fin 4, i≠j → ∀ k : Fin 3, pays (branch c) (mainRow s i) (mainRow s j) (other k)=true := by
  decide +kernel

theorem fourSourceCover (x : Row → Hole → Bool) :
    let b := branch (fun p => x p 0)
    (∃ p, paysRow b p=true ∧ ∀ h, x p h=false) ∨
    (∃p q h,p≠q ∧ pays b p q h=true ∧ x p h=true ∧ x q h=true) := by
  classical
  dsimp only
  rcases table (fun p => x p 0) with ⟨p,q,ne,ok,hp,hq⟩ | ⟨s,rows,pairs⟩
  · exact Or.inr ⟨p,q,0,ne,ok,hp,hq⟩
  · by_cases gap : ∃ i : Fin 4, ∀ h, x (mainRow s i) h=false
    · obtain ⟨i,none⟩ := gap
      exact Or.inl ⟨_,(rows i).1,none⟩
    · have available (i : Fin 4) : ∃ j : Fin 3, x (mainRow s i) (other j)=true := by
        by_contra! no
        apply gap
        refine ⟨i,?_⟩
        intro h
        rcases holes h with rfl|⟨j,rfl⟩
        · exact (rows i).2
        · simpa using no j
      choose f hit using available
      obtain ⟨i,j,ne,eq⟩ := collision f
      exact Or.inr ⟨_,_,_,fun h => ne (rowInj s h),pairs i j ne (f i),hit i,by simpa only [eq] using hit j⟩
end Lpcx178Sharp69
