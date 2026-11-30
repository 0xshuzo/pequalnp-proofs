import PEqualNP.Defs
namespace Grant1796044508.MissingLines
abbrev Pt := Fin 13
abbrev Ln := Fin 11
def neigh (i : Ln) : BitVec 13 := ([2092,4184,177,354,708,1416,2832,5664,3137,6274,4357] : List (BitVec 13)).getD i.val 0
def rel (p : Pt) (i : Ln) := (neigh i).getLsbD p.val
def left (T : Ln → Bool) (p : Pt) := !(List.finRange 11).any (fun j => T j && rel p j)
def outside (T : Ln → Bool) (l : Ln) : Prop := ∃ p : Pt, left T p = true ∧ rel p l = true
def noEdge (a : Pt → Bool) (b : Ln → Bool) : Prop :=
    ∀ p j, a p = true → b j = true → rel p j = false
theorem noBad (T : Ln → Bool) : noEdge (left T) T := by
 intro p j hp hj
 by_contra h
 have on : rel p j = true := by cases hy : rel p j <;> simp_all
 have any : (List.finRange 11).any (fun z => T z && rel p z)=true :=
    List.any_eq_true.mpr ⟨j,by simp,by simp [hj,on]⟩
 simp [left,any] at hp

def add {A : Type} [DecidableEq A] (i : A) (b : A → Bool) := fun j => j==i || b j
theorem growL (T : Ln → Bool) (p : Pt) (h : left T p=false) :
    ¬noEdge (add p (left T)) T := by
 intro off
 have any : (List.finRange 11).any (fun j => T j && rel p j)=true := by
   cases eq : (List.finRange 11).any (fun j => T j && rel p j) <;> simp_all [left]
 obtain ⟨j,_,yes⟩ := List.any_eq_true.mp any
 have facts : T j = true ∧ rel p j = true := by simpa using yes
 have no := off p j (by simp [add]) facts.1
 simp_all
theorem growR (T : Ln → Bool) (j : Ln) (h : outside T j) :
    ¬noEdge (left T) (add j T) := by
 obtain ⟨p,hp,hj⟩ := h
 intro off
 have no := off p j hp (by simp [add])
 simp_all

/-- The 13 point masks certify that three other named lines cannot cover
every point on a fourth. The three names may repeat. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem outsideThree : ∀ a b c l : Ln, l ≠ a → l ≠ b → l ≠ c →
    ∃ p : Pt, rel p l = true ∧ rel p a = false ∧ rel p b = false ∧ rel p c = false := by
  decide +kernel

theorem pairMaximal (T : Ln → Bool) (a b c : Ln)
   (sub : ∀ j, T j = true → j=a ∨ j=b ∨ j=c)
   (l : Ln) (la : l ≠ a) (lb : l ≠ b) (lc : l ≠ c) : outside T l := by
 obtain ⟨p,hl,p1,p2,p3⟩ := outsideThree a b c l la lb lc
 refine ⟨p,?_,hl⟩
 unfold left
 have no : (List.finRange 11).any (fun j => T j && rel p j) = false := by
   cases z : (List.finRange 11).any (fun j => T j && rel p j)
   · rfl
   · obtain ⟨j,_,hit⟩ := List.any_eq_true.mp z
     obtain ⟨j1,j2⟩ : T j = true ∧ rel p j = true := by simpa using hit
     rcases sub j j1 with rfl|rfl|rfl <;> simp_all
 simp [no]
end Grant1796044508.MissingLines
