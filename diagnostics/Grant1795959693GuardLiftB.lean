import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.GuardLift
open PEqualNP.ProofComplexity Finset
abbrev S := Fin 4 × Fin 3
abbrev B := Fin 5 × Fin 4
def cell (x : S) : B := (x.1.succ,x.2.succ)
def liftL (l : Literal S) : Literal B := (cell l.1,l.2)
def liftC (c : Clause S) : Clause B := c.image liftL
def g : Literal B := ((0,0),false)
def row (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) :=
  univ.image fun h : Fin n => ((i,h),true)
def col (m n : Nat) (i j : Fin m) (h : Fin n) : Clause (Fin m × Fin n) :=
  {((i,h),false),((j,h),false)}
def seeded (i : Fin 4) : Clause B := row 5 4 i.succ
def collision (i : Fin 4) : Clause B := col 5 4 0 i.succ 0
def bank : List (Clause B) :=
 [seeded 0,seeded 1,seeded 2,seeded 3,collision 0,collision 1,collision 2,collision 3]
theorem rawSeed (i : Fin 4) : seeded i ∈ PHP 5 4 := Or.inl ⟨i.succ,rfl⟩
theorem rawCollision (i : Fin 4) : collision i ∈ PHP 5 4 :=
  Or.inr ⟨0,i.succ,0,by intro e; have v := congrArg Fin.val e; simp at v,rfl⟩
theorem seedList {xs : List (Clause B)} (ok : ∀x∈xs,x∈PHP 5 4) :
    IsDerivation (PHP 5 4) xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .ax (ih (fun x m=>ok x (List.mem_cons_of_mem a m))) (ok a List.mem_cons_self)
theorem ready : IsDerivation (PHP 5 4) bank := by
  apply seedList
  intro x m
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e|e|e|e|e|e <;> subst x <;> first | exact rawSeed _ | exact rawCollision _
theorem library : ∀ i : Fin 4, seeded i∈bank ∧ collision i∈bank ∧
    ((i.succ,0),true)∈seeded i ∧ ((i.succ,0),false)∈collision i ∧
    insert g (liftC (row 4 3 i))=(seeded i).erase ((i.succ,0),true) ∪ (collision i).erase ((i.succ,0),false) := by
  intro i
  fin_cases i <;> simp only [bank,seeded,collision,row,col,liftC,g] <;> decide +kernel
theorem negs : ∀ (i j : Fin 4) (h : Fin 3), liftC (col 4 3 i j h) = col 5 4 i.succ j.succ h.succ := by decide +kernel
theorem inject : Function.Injective liftL := by
  intro a b eq
  have all : ∀ a b : Literal S, liftL a=liftL b → a=b := by decide +kernel
  exact all a b eq
theorem distinct : ∀ l : Literal S, g ≠ liftL l := by decide +kernel
theorem eraseLift (a : Clause S) (l : Literal S) :
    (liftC a).erase (liftL l)=liftC (a.erase l) := by
  ext x
  simp only [liftC,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨ne,y,mem,rfl⟩
    exact ⟨y,⟨fun z=>ne (congrArg liftL z),mem⟩,rfl⟩
  · rintro ⟨y,⟨ne,mem⟩,rfl⟩
    exact ⟨fun z=>ne (inject z),y,mem,rfl⟩
def tagged (s : Clause S) (b : Clause B) := b=insert g (liftC s) ∨
  (b=liftC s ∧ ∃ (i j : Fin 4) (h : Fin 3), s=col 4 3 i j h)
theorem step {p n t : Clause S} {p' n' : Clause B} (dp : tagged p p') (dn : tagged n n')
    (rule : IsResolvent p n t) : IsResolvent p' n' (insert g (liftC t)) := by
  obtain ⟨v,pp,nn,rfl⟩ := rule
  have a : liftL (v,true) ∈ liftC p := Finset.mem_image_of_mem _ pp
  have b : liftL (v,false) ∈ liftC n := Finset.mem_image_of_mem _ nn
  rcases dp with rfl|⟨_,i,j,h,ep⟩
  · refine ⟨cell v,Finset.mem_insert_of_mem a,?_,?_⟩
    · rcases dn with rfl|⟨rfl,_⟩
      · exact Finset.mem_insert_of_mem b
      · exact b
    · have er (A : Clause B) (l : Literal S) :
          (insert g A).erase (liftL l) = insert g (A.erase (liftL l)) := by
        ext w
        simp only [Finset.mem_erase,Finset.mem_insert]
        have ne:=distinct l
        aesop
      change insert g (liftC (p.erase (v,true) ∪ n.erase (v,false))) =
        (insert g (liftC p)).erase (liftL (v,true)) ∪ n'.erase (liftL (v,false))
      have mapUnion (A D : Clause S) : liftC (A∪D)=liftC A ∪ liftC D := by simp only [liftC,Finset.image_union]
      rcases dn with rfl|⟨rfl,_⟩
      · rw [mapUnion,er,er,eraseLift,eraseLift]
        ext w
        simp only [Finset.mem_insert,Finset.mem_union]
        tauto
      · rw [mapUnion,er,eraseLift,eraseLift]
        ext w
        simp only [Finset.mem_insert,Finset.mem_union]
        tauto
  · subst p
    simp [col] at pp
theorem replay {π : List (Clause S)} (d : IsDerivation (PHP 4 3) π) :
    ∃ out : List (Clause B), IsDerivation (PHP 5 4) out ∧ out.length=π.length+8 ∧
      (∀a∈bank,a∈out) ∧ ∀a∈π,∃b∈out,tagged a b := by
  induction d with
  | nil => exact ⟨bank,ready,rfl,fun _ m=>m,by simp⟩
  | @ax π a d ax ih =>
    obtain ⟨out,h,len,pre,rep⟩ := ih
    have add (b : Clause B) (h2 : IsDerivation (PHP 5 4) (b::out)) (tag : tagged a b) :
        ∃ out' : List (Clause B), IsDerivation (PHP 5 4) out' ∧ out'.length=(a::π).length+8 ∧
          (∀x∈bank,x∈out') ∧ ∀x∈a::π,∃y∈out',tagged x y := by
      refine ⟨_,h2,by simp [len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],fun x m=>List.mem_cons_of_mem _ (pre _ m),?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨b,List.mem_cons_self,tag⟩
      · obtain ⟨y,mm,ty⟩ := rep _ m
        exact ⟨y,List.mem_cons_of_mem _ mm,ty⟩
    rcases ax with ⟨i,rfl⟩|⟨i,j,hole,ne,rfl⟩
    · obtain ⟨ha,hb,pp,nn,eq⟩ := library i
      exact add _ (.res h (pre _ ha) (pre _ hb) ⟨_,pp,nn,eq⟩) (Or.inl rfl)
    · apply add (liftC (col 4 3 i j hole)) (.ax h ?_) (Or.inr ⟨rfl,i,j,hole,rfl⟩)
      rw [negs]
      exact Or.inr ⟨i.succ,j.succ,hole.succ,fun e=>ne (Fin.succ_inj.mp e),rfl⟩
  | @res π p n r d mp mn rule ih =>
    obtain ⟨out,h,len,pre,rep⟩ := ih
    obtain ⟨p',pm,pa⟩ := rep _ mp
    obtain ⟨n',nm,na⟩ := rep _ mn
    let z := insert g (liftC r)
    refine ⟨z::out,.res h pm nm (step pa na rule),by simp [len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],
      fun a m=>List.mem_cons_of_mem _ (pre _ m),?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl|mm
    · exact ⟨z,List.mem_cons_self,Or.inl rfl⟩
    · obtain ⟨b,bm,ab⟩ := rep _ mm
      exact ⟨b,List.mem_cons_of_mem _ bm,ab⟩
theorem unitFrom {π : List (Clause S)} (d : IsRefutation (PHP 4 3) π) :
    ∃ out : List (Clause B), IsDerivation (PHP 5 4) out ∧ {g}∈out ∧ out.length=π.length+8 := by
  obtain ⟨out,h,len,_,rep⟩ := replay d.1
  obtain ⟨b,bm,tag⟩ := rep ∅ d.2
  rcases tag with eq|⟨_,i,j,k,im⟩
  · exact ⟨out,h,by simpa [eq,liftC] using bm,len⟩
  · have no : ∀(i j : Fin 4)(k : Fin 3), (∅ : Clause S) ≠ col 4 3 i j k := by decide +kernel
    exact False.elim (no i j k im)
end PEqualNP.Outside.L_pcx_166.GuardLift
