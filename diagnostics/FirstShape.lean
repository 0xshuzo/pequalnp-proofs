import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies

abbrev V := Fin 6 × Fin 5
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 6 5, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit


/-- A purely positive first RUP clause avoiding one column nearly fills a row. -/
theorem firstShape (c : C) (learn : IsRUP (PHP 6 5) c) (h : Fin 5) :
    (∃ z : V, (z,false) ∈ c) ∨
    (∃ i : Fin 6, ((i,h),true) ∈ c) ∨
    ∃ i : Fin 6, ∀ j : Fin 5, j ≠ h → ((i,j),true) ∈ c := by
  classical
  by_contra wrong
  push_neg at wrong
  obtain ⟨negative,column,spare⟩ := wrong
  let s : Val := fun z => if (z,true) ∈ c then some false else none
  have dead : ∀l ∈ c,Holds s (negLit l) := by
    rintro ⟨z,b⟩ mem
    cases b with
    | false => exact (negative z mem).elim
    | true => simp [Holds,negLit,s,mem]
  apply (rup_not_dead (s:=s) (G:=PHP 6 5) ?_ learn) dead
  rintro d (⟨i,rfl⟩|⟨a,b,j,ab,rfl⟩)
  · obtain ⟨j,ne,miss⟩ := spare i
    right
    exact ⟨((i,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
      ((i,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      fun e => ne (congrArg (fun x : L => x.1.2) e).symm,
      by simp [s,column i],by simp [s,miss]⟩
  · by_cases x : ((a,j),true) ∈ c
    · exact Or.inl ⟨((a,j),false),by simp,by simp [Holds,s,x]⟩
    by_cases y : ((b,j),true) ∈ c
    · exact Or.inl ⟨((b,j),false),by simp,by simp [Holds,s,y]⟩
    exact Or.inr ⟨((a,j),false),by simp,((b,j),false),by simp,
      fun e => ab (congrArg (fun x : L => x.1.1) e),
      by simp [s,x],by simp [s,y]⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
