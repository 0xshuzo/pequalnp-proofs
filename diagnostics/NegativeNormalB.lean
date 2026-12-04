import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.NegativeNormal

abbrev V := Fin 5 × Fin 4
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
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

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

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

abbrev P := Fin 5
abbrev H := Fin 4
theorem uniqueOccupied {v : Val} (hs : BaseSafe v) {p q : P} {h : H} (ne : p≠q)
    (ht : v (p,h)=some true) : v (q,h)=some false := by
  have st := hs {((p,h),false),((q,h),false)} (Or.inr ⟨p,q,h,ne,rfl⟩)
  rcases st with ⟨l,m,vl⟩|⟨a,ma,b,mb,diff,ua,ub⟩
  · rcases (show l=((p,h),false) ∨ l=((q,h),false) by simpa using m) with rfl|rfl
    · simp [Holds,ht] at vl
    · exact vl
  · have ac : a=((p,h),false) ∨ a=((q,h),false) := by simpa using ma
    have bc : b=((p,h),false) ∨ b=((q,h),false) := by simpa using mb
    rcases ac with rfl|rfl <;> rcases bc with rfl|rfl <;> simp_all

theorem rowUnit {v : Val} (hs : BaseSafe v) (p : P) (h : H)
    (only : ∀ j,j≠h → v (p,j)=some false) : v (p,h)=some true := by
  have st := hs (Finset.univ.image (fun j : H => ((p,j),true))) (Or.inl ⟨p,rfl⟩)
  rcases st with ⟨l,ml,yes⟩|⟨a,ma,b,mb,ne,ua,ub⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ml
    by_cases eq : j=h
    · simpa [eq,Holds] using yes
    · simp [Holds,only j eq] at yes
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mb
    have iH : i = h := by
      by_contra n
      simp [only i n] at ua
    have jH : j = h := by
      by_contra n
      simp [only j n] at ub
    exact (ne (by rw [iH,jH])).elim
theorem threeTaken {v : Val} (hs : BaseSafe v) (x y z : V)
    (xY : x.2≠y.2) (xZ : x.2≠z.2) (yZ : y.2≠z.2)
    (vx : v x=some true) (vy : v y=some true) (vz : v z=some true) : False := by
  obtain ⟨p,q,pq,px,py,pz,qx,qy,qz⟩ := (by decide : ∀ a b d : P, ∃ p q : P,
    p≠q ∧ p≠a ∧ p≠b ∧ p≠d ∧ q≠a ∧ q≠b ∧ q≠d) x.1 y.1 z.1
  obtain ⟨h,all⟩ := (by decide : ∀ a b d : H, a≠b → a≠d → b≠d → ∃ h : H,
      ∀ j : H, j≠h → j=a ∨ j=b ∨ j=d) x.2 y.2 z.2 xY xZ yZ
  have unit (r : P) (rx : r≠x.1) (ry : r≠y.1) (rz : r≠z.1) : v (r,h)=some true := by
    apply rowUnit hs
    intro j ne
    rcases all j ne with eq|eq|eq
    · rw [eq]; exact uniqueOccupied hs rx.symm vx
    · rw [eq]; exact uniqueOccupied hs ry.symm vy
    · rw [eq]; exact uniqueOccupied hs rz.symm vz
  have bad := uniqueOccupied hs pq (unit p px py pz)
  rw [unit q qx qy qz] at bad
  contradiction

theorem trueCols {v : Val} (hs : BaseSafe v) {x y : V}
    (xt : v x=some true) (yt : v y=some true) (ne : x≠y) : x.2≠y.2 := by
  rcases x with ⟨p,i⟩
  rcases y with ⟨q,j⟩
  change i≠j
  rintro rfl
  have pq : p≠q := fun e => ne (by rw [e])
  have off := uniqueOccupied hs pq xt
  rw [yt] at off
  contradiction

def triple (x y z : V) : C := {(x,false),(y,false),(z,false)}
def HasThree (c : C) := ∃ x y z : V, x≠y ∧ x≠z ∧ y≠z ∧ triple x y z ⊆ c
def Shape (c : C) := (¬ HasThree c) ∨ ∃ x y z : V, c=triple x y z
def FreeSafe (c : C) := ∀ s : Val, BaseSafe s → Safe s c
def Normal (c : C) := Proper c ∧ Shape c ∧ (c=∅ ∨ ¬ FreeSafe c)
def Shadows (ys xs : List C) := ∀ s : Val, BaseSafe s →
  (∀ d ∈ ys, Safe s d) → ∀ d ∈ xs, Safe s d

theorem enlarge {s : Val} {a b : C} (inc : a ⊆ b) (h : Safe s a) : Safe s b := by
  rcases h with ⟨l,hl,e⟩|⟨u,hu,v,hv,ne,eu,ev⟩
  · exact Or.inl ⟨l,inc hl,e⟩
  · exact Or.inr ⟨u,inc hu,v,inc hv,ne,eu,ev⟩

theorem taut_free {c : C} (bad : ¬ Proper c) : FreeSafe c := by
  classical
  unfold Proper at bad
  push Not at bad
  obtain ⟨⟨v,b⟩,hl,hn⟩ := bad
  intro s _
  cases es : s v with
  | none =>
    right
    refine ⟨(v,b),hl,negLit (v,b),hn,?_,es,es⟩
    cases b <;> simp [negLit]
  | some a =>
    left
    by_cases eq : a=b
    · exact ⟨(v,b),hl,eq ▸ es⟩
    · refine ⟨negLit (v,b),hn,?_⟩
      cases a <;> cases b <;> simp_all [Holds,negLit]

theorem tripleProper (x y z : V) : Proper (triple x y z) := by
  have neg (l : L) (hl : l ∈ triple x y z) : l.2 = false := by
    rcases (show l=(x,false) ∨ l=(y,false) ∨ l=(z,false) by simpa [triple] using hl) with rfl|rfl|rfl <;> rfl
  intro l hl hn
  have a := neg l hl
  have b := neg (negLit l) hn
  simp [negLit,a] at b

theorem cannotDead {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    {s : Val} (hs : BaseSafe s) : ¬ Dead s (triple x y z) := by
  intro bad
  have a : s x=some true := bad (x,false) (by simp [triple])
  have b : s y=some true := bad (y,false) (by simp [triple])
  have c : s z=some true := bad (z,false) (by simp [triple])
  exact threeTaken hs x y z (trueCols hs a b xy) (trueCols hs a c xz) (trueCols hs b c yz) a b c

theorem normalize {xs : List C} (run : IsRUPRun (PHP 5 4) xs) :
    ∃ ys : List C, IsRUPRun (PHP 5 4) ys ∧ ys.length ≤ xs.length ∧
      (∀ d ∈ ys, Normal d) ∧ Shadows ys xs ∧ ((∅ : C) ∈ xs → (∅ : C) ∈ ys) := by
  classical
  induction run with
  | nil => exact ⟨[],.nil,by simp,by simp,by simp [Shadows],id⟩
  | @learn prev c older paid ih =>
    obtain ⟨ys,ready,len,normal,shadow,endmem⟩ := ih
    by_cases skip : c≠∅ ∧ FreeSafe c
    · refine ⟨ys,ready,by simp; omega,normal,?_,?_⟩
      · intro s hs good d hd
        rcases List.mem_cons.mp hd with rfl|q
        · exact skip.2 s hs
        · exact shadow s hs good _ q
      · intro h
        rcases List.mem_cons.mp h with e|e
        · exact (skip.1 e.symm).elim
        · exact endmem e
    · have worth : c=∅ ∨ ¬FreeSafe c := by tauto
      have cp : Proper c := by
        rcases worth with rfl|n
        · simp [Proper]
        · by_contra bad
          exact n (taut_free bad)
      have choice : ∃ d : C, d⊆c ∧ Proper d ∧ Shape d ∧
          (d=c ∨ ∀ s : Val, BaseSafe s → ¬Dead s d) := by
        by_cases h : HasThree c
        · obtain ⟨x,y,z,xy,xz,yz,inc⟩ := h
          exact ⟨triple x y z,inc,tripleProper x y z,Or.inr ⟨x,y,z,rfl⟩,
            Or.inr (fun _ hs => cannotDead xy xz yz hs)⟩
        · exact ⟨c,Finset.Subset.rfl,cp,Or.inl h,Or.inl rfl⟩
      obtain ⟨d,inc,dp,shape,effect⟩ := choice
      have newpay : IsRUP (PHP 5 4 ∪ {v | v∈ys}) d := by
        by_contra bad
        obtain ⟨s,stable,dead⟩ := capture dp bad
        have base : BaseSafe s := fun v hv => stable v (Or.inl hv)
        have quiet : ∀ v∈ys, Safe s v := fun v hv => stable v (Or.inr hv)
        rcases effect with rfl|raw
        · exact rup_not_dead (G:=PHP 5 4 ∪ {v | v∈prev}) (fun v hv => hv.elim (base v) (shadow s base quiet v)) paid dead
        · exact raw s base dead
      have empty_inc (e : c=∅) : d=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun v hv => by have h := inc hv; simpa [e] using h)
      have dn : Normal d := by
        refine ⟨dp,shape,?_⟩
        rcases worth with e|n
        · exact Or.inl (empty_inc e)
        · exact Or.inr (fun free => n (fun s hs => enlarge inc (free s hs)))
      refine ⟨d::ys,.learn ready newpay,by simpa using len,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|prev
        · exact dn
        · exact normal _ prev
      · intro s hs good v hv
        rcases List.mem_cons.mp hv with rfl|q
        · exact enlarge inc (good d (by simp))
        · exact shadow s hs (fun a ha => good a (List.mem_cons_of_mem _ ha)) _ q
      · intro h
        rcases List.mem_cons.mp h with e|e
        · exact List.mem_cons.mpr (Or.inl (empty_inc e.symm).symm)
        · exact List.mem_cons_of_mem _ (endmem e)

end PEqualNP.Outside.L_meta_9246.NegativeNormal
