import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies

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

abbrev Xt := V → Bool
def Ag (A : Set Xt) (s : Val) := ∀ l : L, Holds s l ↔ ∀ x∈A,x l.1=l.2
def Sat (x : Xt) (c : C) := ∃ l∈c, x l.1=l.2

theorem consensus {A : Set Xt} (ne : A.Nonempty) : ∃ s, Ag A s := by
  classical
  let s : Val := fun v => if ∀ x∈A, x v=true then some true else
    if ∀ x∈A, x v=false then some false else none
  refine ⟨s,?_⟩
  rintro ⟨v,b⟩
  have dis : (∀ x∈A, x v=true) → ¬(∀ x∈A, x v=false) := by
    obtain ⟨w,hw⟩ := ne
    intro t f
    have h := (t w hw).symm.trans (f w hw)
    cases h
  change (if ∀ x∈A,x v=true then some true else if ∀ x∈A,x v=false then some false else none) = some b ↔ ∀ x∈A,x v=b
  by_cases t : ∀ x∈A,x v=true
  · rw [if_pos t]
    have f := dis t
    cases b <;> simp [t,f] <;> first | exact t | exact f
  · rw [if_neg t]
    by_cases f : ∀ x∈A,x v=false
    · rw [if_pos f]
      cases b <;> simp [t,f] <;> first | exact t | exact f
    · rw [if_neg f]
      cases b <;> simp [t,f] <;> first | exact t | exact f

theorem commonSafe {A : Set Xt} (ne : A.Nonempty) {s : Val} (ag : Ag A s)
    {c : C} (allSat : ∀ x∈A, Sat x c) : Safe s c := by
  classical
  by_cases yes : ∃ l∈c, Holds s l
  · exact Or.inl yes
  obtain ⟨x,hx⟩ := ne
  obtain ⟨l,hl,matchX⟩ := allSat x hx
  have misses : ¬ ∀ y∈A, y l.1=l.2 := fun h => yes ⟨l,hl,(ag l).2 h⟩
  push_neg at misses
  obtain ⟨y,hy,notY⟩ := misses
  obtain ⟨m,hm,matchY⟩ := allSat y hy
  have free (k : L) (hk : k∈c) (z : Xt) (hz : z∈A) (v : z k.1=k.2) : s k.1=none := by
    apply unknown_of_neither (fun h => yes ⟨k,hk,h⟩)
    intro bad
    have e := (ag (negLit k)).1 bad z hz
    change z k.1 = !k.2 at e
    rw [v] at e
    cases b : k.2 <;> simp [b] at e
  refine Or.inr ⟨l,hl,m,hm,?_,free l hl x hx matchX,free m hm y hy matchY⟩
  rintro rfl
  exact notY matchY

theorem commonDead {A : Set Xt} {s : Val} (ag : Ag A s) {c : C}
    (miss : ∀ x∈A, ¬Sat x c) : ∀ l∈c, Holds s (negLit l) := by
  intro l hl
  apply (ag (negLit l)).2
  intro x hx
  have ne : x l.1 ≠ l.2 := fun e => miss x hx ⟨l,hl,e⟩
  change x l.1 = !l.2
  cases a : x l.1 <;> cases b : l.2 <;> simp_all

theorem unsafeRaw {G : Set C} {prior : List C} {c : C}
    (step : IsRUP (G ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty) {s : Val} (ag : Ag A s)
    (survive : ∀ d∈prior, ∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ d∈G, ¬Safe s d := by
  classical
  by_contra! good
  apply rup_not_dead (s:=s) (G:=G ∪ {q | q∈prior}) ?_ step (commonDead ag miss)
  rintro d (raw|old)
  · exact good d raw
  · exact commonSafe ne ag (survive d old)

theorem commonCollision {A : Set Xt} {s : Val} (ag : Ag A s) (p q : Fin 5) (h : Fin 4)
    (neq : p ≠ q) (bad : ¬Safe s {((p,h),false),((q,h),false)}) :
    ((∀ x∈A, x (p,h)=true) ∧ ∃ x∈A, x (q,h)=true) ∨
    ((∀ x∈A, x (q,h)=true) ∧ ∃ x∈A, x (p,h)=true) := by
  classical
  have hp : ¬ Holds s ((p,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have hq : ¬ Holds s ((q,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have sometimes (r : Fin 5) (hn : ¬ Holds s ((r,h),false)) : ∃ x∈A,x (r,h)=true := by
    by_contra! no
    apply hn
    apply (ag _).2
    intro x hx
    have u := no x hx
    cases b : x (r,h) <;> simp_all
  by_cases t : Holds s ((p,h),true)
  · exact Or.inl ⟨(ag _).1 t,sometimes q hq⟩
  by_cases u : Holds s ((q,h),true)
  · exact Or.inr ⟨(ag _).1 u,sometimes p hp⟩
  have fp := unknown_of_neither (l:=((p,h),false)) hp t
  have fq := unknown_of_neither (l:=((q,h),false)) hq u
  exact (bad (Or.inr ⟨_,by simp,_,by simp,by simp [neq],fp,fq⟩)).elim


def Missing (x : Xt) (p : Fin 5) := ∀ h, x (p,h) = false
def Blank (p : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((p,h),true))

theorem blankHead {A : Set Xt} {s : Val} (ne : A.Nonempty) (ag : Ag A s)
    (p : Fin 5) (bad : ¬ Safe s (Blank p)) :
    (∃ x∈A, Missing x p) ∧
    ∀ h k : Fin 4, (∃ x∈A,x (p,h)=true) → (∃ y∈A,y (p,k)=true) → h=k := by
  classical
  constructor
  · by_contra no
    apply bad
    apply commonSafe ne ag
    intro x hx
    have non : ¬ Missing x p := fun h => no ⟨x,hx,h⟩
    unfold Missing at non
    push_neg at non
    obtain ⟨h,v⟩ := non
    exact ⟨((p,h),true), Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩, by simpa using v⟩
  · intro h k yesH yesK
    by_contra different
    have uk (j : Fin 4) (yes : ∃ x∈A,x (p,j)=true) : s (p,j)=none := by
      have pos : ¬ Holds s ((p,j),true) := fun held =>
        bad (Or.inl ⟨((p,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,held⟩)
      have neg : ¬ Holds s (negLit ((p,j),true)) := by
        intro held
        obtain ⟨x,hx,on⟩ := yes
        have off := (ag (negLit ((p,j),true))).1 held x hx
        change x (p,j) = false at off
        simp [on] at off
      exact unknown_of_neither pos neg
    apply bad
    apply Or.inr
    exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
      ((p,k),true),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,
      fun e => different (congrArg (fun t : L => t.1.2) e),uk h yesH,uk k yesK⟩

theorem mixedRoot {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    (∃ p, (∃ x∈A, Missing x p) ∧ ∀ h k : Fin 4,
      (∃ x∈A,x (p,h)=true) → (∃ y∈A,y (p,k)=true) → h=k) ∨
    (∃ p q : Fin 5, p≠q ∧ ∃ h : Fin 4,
      (∀ x∈A,x (p,h)=true) ∧ ∃ x∈A,x (q,h)=true) := by
  obtain ⟨s,ag⟩ := consensus ne
  obtain ⟨d,raw,bad⟩ := unsafeRaw step ne ag survive miss
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,neq,rfl⟩
  · exact Or.inl ⟨p,blankHead ne ag p bad⟩
  · right
    rcases commonCollision ag p q h neq bad with a|b
    · exact ⟨p,q,neq,h,a⟩
    · exact ⟨q,p,Ne.symm neq,h,b⟩

def Twin (x : Xt) (p : Fin 5) (h : Fin 4) := ∃ q : Fin 5, q≠p ∧ x (q,h)=true
def Possible (x : Xt) := ∀ p h k, x (p,h)=true → x (p,k)=true → h=k
def Legal : Finset (Fin 5) → Finset (Fin 4) → List V → Prop
  | _,_,[] => True
  | P,H,(p,h)::xs => p∈P ∧ h∈H ∧ Legal (P.erase p) (H.erase h) xs
def Own : Finset (Fin 5) → Finset (Fin 4) → List V → Xt → Prop
  | P,H,[],x => H=∅ ∧ ∃ p∈P, Missing x p
  | P,H,(p,h)::xs,x => Missing x p ∨ (x (p,h)=true ∧
      (Twin x p h ∨ Own (P.erase p) (H.erase h) xs x))

theorem pickHead {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {P : Finset (Fin 5)} {H : Finset (Fin 4)} {A : Set Xt} (ha : A.Nonempty) (hh : H.Nonempty)
    (survive : ∀ d∈prior,∀ x∈A,Sat x d) (miss : ∀ x∈A,¬Sat x c)
    (missingP : ∀ x∈A,∀ p, Missing x p → p∈P)
    (collision : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → p∈P ∧ h∈H)
    (avail : ∀ x∈A,∀ p∈P,∀ h,x (p,h)=true → h∈H) :
    ∃ p∈P, ∃ h∈H, ∀ x∈A, Missing x p ∨ x (p,h)=true := by
  classical
  rcases mixedRoot step ha survive miss with ⟨p,⟨y,hy,my⟩,single⟩ | ⟨p,q,ne,h,always,y,hy,other⟩
  · have hp := missingP y hy p my
    by_cases hit : ∃ h, ∃ z∈A,z (p,h)=true
    · obtain ⟨h,z,hz,hzv⟩ := hit
      refine ⟨p,hp,h,avail z hz p hp h hzv,?_⟩
      intro x hx
      by_cases m : Missing x p
      · exact Or.inl m
      · right
        unfold Missing at m
        push_neg at m
        obtain ⟨k,hk⟩ := m
        have hk' : x (p,k)=true := by simpa using hk
        have eq := single k h ⟨x,hx,hk'⟩ ⟨z,hz,hzv⟩
        exact eq ▸ hk'
    · obtain ⟨h,hH⟩ := hh
      refine ⟨p,hp,h,hH,?_⟩
      intro x hx
      left
      intro k
      cases eq : x (p,k) with
      | false => rfl
      | true => exact False.elim (hit ⟨k,x,hx,eq⟩)
  · have loc := collision y hy p h (always y hy) ⟨q,Ne.symm ne,other⟩
    exact ⟨p,loc.1,h,loc.2,fun x hx => Or.inr (always x hx)⟩

theorem partialAux {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (fuel : Nat) (P : Finset (Fin 5)) (H : Finset (Fin 4)) (A : Set Xt)
    (room : H.card≤fuel) (dims : P.card=H.card+1)
    (uniq : ∀ x∈A,Possible x) (survive : ∀ d∈prior,∀ x∈A,Sat x d)
    (miss : ∀ x∈A,¬Sat x c) (missingP : ∀ x∈A,∀ p, Missing x p → p∈P)
    (collision : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → p∈P ∧ h∈H)
    (avail : ∀ x∈A,∀ p∈P,∀ h,x (p,h)=true → h∈H) :
    ∃ cs, Legal P H cs ∧ ∀ x∈A, Own P H cs x := by
  classical
  induction fuel generalizing P H A with
  | zero =>
    have empty : H=∅ := Finset.card_eq_zero.mp (by omega)
    have pos : 0 < P.card := by omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
    refine ⟨[],trivial,fun x hx => ⟨empty,p,hp,?_⟩⟩
    intro h
    cases eq : x (p,h) with
    | false => rfl
    | true => exact False.elim (by simpa [empty] using avail x hx p hp h eq)
  | succ n ih =>
    by_cases empty : H=∅
    · have pos : 0 < P.card := by omega
      obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
      refine ⟨[],trivial,fun x hx => ⟨empty,p,hp,?_⟩⟩
      intro h
      cases eq : x (p,h) with
      | false => rfl
      | true => exact False.elim (by simpa [empty] using avail x hx p hp h eq)
    by_cases ha : A.Nonempty
    · obtain ⟨p,hp,h,hh,head⟩ := pickHead step ha (Finset.nonempty_iff_ne_empty.mpr empty)
          survive miss missingP collision avail
      let B : Set Xt := {x | x∈A ∧ x (p,h)=true ∧ ¬Twin x p h}
      have nod (x : Xt) (hx : x∈B) (q : Fin 5) (qne : q≠p) (qhit : x (q,h)=true) : False :=
        hx.2.2 ⟨q,qne,qhit⟩
      have fresh (x : Xt) (hx : x∈B) (q : Fin 5) (j : Fin 4) (hit : x (q,j)=true)
          (other : Twin x q j) : j≠h := by
        rintro rfl
        by_cases eq : q=p
        · exact hx.2.2 (eq ▸ other)
        · exact nod x hx q eq hit
      have lhs := Finset.card_erase_of_mem hp
      have rhs := Finset.card_erase_of_mem hh
      have bh := Finset.card_pos.mpr ⟨h,hh⟩
      have bp := Finset.card_pos.mpr ⟨p,hp⟩
      obtain ⟨cs,legal,covers⟩ := ih (P.erase p) (H.erase h) B (by omega) (by omega)
        (fun x hx => uniq x hx.1) (fun d hd x hx => survive d hd x hx.1)
        (fun x hx => miss x hx.1)
        (by
          intro x hx q no
          apply Finset.mem_erase.mpr
          refine ⟨?_,missingP x hx.1 q no⟩
          rintro rfl
          have contra := no h
          simp [hx.2.1] at contra)
        (by
          intro x hx q j hit t
          obtain ⟨qp,jh⟩ := collision x hx.1 q j hit t
          have diff := fresh x hx q j hit t
          refine ⟨Finset.mem_erase.mpr ⟨?_,qp⟩,Finset.mem_erase.mpr ⟨diff,jh⟩⟩
          rintro rfl
          exact diff (uniq x hx.1 _ j h hit hx.2.1))
        (by
          intro x hx q hq j hit
          obtain ⟨ne,old⟩ := Finset.mem_erase.mp hq
          refine Finset.mem_erase.mpr ⟨?_,avail x hx.1 q old j hit⟩
          rintro rfl
          exact nod x hx q ne hit)
      refine ⟨(p,h)::cs,⟨hp,hh,legal⟩,?_⟩
      intro x hx
      rcases head x hx with m|v
      · exact Or.inl m
      · by_cases t : Twin x p h
        · exact Or.inr ⟨v, Or.inl t⟩
        · exact Or.inr ⟨v, Or.inr (covers x ⟨hx,v,t⟩)⟩
    · exact ⟨[],trivial,fun x hx => False.elim (ha ⟨x,hx⟩)⟩

theorem partialChart {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (rows : ∀ x∈A,Possible x) (survive : ∀ d∈prior,∀ x∈A, Sat x d)
    (miss : ∀ x∈A, ¬Sat x c) :
    ∃ ch,Legal Finset.univ Finset.univ ch ∧ ∀ x∈A,Own Finset.univ Finset.univ ch x :=
  partialAux step 4 _ _ A (by decide) (by decide) rows survive miss (by simp) (by simp) (by simp)

theorem partialBank {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Legal Finset.univ Finset.univ ch) ∧
      ∀ x,Possible x → (∃ c∈cs,¬Sat x c) → ∃ ch∈bank,Own Finset.univ Finset.univ ch x := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,cost,legal,cover⟩ := ih
    let A : Set Xt := {x | Possible x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,ok,owns⟩ := partialChart (A:=A) pay (fun x m => m.1) (fun d hd x m => m.2.1 d hd) (fun x m => m.2.2)
    refine ⟨ch::bank,by simp [cost],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|q
      · exact ok
      · exact legal _ q
    · intro x hot loss
      by_cases earlier : ∃ d∈xs, ¬Sat x d
      · obtain ⟨u,hu,caught⟩ := cover x hot earlier
        exact ⟨u,List.mem_cons_of_mem _ hu,caught⟩
      · have keep : ∀ d∈xs,Sat x d := by
          intro d hd
          by_contra bad
          exact earlier ⟨d,hd,bad⟩
        obtain ⟨d,mem,bad⟩ := loss
        rcases List.mem_cons.mp mem with rfl|h
        · exact ⟨ch,List.mem_cons_self,owns x ⟨hot,keep,bad⟩⟩
        · exact (bad (keep d h)).elim

theorem fullBoards {cs : List C} (run : IsRUPRun (PHP 5 4) cs)
    (ending : (∅:C)∈cs) : ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Legal Finset.univ Finset.univ ch) ∧
      ∀ x,Possible x → ∃ ch∈bank,Own Finset.univ Finset.univ ch x := by
  obtain ⟨bank,cost,legal,cov⟩ := partialBank run
  exact ⟨bank,cost,legal,fun x hot => cov x hot ⟨∅,ending,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9246.BoundedFamilies
