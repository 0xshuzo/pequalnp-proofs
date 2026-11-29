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
    cases b <;> simp [t,f] <;> assumption
  · rw [if_neg t]
    by_cases f : ∀ x∈A,x v=false
    · rw [if_pos f]
      cases b <;> simp [t,f] <;> assumption
    · rw [if_neg f]
      cases b <;> simp [t,f] <;> assumption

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

theorem paidPivot {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty)
    (rows : ∀ x∈A,∀ p : Fin 5, ∃ h : Fin 4, x (p,h)=true)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ p q : Fin 5, p ≠ q ∧ ∃ h : Fin 4,
      (∀ x∈A,x (p,h)=true) ∧ ∃ x∈A,x (q,h)=true := by
  obtain ⟨s,ag⟩ := consensus ne
  obtain ⟨d,raw,bad⟩ := unsafeRaw step ne ag survive miss
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,neq,rfl⟩
  · exfalso
    apply bad
    apply commonSafe ne ag
    intro x hx
    obtain ⟨h,e⟩ := rows x hx p
    exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,e⟩
  · rcases commonCollision ag p q h neq bad with a|b
    · exact ⟨p,q,neq,h,a⟩
    · exact ⟨q,p,Ne.symm neq,h,b⟩
def Twin (x : Xt) (p : Fin 5) (h : Fin 4) : Prop :=
  ∃ q : Fin 5, q≠p ∧ x (q,h)=true
def Captured : List V → Xt → Prop
  | [],_ => False
  | (p,h)::rest,x => x (p,h)=true ∧ (Twin x p h ∨ Captured rest x)
def Chart : Finset (Fin 5) → Finset (Fin 4) → List V → Prop
  | _,_,[] => True
  | P,H,(p,h)::rest => p∈P ∧ h∈H ∧ Chart (P.erase p) (H.erase h) rest

theorem paidChartAux {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (fuel : Nat) (P : Finset (Fin 5)) (H : Finset (Fin 4)) (A : Set Xt)
    (room : H.card≤fuel)
    (rows : ∀ x∈A,∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (openPorts : ∀ x∈A, ∀ p h, x (p,h)=true → Twin x p h → p∈P ∧ h∈H) :
    ∃ ch, Chart P H ch ∧ ∀ x∈A,Captured ch x := by
  classical
  induction fuel generalizing P H A with
  | zero =>
    by_cases ne : A.Nonempty
    · obtain ⟨p,q,pq,h,atP,x,hx,atQ⟩ := paidPivot step ne rows survive miss
      have ports := openPorts x hx p h (atP x hx) ⟨q,Ne.symm pq,atQ⟩
      have enough := Finset.card_pos.mpr ⟨h,ports.2⟩
      omega
    · exact ⟨[],trivial,fun x hx => False.elim (ne ⟨x,hx⟩)⟩
  | succ fuel ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨p,q,pq,h,atP,x,hx,atQ⟩ := paidPivot step ne rows survive miss
      have ports := openPorts x hx p h (atP x hx) ⟨q,Ne.symm pq,atQ⟩
      let B : Set Xt := {y | y∈A ∧ ¬Twin y p h}
      have used (y : Xt) (hy : y∈B) (a : Fin 5) (b : Fin 4)
          (hit : y (a,b)=true) (collision : Twin y a b) : b≠h := by
        rintro rfl
        obtain ⟨r,ra,yr⟩ := collision
        by_cases eq : a=p
        · exact hy.2 ⟨r,fun rp => ra (rp.trans eq.symm),yr⟩
        · exact hy.2 ⟨a,eq,hit⟩
      have newPorts (y : Xt) (hy : y∈B) (a : Fin 5) (b : Fin 4)
          (hit : y (a,b)=true) (collision : Twin y a b) :
          a∈P.erase p ∧ b∈H.erase h := by
        obtain ⟨ap,bh⟩ := openPorts y hy.1 a b hit collision
        have diff := used y hy a b hit collision
        have aDiff : a≠p := by
          intro ea
          have hitP : y (p,b)=true := ea ▸ hit
          exact diff (unique y hy.1 p b h hitP (atP y hy.1))
        exact ⟨Finset.mem_erase.mpr ⟨aDiff,ap⟩,Finset.mem_erase.mpr ⟨diff,bh⟩⟩
      have erased := Finset.card_erase_of_mem ports.2
      obtain ⟨tail,ok,bound⟩ := ih (P.erase p) (H.erase h) B (by omega)
        (fun y hy => rows y hy.1) (fun y hy => unique y hy.1)
        (fun d hd y hy => survive d hd y hy.1) (fun y hy => miss y hy.1) newPorts
      refine ⟨(p,h)::tail,⟨ports.1,ports.2,ok⟩,?_⟩
      intro y hy
      refine ⟨atP y hy,?_⟩
      by_cases cross : Twin y p h
      · exact Or.inl cross
      · exact Or.inr (bound y ⟨hy,cross⟩)
    · exact ⟨[],trivial,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

theorem paidChart {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (rows : ∀ x∈A,∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ ch, Chart Finset.univ Finset.univ ch ∧ ∀ x∈A,Captured ch x :=
  paidChartAux step 4 _ _ A (by decide) rows unique survive miss (by simp)

def OneHot (x : Xt) : Prop :=
  (∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true) ∧
  ∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k

theorem chargedCharts {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → (∃ c∈cs,¬Sat x c) → ∃ ch∈bank,Captured ch x := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,cost,legal,cover⟩ := ih
    let A : Set Xt := {x | OneHot x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,ok,owns⟩ := paidChart (A:=A) pay (fun x m => m.1.1)
      (fun x m => m.1.2) (fun d hd x m => m.2.1 d hd) (fun x m => m.2.2)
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

theorem physicalCharts {cs : List C} (run : IsRUPRun (PHP 5 4) cs)
    (ending : (∅:C)∈cs) : ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → ∃ ch∈bank,Captured ch x := by
  obtain ⟨bank,cost,legal,cov⟩ := chargedCharts run
  exact ⟨bank,cost,legal,fun x hot => cov x hot ⟨∅,ending,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9246.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def Absent (x : Xt) (p : Fin 5) : Prop := ∀ h : Fin 4,x (p,h) ≠ true
def Both : List V → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (p,h)::rest,x => Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Both rest x))

theorem partialPivot {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (P : Finset (Fin 5)) (H : Finset (Fin 4)) (pn : P.Nonempty) (hn : H.Nonempty)
    (A : Set Xt) (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (gone : ∀ x∈A,∀ p, Absent x p → p∈P)
    (allowed : ∀ x∈A,∀ p∈P,∀ h, x (p,h)=true → h∈H)
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → p∈P ∧ h∈H) :
    ∃ p∈P,∃ h∈H,∀ x∈A, Absent x p ∨ x (p,h)=true := by
  classical
  by_cases ne : A.Nonempty
  · obtain ⟨s,ag⟩ := consensus ne
    obtain ⟨d,raw,bad⟩ := unsafeRaw step ne ag surv miss
    rcases raw with ⟨p,rfl⟩|⟨p,q,h,neq,rfl⟩
    · have lost : ∃ x∈A,Absent x p := by
        by_contra! no
        apply bad (commonSafe ne ag ?_)
        intro x hx
        have someH : ∃ h,x (p,h)=true := by
          by_contra! n
          exact no x hx n
        obtain ⟨h,e⟩ := someH
        exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,e⟩
      obtain ⟨x,hx,lost⟩ := lost
      have hp := gone x hx p lost
      by_cases hit : ∃ h,∃ y∈A, y (p,h)=true
      · obtain ⟨h,y,hy,e⟩ := hit
        refine ⟨p,hp,h,allowed y hy p hp h e,?_⟩
        have unknown {t : Fin 4} {u : Xt} (hu : u∈A) (atT : u (p,t)=true) : s (p,t)=none := by
          apply unknown_of_neither (l:=((p,t),true))
          · intro b
            exact lost t ((ag _).1 b x hx)
          · intro b
            have n := (ag _).1 b u hu
            change u (p,t)=false at n
            rw [atT] at n
            contradiction
        intro u hu
        by_cases ab : Absent u p
        · exact Or.inl ab
        · right
          obtain ⟨t,et⟩ : ∃ t,u (p,t)=true := by simpa [Absent] using ab
          by_cases eq : t=h
          · exact eq ▸ et
          · exact (bad (Or.inr ⟨((p,t),true),Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,
              ((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
              by simp [eq],unknown hu et,unknown hy e⟩)).elim
      · obtain ⟨h,hh⟩ := hn
        exact ⟨p,hp,h,hh,fun y hy => Or.inl (fun t e => hit ⟨t,y,hy,e⟩)⟩
    · rcases commonCollision ag p q h neq bad with ⟨common,x,hx,other⟩|⟨common,x,hx,other⟩
      · have port := ports x hx p h (common x hx) ⟨q,Ne.symm neq,other⟩
        exact ⟨p,port.1,h,port.2,fun y hy => Or.inr (common y hy)⟩
      · have port := ports x hx q h (common x hx) ⟨p,neq,other⟩
        exact ⟨q,port.1,h,port.2,fun y hy => Or.inr (common y hy)⟩
  · obtain ⟨p,hp⟩ := pn
    obtain ⟨h,hh⟩ := hn
    exact ⟨p,hp,h,hh,fun x hx => (ne ⟨x,hx⟩).elim⟩
end PEqualNP.Outside.L_meta_9246.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

theorem mixedAux {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (n : Nat) (P : Finset (Fin 5)) (H : Finset (Fin 4)) (A : Set Xt)
    (eqn : H.card=n) (room : H.card ≤ P.card)
    (unique : ∀ x∈A,∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k)
    (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (gone : ∀ x∈A,∀ p, Absent x p → p∈P)
    (allowed : ∀ x∈A,∀ p∈P,∀ h, x (p,h)=true → h∈H)
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → p∈P ∧ h∈H) :
    ∃ ch, ch.length=n ∧ Chart P H ch ∧ ∀ x∈A,Both ch x := by
  classical
  induction n generalizing P H A with
  | zero =>
    refine ⟨[],rfl,trivial,?_⟩
    intro x hx
    change ∃ p,Absent x p
    by_contra! no
    have hot : ∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true := by
      intro p
      simpa [Absent] using no p
    obtain ⟨p,q,neq,h,common,y,hy,yq⟩ := paidPivot (A:={x}) step ⟨x,rfl⟩
      (fun y hy => by obtain rfl := Set.mem_singleton_iff.mp hy; exact hot)
      (fun d hd y hy => by obtain rfl := Set.mem_singleton_iff.mp hy; exact surv d hd _ hx)
      (fun y hy => by obtain rfl := Set.mem_singleton_iff.mp hy; exact miss _ hx)
    have yy : y=x := Set.mem_singleton_iff.mp hy
    subst y
    have use := (ports x hx p h (common x rfl) ⟨q,Ne.symm neq,yq⟩).2
    have pos := Finset.card_pos.mpr ⟨h,use⟩
    omega
  | succ n ih =>
    have hp : P.Nonempty := Finset.card_pos.mp (by omega)
    have hh : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,memP,h,memH,test⟩ := partialPivot step P H hp hh A surv miss gone allowed ports
    let B : Set Xt := {x | x∈A ∧ x (p,h)=true ∧ ¬Twin x p h}
    have cr := Finset.card_erase_of_mem memP
    have cc := Finset.card_erase_of_mem memH
    have pa (y : Xt) (hy : y∈B) (q : Fin 5) (g : Fin 4) (me : q∈P.erase p)
        (e : y (q,g)=true) : g∈H.erase h := by
      have neq := (Finset.mem_erase.mp me).1
      refine Finset.mem_erase.mpr ⟨?_,allowed y hy.1 q (Finset.mem_erase.mp me).2 g e⟩
      rintro rfl
      exact hy.2.2 ⟨q,neq,e⟩
    obtain ⟨ch,len,legal,cover⟩ := ih (P.erase p) (H.erase h) B (by omega) (by omega)
      (fun y hy => unique y hy.1) (fun d hd y hy => surv d hd y hy.1)
      (fun y hy => miss y hy.1)
      (fun y hy q ab => Finset.mem_erase.mpr ⟨fun eq => ab h (eq.symm ▸ hy.2.1),gone y hy.1 q ab⟩)
      (fun y hy q me g e => pa y hy q g me e) (by
        intro y hy q g fq dbl
        obtain ⟨mp,mh⟩ := ports y hy.1 q g fq dbl
        have diff : q≠p := by
          intro eqp
          subst q
          have eq := unique y hy.1 p g h fq hy.2.1
          exact hy.2.2 (eq ▸ dbl)
        have mp' := Finset.mem_erase.mpr ⟨diff,mp⟩
        exact ⟨mp',pa y hy q g mp' fq⟩)
    refine ⟨(p,h)::ch,by simp [len],⟨memP,memH,legal⟩,?_⟩
    intro y hy
    rcases test y hy with absent|hit
    · exact Or.inl absent
    · by_cases twin : Twin y p h
      · exact Or.inr ⟨hit,Or.inl twin⟩
      · exact Or.inr ⟨hit,Or.inr (cover y ⟨hy,hit,twin⟩)⟩

def AtMostOne (x : Xt) : Prop :=
  ∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k

theorem mixedCharts {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank : List (List V),bank.length=cs.length ∧
      (∀ ch∈bank,ch.length=4 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x,AtMostOne x → (∃ c∈cs,¬Sat x c) → ∃ ch∈bank,Both ch x := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,len,legal,owns⟩ := ih
    let A : Set Xt := {x | AtMostOne x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,sz,ok,cov⟩ := mixedAux pay 4 Finset.univ Finset.univ A (by decide) (by decide)
      (fun y hy => hy.1) (fun d hd y hy => hy.2.1 d hd) (fun y hy => hy.2.2)
      (by simp) (by simp) (by simp)
    refine ⟨ch::bank,by simp [len],?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨sz,ok⟩
      · exact legal _ h
    · intro y hot someMiss
      by_cases earlier : ∃ d∈xs,¬Sat y d
      · obtain ⟨u,hu,yes⟩ := owns y hot earlier
        exact ⟨u,List.mem_cons_of_mem _ hu,yes⟩
      · have keep : ∀ d∈xs, Sat y d := by
          intro d hd
          by_contra bad
          exact earlier ⟨d,hd,bad⟩
        obtain ⟨d,mem,bad⟩ := someMiss
        rcases List.mem_cons.mp mem with rfl|q
        · exact ⟨ch,List.mem_cons_self,cov y ⟨hot,keep,bad⟩⟩
        · exact (bad (keep _ q)).elim

theorem mixedPhysical {cs : List C} (run : IsRUPRun (PHP 5 4) cs) (ending : (∅:C)∈cs) :
    ∃ bank : List (List V),bank.length=cs.length ∧
      (∀ ch∈bank,ch.length=4 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x,AtMostOne x → ∃ ch∈bank,Both ch x := by
  obtain ⟨b,n,ok,c⟩ := mixedCharts run
  exact ⟨b,n,ok,fun x h => c x h ⟨∅,ending,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9246.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9246.RUP54
variable {V : Type} [DecidableEq V]

abbrev BoardClause (V : Type) := Clause V
def conflict (G : Set (Clause V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ G, ∀ l ∈ d, UPForces G A (negLit l)
def db (F : Set (Clause V)) (cs : List (Clause V)) := F ∪ {d | d ∈ cs}

@[simp] theorem inv (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

theorem not_inv (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [negLit]

theorem carry {G H : Set (Clause V)} {A B : Set (Literal V)}
    (sub : G ⊆ H) (initial : ∀ l ∈ A, UPForces H B l)
    {l} (force : UPForces G A l) : UPForces H B l := by
  induction force with
  | hyp h => exact initial _ h
  | unit hd hl _ ih => exact .unit (sub hd) hl ih

theorem substitute {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (learn : IsRUP G c) (assumeC : ∀ l ∈ c, UPForces G B (negLit l)) : conflict G B := by
  obtain ⟨d,hd,h⟩ := learn
  refine ⟨d, hd, fun l hl => carry (fun _ hs => hs) ?_ (h l hl)⟩
  rintro _ ⟨m,hm,rfl⟩
  exact assumeC _ hm

theorem splitClause {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (extra : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (force : UPForces (G ∪ {c}) ∅ l) : UPForces G B l := by
  induction force with
  | hyp h => simp at h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact extra k hk ih

theorem terminalPair {G : Set (Clause V)} {c : Clause V}
    (base : ¬ conflict G ∅) (learn : IsRUP G c) (finish : conflict (G ∪ {c}) ∅) :
    ∃ l ∈ c, IsRUP G {l} ∧ IsRUP G {negLit l} := by
  classical
  have unitExists : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G ∅ (negLit m) := by
    by_contra missing
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G ∅ z :=
      splitClause (fun k hk other => False.elim (missing ⟨k,hk,other⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact base (substitute learn (fun k hk => pass (dead k hk)))
  obtain ⟨l,ml,other⟩ := unitExists
  refine ⟨l,ml,?_,?_⟩
  · have bad : conflict G {negLit l} := by
      apply substitute learn
      intro m hm
      by_cases eq : m = l
      · subst m
        exact .hyp (by simp)
      · exact carry (fun _ h => h) (by simp) (other m hm eq)
    simpa [IsRUP,conflict] using bad
  · suffices bad : conflict G {l} by simpa [IsRUP,conflict] using bad
    by_contra clean
    have notOpp (h : UPForces G {l} (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        have eq : _ = l := hz
        exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (by simp)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G {l} z := by
      apply splitClause (c:=c) (B:={l}) _ h
      intro k hk other'
      by_cases eq : k = l
      · subst k
        exact .hyp (by simp)
      · exact False.elim (notOpp (other' l ml (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l ml))

theorem dbCons (F : Set (Clause V)) (c : Clause V) (cs : List (Clause V)) :
    db F (c :: cs) = db F cs ∪ {c} := by
  ext d
  simp [db,or_comm,or_left_comm,or_assoc]

theorem preceding {F : Set (Clause V)} {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧ conflict (db F ps) ∅ := by
  induction run with
  | nil => simp at member
  | @learn ps c prev learn ih =>
    rcases List.mem_cons.mp member with eq | inTail
    · subst c
      exact ⟨ps,prev,by simp,by simpa [db,conflict,IsRUP] using learn⟩
    · obtain ⟨ts,tv,tl,tc⟩ := ih inTail
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,tc⟩

theorem pairFromRoot {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (root : conflict (db F cs) ∅) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  induction run with
  | nil => exact False.elim (clean (by simpa [db] using root))
  | @learn ps c prev learn ih =>
    by_cases earlier : conflict (db F ps) ∅
    · obtain ⟨ts,tv,tl,more⟩ := ih earlier
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,more⟩
    · rw [dbCons] at root
      obtain ⟨l,_,a,b⟩ := terminalPair earlier learn root
      exact ⟨ps,prev,by simp,l,a,b⟩

theorem pairPrefix {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length + 2 ≤ cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  obtain ⟨qs,qv,ql,qc⟩ := preceding run member
  obtain ⟨ps,pv,pl,goal⟩ := pairFromRoot clean qv qc
  exact ⟨ps,pv,by omega,goal⟩

theorem pairSuffices {F : Set (Clause V)} {ps : List (Clause V)} (run : IsRUPRun F ps)
    (l : Literal V) (left : IsRUP (db F ps) {l}) (right : IsRUP (db F ps) {negLit l}) :
    IsRUPRun F ((∅ : Clause V) :: {l} :: ps) := by
  have one : IsRUPRun F ({l} :: ps) := .learn run left
  apply IsRUPRun.learn one
  change IsRUP (db F ({l} :: ps)) ∅
  rw [dbCons]
  have assumeL : UPForces (db F ps ∪ {{l}}) ∅ l :=
    .unit (D:={l}) (Or.inr rfl) (by simp) (by simp)
  obtain ⟨d,hd,dead⟩ := right
  have bad : conflict (db F ps ∪ {{l}}) ∅ := by
    refine ⟨d,Or.inl hd,fun k hk => carry (fun _ h => Or.inl h) ?_ (dead k hk)⟩
    rintro _ ⟨q,hq,rfl⟩
    have e : q = negLit l := Finset.mem_singleton.mp hq
    simpa [e] using assumeL
  simpa [conflict,IsRUP] using bad

abbrev V54 := Fin 5 × Fin 4

theorem clean54 : ¬conflict (PHP 5 4) ∅ := by
  have rows : ∀ p : Fin 5, 1 < (Finset.univ.image
      (fun h : Fin 4 => (((p,h),true) : Literal V54))).card := by decide +kernel
  have cols : ∀ p q : Fin 5, ∀ h : Fin 4, p ≠ q →
      1 < ({((p,h),false),((q,h),false)} : Clause V54).card := by decide +kernel
  have wide : ∀ d ∈ PHP 5 4, 1 < d.card := by
    rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
    · exact rows p
    · exact cols p q h ne
  have impossible {l : Literal V54} (f : UPForces (PHP 5 4) ∅ l) : False := by
    induction f with
    | hyp h => simp at h
    | @unit d k hd hk rest ih =>
      obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (wide d hd)
      by_cases e : a=k
      · subst k
        exact ih b hb (Ne.symm ne)
      · exact ih a ha e
  rintro ⟨d,hd,dead⟩
  obtain ⟨k,hk,_,_,_⟩ := Finset.one_lt_card.mp (wide d hd)
  exact impossible (dead k hk)

theorem exact54 :
    (∃ cs : List (Clause V54), IsRUPRun (PHP 5 4) cs ∧ (∅ : Clause V54) ∈ cs ∧ cs.length ≤ 12) ↔
    ∃ ps : List (Clause V54), IsRUPRun (PHP 5 4) ps ∧ ps.length ≤ 10 ∧
      ∃ l : Literal V54, IsRUP (db (PHP 5 4) ps) {l} ∧ IsRUP (db (PHP 5 4) ps) {negLit l} := by
  constructor
  · rintro ⟨cs,run,member,length⟩
    obtain ⟨ps,prev,lim,more⟩ := pairPrefix clean54 run member
    exact ⟨ps,prev,by omega,more⟩
  · rintro ⟨ps,run,lim,l,one,two⟩
    exact ⟨_,pairSuffices run l one two,by simp,by simp only [List.length_cons]; omega⟩

end PEqualNP.Outside.L_meta_9246.RUP54
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies
theorem lastChart {prior : List C} {c : C} (step : IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) prior) c) :
    ∃ ch, ch.length=4 ∧ Chart Finset.univ Finset.univ ch ∧
       ∀ x, AtMostOne x → (∀ d∈prior,Sat x d) → ¬Sat x c → Both ch x := by
  let A : Set Xt := {x | AtMostOne x ∧ (∀ d∈prior,Sat x d) ∧ ¬Sat x c}
  obtain ⟨ch,sz,leg,cov⟩ := mixedAux step 4 Finset.univ Finset.univ A
    (by decide) (by decide) (fun y hy=>hy.1) (fun d hd y hy=>hy.2.1 d hd)
    (fun y hy=>hy.2.2) (by simp) (by simp) (by simp)
  exact ⟨ch,sz,leg,fun x h s m=>cov x ⟨h,s,m⟩⟩

theorem twoTerminal
    (existence : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (ps : List C) (bank : List (List V)) (l : L) (u v : List V),
      IsRUPRun (PHP 5 4) ps ∧ ps.length≤10 ∧ bank.length=ps.length ∧
      (∀ ch∈bank,ch.length=4 ∧ Chart Finset.univ Finset.univ ch) ∧
      u.length=4 ∧ Chart Finset.univ Finset.univ u ∧ v.length=4 ∧ Chart Finset.univ Finset.univ v ∧
      (∀ x,AtMostOne x → (∃ c∈ps,¬Sat x c) → ∃ ch∈bank,Both ch x) ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x l.1≠l.2 → Both u x) ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x l.1=l.2 → Both v x) := by
  obtain ⟨ps,run,sz,l,a,b⟩ := PEqualNP.Outside.L_meta_9246.RUP54.exact54.mp existence
  obtain ⟨bank,len,legal,cover⟩ := mixedCharts run
  obtain ⟨u,ul,ug,up⟩ := lastChart a
  obtain ⟨v,vl,vg,vp⟩ := lastChart b
  refine ⟨ps,bank,l,u,v,run,sz,len,legal,ul,ug,vl,vg,cover,?_,?_⟩
  · intro x hot pass fail
    apply up x hot pass
    simpa [Sat] using fail
  · intro x hot pass trueAt
    apply vp x hot pass
    rcases l with ⟨p,t⟩
    cases t <;> simp_all [Sat,negLit]
end PEqualNP.Outside.L_meta_9246.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

theorem fixedNegative {prior : List C} (v : V)
    (step : IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) prior) {((v,false) : L)}) :
    ∃ tail, tail.length=3 ∧ Chart (Finset.univ.erase v.1) (Finset.univ.erase v.2) tail ∧
      ∀ x,AtMostOne x → (∀ c∈prior,Sat x c) → x v=true → Both (v::tail) x := by
  classical
  rcases v with ⟨p,h⟩
  let A : Set Xt := {x | AtMostOne x ∧ (∀ c∈prior, Sat x c) ∧ x (p,h)=true ∧ ¬Twin x p h}
  let P := (Finset.univ : Finset (Fin 5)).erase p
  let H := (Finset.univ : Finset (Fin 4)).erase h
  have hp : P.card=4 := by simp [P,Finset.card_erase_of_mem]
  have hh : H.card=3 := by simp [H,Finset.card_erase_of_mem]
  have allowed (x : Xt) (hx : x∈A) (q : Fin 5) (qp : q∈P) (k : Fin 4) (on : x (q,k)=true) :
      k∈H := by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact hx.2.2.2 ⟨q,(Finset.mem_erase.mp qp).1,on⟩
  obtain ⟨ch,sz,ok,cov⟩ := mixedAux step 3 P H A hh (by omega)
    (fun x hx=>hx.1) (fun c hc x hx=>hx.2.1 c hc)
    (by intro x hx; simp [Sat,hx.2.2.1])
    (by intro x hx q absent
        refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
        rintro rfl
        exact absent h hx.2.2.1)
    allowed (by
      intro x hx q k on twin
      have diff : q≠p := by
        intro same
        subst q
        have eq := hx.1 p k h on hx.2.2.1
        exact hx.2.2.2 (eq ▸ twin)
      have mp : q∈P := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
      exact ⟨mp,allowed x hx q mp k on⟩)
  refine ⟨ch,sz,ok,?_⟩
  intro x hot sat on
  by_cases twin : Twin x p h
  · exact Or.inr ⟨on,Or.inl twin⟩
  · exact Or.inr ⟨on,Or.inr (cov x ⟨hot,sat,on,twin⟩)⟩

theorem headedTerminal
    (existence : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (ps : List C) (bank : List (List V)) (v : V) (u t : List V),
      IsRUPRun (PHP 5 4) ps ∧ ps.length≤10 ∧ bank.length=ps.length ∧
      (∀ ch∈bank,ch.length=4 ∧ Chart Finset.univ Finset.univ ch) ∧
      u.length=4 ∧ Chart Finset.univ Finset.univ u ∧ t.length=3 ∧
      Chart (Finset.univ.erase v.1) (Finset.univ.erase v.2) t ∧
      (∀ x,AtMostOne x → (∃ c∈ps,¬Sat x c) → ∃ ch∈bank,Both ch x) ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x v=false → Both u x) ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x v=true → Both (v::t) x) := by
  obtain ⟨ps,run,sz,⟨v,o⟩,a,b⟩ := PEqualNP.Outside.L_meta_9246.RUP54.exact54.mp existence
  have both : IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,true) : L)} ∧
      IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,false) : L)} := by
    cases o
    · exact ⟨b,a⟩
    · exact ⟨a,b⟩
  obtain ⟨bank,len,legal,cover⟩ := mixedCharts run
  obtain ⟨u,ul,ug,up⟩ := lastChart both.1
  obtain ⟨t,tl,tg,take⟩ := fixedNegative v both.2
  refine ⟨ps,bank,v,u,t,run,sz,len,legal,ul,ug,tl,tg,cover,?_,take⟩
  intro x hot pass off
  exact up x hot pass (by simp [Sat,off])

inductive Chain : List C → List (List V) → Prop where
  | empty : Chain [] []
  | add {ps : List C} {charts : List (List V)} {c : C} {ch : List V}
      (older : Chain ps charts)
      (pay : IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) c)
      (len : ch.length = 4) (layout : Chart Finset.univ Finset.univ ch)
      (takes : ∀ x, AtMostOne x → (∀ d ∈ ps, Sat x d) → ¬Sat x c → Both ch x) :
      Chain (c :: ps) (ch :: charts)

theorem matchedChain {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank, Chain cs bank := by
  induction run with
  | nil => exact ⟨[],Chain.empty⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,prefixBank⟩ := ih
    obtain ⟨ch,sz,shape,cover⟩ := lastChart pay
    exact ⟨ch::bank,Chain.add prefixBank pay sz shape cover⟩

theorem chronologicalTerminal
    (existence : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (ps : List C) (bank : List (List V)) (v : V) (u t : List V),
      ps.length ≤ 10 ∧ Chain ps bank ∧
      IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,true) : L)} ∧
      IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,false) : L)} ∧
      u.length=4 ∧ Chart Finset.univ Finset.univ u ∧ t.length=3 ∧
      Chart (Finset.univ.erase v.1) (Finset.univ.erase v.2) t ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x v=false → Both u x) ∧
      (∀ x,AtMostOne x → (∀ c∈ps,Sat x c) → x v=true → Both (v::t) x) := by
  obtain ⟨ps,run,sz,⟨v,o⟩,a,b⟩ := PEqualNP.Outside.L_meta_9246.RUP54.exact54.mp existence
  have units : IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,true) : L)} ∧
      IsRUP (PEqualNP.Outside.L_meta_9246.RUP54.db (PHP 5 4) ps) {((v,false) : L)} := by
    cases o
    · exact ⟨b,a⟩
    · exact ⟨a,b⟩
  obtain ⟨bank,paired⟩ := matchedChain run
  obtain ⟨u,ul,ug,up⟩ := lastChart units.1
  obtain ⟨t,tl,tg,take⟩ := fixedNegative v units.2
  refine ⟨ps,bank,v,u,t,sz,paired,units.1,units.2,ul,ug,tl,tg,?_,take⟩
  intro x hot pass off
  exact up x hot pass (by simp [Sat,off])


structure Slot where
  clause : C
  cells : List V

inductive Ledger : List Slot → Prop where
  | empty : Ledger []
  | put {xs : List Slot} {s : Slot} (older : Ledger xs) (width : s.cells.length = 4)
      (layout : Chart Finset.univ Finset.univ s.cells)
      (firstFailure : ∀ x, AtMostOne x → (∀ e ∈ xs, Sat x e.clause) →
        ¬ Sat x s.clause → Both s.cells x) : Ledger (xs ++ [s])

theorem emitSlots {ps : List C} {charts : List (List V)} (h : Chain ps charts) :
    ∃ xs : List Slot, Ledger xs ∧ xs.map Slot.clause = ps.reverse := by
  induction h with
  | empty => exact ⟨[],.empty,rfl⟩
  | @add ps charts c ch older step width layout firstFailure ih =>
    obtain ⟨xs,ledger,records⟩ := ih
    let s : Slot := ⟨c,ch⟩
    have next : Ledger (xs ++ [s]) := by
      apply Ledger.put ledger width layout
      intro x partials ok fail
      apply firstFailure x partials _ fail
      intro d hd
      have inMap : d ∈ xs.map Slot.clause := by rw [records]; simpa using hd
      obtain ⟨e,he,eq⟩ := List.mem_map.mp inMap
      exact eq ▸ ok e he
    exact ⟨xs ++ [s], next, by simp [s,records]⟩

theorem physicalSlots
    (ex : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (xs : List Slot) (v : V) (u t : List V),
      xs.length ≤ 10 ∧
      Ledger (xs ++ [⟨{(v,true)},u⟩, ⟨{(v,false)},v::t⟩]) := by
  obtain ⟨ps,bank,v,u,t,n,chain,_,_,ulen,ug,tlen,tg,up,down⟩ :=
    chronologicalTerminal ex
  obtain ⟨xs,ledger,records⟩ := emitSlots chain
  have len : xs.length = ps.length := by
    simpa using congrArg List.length records
  let pos : Slot := ⟨{(v,true)},u⟩
  let neg : Slot := ⟨{(v,false)},v::t⟩
  have passed (x : Xt) (h : ∀ e ∈ xs, Sat x e.clause) : ∀ c ∈ ps, Sat x c := by
    intro c hc
    have hm : c ∈ xs.map Slot.clause := by rw [records]; simpa using hc
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hm
    exact eq ▸ h e he
  have pp : Ledger (xs++[pos]) := by
    apply Ledger.put ledger ulen ug
    intro x partials ok fail
    apply up x partials (passed x ok)
    cases h : x v with
    | false => rfl
    | true => exact (fail ⟨(v,true),by simp [pos],h⟩).elim
  have nn : Ledger ((xs++[pos])++[neg]) := by
    apply Ledger.put pp (by simp [neg,tlen]) (show Chart _ _ (v::t) from
      ⟨Finset.mem_univ _, Finset.mem_univ _,tg⟩)
    intro x partials ok fail
    apply down x partials (passed x (fun e he => ok e (List.mem_append_left _ he)))
    cases h : x v with
    | true => rfl
    | false => exact (fail ⟨(v,false),by simp [neg],h⟩).elim
  refine ⟨xs,v,u,t,by omega,?_⟩
  simpa [pos,neg,List.append_assoc] using nn
def Owner (xs : List Slot) (x : Xt) : Prop :=
  ∃ (pre : List Slot) (slot : Slot) (post : List Slot), xs=pre++slot::post ∧
    (∀ e∈pre, Sat x e.clause) ∧ ¬Sat x slot.clause ∧ Both slot.cells x

theorem locateOwner {xs : List Slot} (log : Ledger xs) (x : Xt) (rowLegal : AtMostOne x) :
    (∀ s∈xs, Sat x s.clause) ∨ Owner xs x := by
  classical
  induction log with
  | empty => left; simp
  | @put xs s old width layout ready ih =>
    rcases ih with clean | ⟨pre,e,post,split,yes,no,cover⟩
    · by_cases hit : Sat x s.clause
      · left
        intro z hz
        rcases List.mem_append.mp hz with hx|he
        · exact clean z hx
        · have eq : z=s := by simpa using he
          exact eq.symm ▸ hit
      · exact Or.inr ⟨xs,s,[],rfl,clean,hit,ready x rowLegal clean hit⟩
    · right
      refine ⟨pre,e,post++[s],?_,yes,no,cover⟩
      simp [split,List.append_assoc]

theorem physicalOwners
    (ex : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (xs : List Slot) (v : V) (u t : List V),
      xs.length≤10 ∧
      ∀ x : Xt, AtMostOne x →
        Owner (xs ++ [⟨{(v,true)},u⟩,⟨{(v,false)},v::t⟩]) x := by
  obtain ⟨xs,v,u,t,len,log⟩ := physicalSlots ex
  refine ⟨xs,v,u,t,len,?_⟩
  intro x legal
  rcases locateOwner log x legal with allGood|owner
  · let a : Slot := ⟨{(v,true)},u⟩
    let b : Slot := ⟨{(v,false)},v::t⟩
    have hp : Sat x a.clause := allGood a (by simp [a])
    have hn : Sat x b.clause := allGood b (by simp [b])
    have p : x v=true := by simpa [Sat,a] using hp
    have n : x v=false := by simpa [Sat,b] using hn
    rw [p] at n
    contradiction
  · exact owner
end PEqualNP.Outside.L_meta_9246.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9246.ChartSymmetry

theorem extendPerm {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup)
    (hb : b.Nodup) (hl : a.length = b.length) :
    ∃ e : Equiv.Perm α, a.map (fun v => e v) = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨Equiv.refl α,rfl⟩
    | cons _ _ => simp at hl
  | cons v vs ih =>
    cases b with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨av,vsok⟩ := List.nodup_cons.mp ha
      obtain ⟨bw,wsok⟩ := List.nodup_cons.mp hb
      obtain ⟨e,tail⟩ := ih ws vsok wsok (by simpa using hl)
      refine ⟨e.trans (Equiv.swap (e v) w),?_⟩
      simp only [List.map_cons, Equiv.trans_apply, Equiv.swap_apply_left, List.cons.injEq,true_and]
      rw [←tail]
      apply List.map_congr_left
      intro t ht
      apply Equiv.swap_apply_of_ne_of_ne
      · intro bad
        exact av (e.injective bad ▸ ht)
      · intro bad
        exact bw (tail ▸ List.mem_map.mpr ⟨t,ht,bad⟩)

abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def cell (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) : V := (r v.1,c v.2)
def board (r : Equiv.Perm P) (c : Equiv.Perm H) : Equiv.Perm X where
  toFun x := fun p => c (x (r.symm p))
  invFun x := fun p => c.symm (x (r p))
  left_inv x := by funext p; simp
  right_inv x := by funext p; simp
def valid (x : X) := Function.Surjective x
def flag (x : X) (v : V) := x v.1=v.2
def doubled (x : X) (v : V) := ∃ q : P, q≠v.1 ∧ x q=v.2
def selected : List V → X → Prop
  | [],_ => False
  | v::vs,x => flag x v ∧ (doubled x v ∨ selected vs x)

theorem flag_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) (v : V) :
    flag (board r c x) (cell r c v) ↔ flag x v := by simp [flag,board,cell]

theorem double_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) (v : V) :
    doubled (board r c x) (cell r c v) ↔ doubled x v := by
  constructor
  · rintro ⟨q,ne,eq⟩
    refine ⟨r.symm q,?_,?_⟩
    · intro h
      exact ne (by simpa [cell] using congrArg r h)
    · exact c.injective eq
  · rintro ⟨q,ne,eq⟩
    exact ⟨r q,fun h => ne (r.injective h),by simp [board,cell,eq]⟩

theorem selected_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (xs : List V) (x : X) :
    selected (xs.map (cell r c)) (board r c x) ↔ selected xs x := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,selected,flag_transport,double_transport,ih]

theorem valid_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) :
    valid (board r c x) ↔ valid x := by
  constructor
  · intro h j
    obtain ⟨p,hp⟩ := h (c j)
    exact ⟨r.symm p,c.injective hp⟩
  · intro h j
    obtain ⟨p,hp⟩ := h (c.symm j)
    exact ⟨r p,by simp [board,hp]⟩
end PEqualNP.Outside.L_meta_9246.ChartSymmetry
namespace PEqualNP.Outside.L_meta_9246.ShortChart
open BoundedFamilies
abbrev B := Fin 5 → Option (Fin 4)
def value (x : B) (v : V) : Bool := decide (x v.1 = some v.2)
def blank (x : B) (p : Fin 5) := (x p).isNone
def repeated (x : B) (v : V) := (List.finRange 5).any (fun q => decide (q≠v.1) && value x (q,v.2))
def misses (x : B) := (List.finRange 5).any (blank x)
def captures (x : B) : List V → Bool
  | [] => misses x
  | v::vs => blank x v.1 || (value x v && (repeated x v || captures x vs))
def reduced (x : B) (a b c : V) := blank x a.1 || (value x a &&
    (repeated x a || blank x b.1 || (value x b && (repeated x b || blank x c.1 || value x c))))
def deck : List (Nat × List V) := [
(3,[(2,0),(0,1),(1,2),(3,3)]),
(2,[(2,1),(0,0),(1,2),(3,3)]),
(0,[(2,2),(0,3),(4,0),(1,1)]),
(0,[(2,3),(0,2),(1,1),(3,0)]),
(0,[(3,0),(0,1),(4,2),(1,3)]),
(0,[(3,1),(0,0),(1,2),(2,3)]),
(0,[(3,2),(0,3),(1,0),(2,1)]),
(0,[(3,3),(0,2),(1,0),(2,1)]),
(0,[(4,0),(0,1),(1,3),(2,2)]),
(0,[(4,1),(1,0),(0,2),(2,3)]),
(1,[(4,2),(0,3),(1,0),(2,1)]),
(0,[(4,3),(1,2),(3,1),(0,0)])]
def pivot : V := (2,0)
def prime : List V := [(0,0),(0,1),(1,1),(4,0),(4,1),(4,3)]
def covers (x : B) : Bool := deck.any (fun z =>
  captures x z.2 && (if z.1 = 1 then !(prime.any (value x))
     else if z.1 = 2 then !(value x pivot)
     else if z.1 = 3 then value x pivot else true))
def someH (n : Fin 5) : Option (Fin 4) := if h : n.val < 4 then some ⟨n.val,h⟩ else none
def five (a b c d e : Fin 5) : B := ![someH a,someH b,someH c,someH d,someH e]
def events : Array (Nat × List B × B) := #[
(2,[(five 0 0 2 3 2),(five 0 2 2 3 1),(five 0 3 2 1 2),(five 1 2 2 3 0),(five 2 1 2 0 2)],(five 0 0 2 0 0)),
(3,[(five 0 3 3 1 2),(five 0 3 3 2 1),(five 2 1 3 0 2),(five 2 2 3 1 0)],(five 0 1 3 0 0)),
(4,[(five 0 0 2 0 3),(five 0 1 2 0 3),(five 0 2 3 0 1),(five 1 0 2 0 3)],(five 1 2 2 0 3)),
(5,[(five 0 0 2 1 3),(five 0 0 3 1 2),(five 1 0 2 1 3),(five 2 1 0 1 2)],(five 2 0 0 1 3)),
(6,[(five 0 0 3 2 2),(five 0 2 3 2 1),(five 0 3 1 2 2),(five 1 2 3 2 0),(five 1 3 0 2 2)],(five 0 0 0 2 0)),
(7,[(five 0 3 1 3 2),(five 0 3 2 3 1),(five 1 3 0 3 2),(five 2 1 0 3 2),(five 2 2 1 3 0)],(five 0 1 0 3 0)),
(8,[(five 0 0 2 3 0),(five 0 0 3 2 0),(five 0 1 2 3 0),(five 1 0 2 3 0),(five 2 0 3 1 0)],(five 2 1 2 1 0)),
(9,[(five 0 0 2 3 1),(five 0 0 3 2 1),(five 1 0 2 3 1),(five 3 1 0 2 1)],(five 3 0 2 2 1)),
(11,[(five 0 3 1 2 3),(five 0 3 2 1 3),(five 1 3 0 2 3),(five 1 3 2 0 3),(five 1 4 2 0 3),(five 2 2 0 1 3)],(five 0 2 0 0 3))]
def acquired (j : Nat) (x : B) : Bool :=
  let z := deck[j]!
  captures x z.2 && (if z.1 = 1 then !(prime.any (value x)) else if z.1 = 2 then !(value x pivot)
    else if z.1 = 3 then value x pivot else true)
def eligible (x : B) := !(acquired 10 x)
def exclusive (j : Nat) (x : B) := (List.range 12).all (fun k => (k == j) == acquired k x)
def event (m : Fin 9) := events[m.val]!
def check (m : Fin 9) := let j := (event m).1
  let ss := (event m).2.1
  let y := (event m).2.2
  
  eligible y && !(acquired j y) && ss.all (exclusive j) &&
  (List.finRange 5).all (fun p => (List.finRange 4).all fun h =>
    ss.any fun x => value x (p,h) == value y (p,h))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem accepted : ∀ m, check m = true := by decide +kernel
theorem sameLit (m : Fin 9) (v : V) :
    ∃ x ∈ (event m).2.1, value x v = value (event m).2.2 v := by
  have h := accepted m
  rcases v with ⟨p,c⟩
  simp [check] at h
  aesop
theorem falseOnTarget (m : Fin 9) {cl : C}
    (own : ∀ x ∈ (event m).2.1, ¬Sat (value x) cl) : ¬Sat (value (event m).2.2) cl := by
  rintro ⟨l,mem,yes⟩
  obtain ⟨x,hx,matchesLit⟩ := sameLit m l.1
  exact own x hx ⟨l,mem,matchesLit.trans yes⟩
theorem cannotBeNext (m : Fin 9) {cl : C} (own : ∀ x ∈ (event m).2.1, ¬Sat (value x) cl)
    (sheet : ∀ y, eligible y = true → ¬Sat (value y) cl → acquired (event m).1 y = true) : False := by
  have h := accepted m
  simp [check] at h
  have alive : eligible (event m).2.2 = true := by aesop
  have out : acquired (event m).1 (event m).2.2 = false := by aesop
  have hit := sheet _ alive (falseOnTarget m own)
  rw [out] at hit
  contradiction
end PEqualNP.Outside.L_meta_9246.ShortChart
