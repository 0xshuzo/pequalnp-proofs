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

theorem commonCollision {A : Set Xt} {s : Val} (ag : Ag A s) (p q : Fin 6) (h : Fin 5)
    (neq : p ≠ q) (bad : ¬Safe s {((p,h),false),((q,h),false)}) :
    ((∀ x∈A, x (p,h)=true) ∧ ∃ x∈A, x (q,h)=true) ∨
    ((∀ x∈A, x (q,h)=true) ∧ ∃ x∈A, x (p,h)=true) := by
  classical
  have hp : ¬ Holds s ((p,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have hq : ¬ Holds s ((q,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have sometimes (r : Fin 6) (hn : ¬ Holds s ((r,h),false)) : ∃ x∈A,x (r,h)=true := by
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

theorem paidPivot {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty)
    (rows : ∀ x∈A,∀ p : Fin 6, ∃ h : Fin 5, x (p,h)=true)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ p q : Fin 6, p ≠ q ∧ ∃ h : Fin 5,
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
def Twin (x : Xt) (p : Fin 6) (h : Fin 5) : Prop :=
  ∃ q : Fin 6, q≠p ∧ x (q,h)=true
def Captured : List V → Xt → Prop
  | [],_ => False
  | (p,h)::rest,x => x (p,h)=true ∧ (Twin x p h ∨ Captured rest x)
def Chart : Finset (Fin 6) → Finset (Fin 5) → List V → Prop
  | _,_,[] => True
  | P,H,(p,h)::rest => p∈P ∧ h∈H ∧ Chart (P.erase p) (H.erase h) rest

theorem paidChartAux {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    (fuel : Nat) (P : Finset (Fin 6)) (H : Finset (Fin 5)) (A : Set Xt)
    (room : H.card≤fuel)
    (rows : ∀ x∈A,∀ p : Fin 6,∃ h : Fin 5,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k)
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
      have used (y : Xt) (hy : y∈B) (a : Fin 6) (b : Fin 5)
          (hit : y (a,b)=true) (collision : Twin y a b) : b≠h := by
        rintro rfl
        obtain ⟨r,ra,yr⟩ := collision
        by_cases eq : a=p
        · exact hy.2 ⟨r,fun rp => ra (rp.trans eq.symm),yr⟩
        · exact hy.2 ⟨a,eq,hit⟩
      have newPorts (y : Xt) (hy : y∈B) (a : Fin 6) (b : Fin 5)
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

theorem paidChart {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    {A : Set Xt} (rows : ∀ x∈A,∀ p : Fin 6,∃ h : Fin 5,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ ch, Chart Finset.univ Finset.univ ch ∧ ∀ x∈A,Captured ch x :=
  paidChartAux step 5 _ _ A (by decide) rows unique survive miss (by simp)

def OneHot (x : Xt) : Prop :=
  (∀ p : Fin 6,∃ h : Fin 5,x (p,h)=true) ∧
  ∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k

theorem chargedCharts {cs : List C} (run : IsRUPRun (PHP 6 5) cs) :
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

theorem physicalCharts {cs : List C} (run : IsRUPRun (PHP 6 5) cs)
    (ending : (∅:C)∈cs) : ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → ∃ ch∈bank,Captured ch x := by
  obtain ⟨bank,cost,legal,cov⟩ := chargedCharts run
  exact ⟨bank,cost,legal,fun x hot => cov x hot ⟨∅,ending,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def Absent (x : Xt) (p : Fin 6) : Prop := ∀ h : Fin 5,x (p,h) ≠ true
def Both : List V → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (p,h)::rest,x => Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Both rest x))

theorem partialPivot {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    (P : Finset (Fin 6)) (H : Finset (Fin 5)) (pn : P.Nonempty) (hn : H.Nonempty)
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
        have unknown {t : Fin 5} {u : Xt} (hu : u∈A) (atT : u (p,t)=true) : s (p,t)=none := by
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
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

theorem mixedAux {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    (n : Nat) (P : Finset (Fin 6)) (H : Finset (Fin 5)) (A : Set Xt)
    (eqn : H.card=n) (room : H.card ≤ P.card)
    (unique : ∀ x∈A,∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k)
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
    have hot : ∀ p : Fin 6,∃ h : Fin 5,x (p,h)=true := by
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
    have pa (y : Xt) (hy : y∈B) (q : Fin 6) (g : Fin 5) (me : q∈P.erase p)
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
  ∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k

theorem mixedCharts {cs : List C} (run : IsRUPRun (PHP 6 5) cs) :
    ∃ bank : List (List V),bank.length=cs.length ∧
      (∀ ch∈bank,ch.length=5 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x,AtMostOne x → (∃ c∈cs,¬Sat x c) → ∃ ch∈bank,Both ch x := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,len,legal,owns⟩ := ih
    let A : Set Xt := {x | AtMostOne x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,sz,ok,cov⟩ := mixedAux pay 5 Finset.univ Finset.univ A (by decide) (by decide)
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

theorem mixedPhysical {cs : List C} (run : IsRUPRun (PHP 6 5) cs) (ending : (∅:C)∈cs) :
    ∃ bank : List (List V),bank.length=cs.length ∧
      (∀ ch∈bank,ch.length=5 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x,AtMostOne x → ∃ ch∈bank,Both ch x := by
  obtain ⟨b,n,ok,c⟩ := mixedCharts run
  exact ⟨b,n,ok,fun x h => c x h ⟨∅,ending,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search
theorem firstPhysical {cs : List C} (run : IsRUPRun (PHP 6 5) cs) :
    cs=[] ∨ ∃ first : C, IsRUP (PHP 6 5) first ∧
    ∃ rest : List (List V), rest.length+1=cs.length ∧
      (∀ ch∈rest,ch.length=5 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x,AtMostOne x → Sat x first → (∃ c∈cs,¬Sat x c) →
        ∃ ch∈rest,Both ch x := by
  classical
  induction run with
  | nil => exact Or.inl rfl
  | @learn xs c older pay ih =>
    right
    rcases ih with eq|⟨f,raw,rest,len,legal,owns⟩
    · subst xs
      refine ⟨c,?_,[],rfl,by simp,?_⟩
      · simpa using pay
      · intro x hot good loss
        obtain ⟨d,hd,bad⟩ := loss
        simp only [List.mem_singleton] at hd
        exact (bad (hd.symm ▸ good)).elim
    · let A : Set Xt := {x | AtMostOne x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
      obtain ⟨ch,sz,ok,cov⟩ := mixedAux pay 5 Finset.univ Finset.univ A (by decide) (by decide)
        (fun y hy => hy.1) (fun d hd y hy => hy.2.1 d hd) (fun y hy => hy.2.2)
        (by simp) (by simp) (by simp)
      refine ⟨f,raw,ch::rest,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact ⟨sz,ok⟩
        · exact legal _ h
      · intro y hot good loss
        by_cases earlier : ∃ d∈xs,¬Sat y d
        · obtain ⟨u,hu,yes⟩ := owns y hot good earlier
          exact ⟨u,List.mem_cons_of_mem _ hu,yes⟩
        · have keep : ∀ d∈xs, Sat y d := by
            intro d hd
            by_contra bad
            exact earlier ⟨d,hd,bad⟩
          obtain ⟨d,mem,bad⟩ := loss
          rcases List.mem_cons.mp mem with rfl|q
          · exact ⟨ch,List.mem_cons_self,cov y ⟨hot,keep,bad⟩⟩
          · exact (bad (keep _ q)).elim
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search
theorem tailCharts (earlier added : List C)
    (run : IsRUPRun (PHP 6 5) (added ++ earlier)) :
    ∃ bank : List (List V), bank.length = added.length ∧
      (∀ ch∈bank, ch.length=5 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x, AtMostOne x → (∀ d∈earlier, Sat x d) →
        (∃ c∈added, ¬Sat x c) → ∃ ch∈bank, Both ch x := by
  classical
  induction added with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons c added ih =>
    cases run with
    | learn older pay =>
      obtain ⟨bank,cost,legal,cover⟩ := ih older
      let A : Set Xt := {x | AtMostOne x ∧ (∀ d∈added ++ earlier,Sat x d) ∧ ¬Sat x c}
      obtain ⟨ch,sz,ok,owns⟩ := mixedAux pay 5 Finset.univ Finset.univ A (by decide) (by decide)
        (fun x m=>m.1) (fun d hd x m=>m.2.1 d hd) (fun x m=>m.2.2) (by simp) (by simp) (by simp)
      refine ⟨ch::bank,by simp [cost],?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|q
        · exact ⟨sz,ok⟩
        · exact legal _ q
      · intro x hot initial loss
        by_cases bad : ∃ d∈added, ¬Sat x d
        · obtain ⟨u,hu,catchU⟩ := cover x hot initial bad
          exact ⟨u,List.mem_cons_of_mem _ hu,catchU⟩
        · have live : ∀ d∈added, Sat x d := by
            intro d hd
            by_contra h
            exact bad ⟨d,hd,h⟩
          obtain ⟨d,dm,fail⟩ := loss
          rcases List.mem_cons.mp dm with rfl|od
          · refine ⟨ch,List.mem_cons_self,owns x ⟨hot,?_,fail⟩⟩
            intro e he
            rcases List.mem_append.mp he with a|b
            · exact live e a
            · exact initial e b
          · exact (fail (live d od)).elim

theorem firstTwoPaid {a b : C} {later : List C}
    (physical : IsRUPRun (PHP 6 5) (later ++ [b,a]))
    (ending : (∅ : C) ∈ later ++ [b,a]) :
    ∃ bank : List (List V), bank.length = later.length ∧
      (∀ ch∈bank, ch.length=5 ∧ Chart Finset.univ Finset.univ ch) ∧
      ∀ x, AtMostOne x → ¬Sat x a ∨ ¬Sat x b ∨ ∃ ch∈bank, Both ch x := by
  classical
  obtain ⟨bank,cost,legal,cover⟩ := tailCharts [b,a] later physical
  refine ⟨bank,cost,legal,?_⟩
  intro x hot
  by_cases A : Sat x a
  · by_cases B : Sat x b
    · right; right
      have initial : ∀ d∈[b,a], Sat x d := by
        intro d hd
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
        rcases hd with rfl|rfl
        · exact B
        · exact A
      apply cover x hot initial
      rcases List.mem_append.mp ending with q|q
      · exact ⟨∅,q,by simp [Sat]⟩
      · have h := initial ∅ q
        exact False.elim (by simpa [Sat] using h)
    · exact Or.inr (Or.inl B)
  · exact Or.inl A

end PEqualNP.Outside.L_meta_9471.BoundedFamilies
