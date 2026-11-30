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

theorem allPivot {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    (H : Finset (Fin 5)) (hn : H.Nonempty)
    (A : Set Xt) (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (fixed : ∀ h, h∉H → ∀ x∈A,∀ y∈A,∀ q : Fin 6,x (q,h)=y (q,h))
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → h∈H) :
    ∃ p,∃ h∈H,∀ x∈A, Absent x p ∨ x (p,h)=true := by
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
      by_cases hit : ∃ h,∃ y∈A, y (p,h)=true
      · obtain ⟨h,y,hy,e⟩ := hit
        have hv : h∈H := by
          by_contra outside
          exact lost h ((fixed h outside x hx y hy p).trans e)
        refine ⟨p,h,hv,?_⟩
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
        exact ⟨p,h,hh,fun y hy => Or.inl (fun t e => hit ⟨t,y,hy,e⟩)⟩
    · rcases commonCollision ag p q h neq bad with ⟨common,x,hx,other⟩|⟨common,x,hx,other⟩
      · have port := ports x hx p h (common x hx) ⟨q,Ne.symm neq,other⟩
        exact ⟨p,h,port,fun y hy => Or.inr (common y hy)⟩
      · have port := ports x hx q h (common x hx) ⟨p,neq,other⟩
        exact ⟨q,h,port,fun y hy => Or.inr (common y hy)⟩
  · obtain ⟨h,hh⟩ := hn
    exact ⟨0,h,hh,fun x hx => (ne ⟨x,hx⟩).elim⟩

def HoleChart : Finset (Fin 5) → List V → Prop
  | _, [] => True
  | H, (_,h)::ch => h ∈ H ∧ HoleChart (H.erase h) ch

theorem allAux {prior : List C} {c : C} (step : IsRUP (PHP 6 5 ∪ {q | q∈prior}) c)
    (n : Nat) (H : Finset (Fin 5)) (A : Set Xt) (eqn : H.card=n)
    (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (fixed : ∀ h, h∉H → ∀ x∈A,∀ y∈A,∀ q : Fin 6,x (q,h)=y (q,h))
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → h∈H) :
    ∃ ch, ch.length=n ∧ HoleChart H ch ∧ ∀ x∈A,Both ch x := by
  classical
  induction n generalizing H A with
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
    have use := (ports x hx p h (common x rfl) ⟨q,Ne.symm neq,yq⟩)
    have pos := Finset.card_pos.mpr ⟨h,use⟩
    omega
  | succ n ih =>
    have hh : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,h,memH,test⟩ := allPivot step H hh A surv miss fixed ports
    let B : Set Xt := {x | x∈A ∧ x (p,h)=true ∧ ¬Twin x p h}
    have cc := Finset.card_erase_of_mem memH
    have col (x : Xt) (hx : x∈B) (q : Fin 6) : x (q,h)=decide (q=p) := by
      by_cases e : q=p
      · subst q
        simpa using hx.2.1
      · simp only [e, decide_false]
        cases v : x (q,h) with
        | false => rfl
        | true => exact False.elim (hx.2.2 ⟨q,e,v⟩)
    obtain ⟨ch,len,legal,cover⟩ := ih (H.erase h) B (by omega)
      (fun d hd y hy => surv d hd y hy.1) (fun y hy => miss y hy.1) (by
        intro k hk x hx y hy q
        by_cases e : k=h
        · subst k
          exact (col x hx q).trans (col y hy q).symm
        · exact fixed k (fun m => hk (Finset.mem_erase.mpr ⟨e,m⟩)) x hx.1 y hy.1 q) (by
        intro x hx q g fq tw
        refine Finset.mem_erase.mpr ⟨?_,ports x hx.1 q g fq tw⟩
        rintro rfl
        have qp : q=p := by
          by_contra ne
          exact hx.2.2 ⟨q,ne,fq⟩
        subst q
        exact hx.2.2 tw)
    refine ⟨(p,h)::ch,by simp [len],⟨memH,legal⟩,?_⟩
    intro y hy
    rcases test y hy with absent|hit
    · exact Or.inl absent
    · by_cases twin : Twin y p h
      · exact Or.inr ⟨hit,Or.inl twin⟩
      · exact Or.inr ⟨hit,Or.inr (cover y ⟨hy,hit,twin⟩)⟩

def Account : List C → List (List V) → Prop
  | [], [] => True
  | c::cs, ch::chs => ch.length=5 ∧ HoleChart Finset.univ ch ∧
      (∀ x : Xt, (∀ d∈cs, Sat x d) → ¬Sat x c → Both ch x) ∧ Account cs chs
  | _, _ => False

theorem physicalAccount {cs : List C} (run : IsRUPRun (PHP 6 5) cs) :
    ∃ bank : List (List V), bank.length=cs.length ∧ Account cs bank := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,trivial⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,len,rest⟩ := ih
    let A : Set Xt := {x | (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,sz,ok,cov⟩ := allAux pay 5 Finset.univ A (by decide)
      (fun d hd y hy => hy.1 d hd) (fun y hy => hy.2) (by simp) (by simp)
    exact ⟨ch::bank,by simp [len],sz,ok,fun x sat miss => cov x ⟨sat,miss⟩,rest⟩
def Thin (x : Xt) := ∀ p : Fin 6,∀ h k : Fin 5,x (p,h)=true → x (p,k)=true → h=k
def Occupied (P : Finset (Fin 6)) (H : Finset (Fin 5)) (x : Xt) :=
  ∀ p, p∉P → ∃ h, h∉H ∧ x (p,h)=true
def SameFirst (P : Finset (Fin 6)) (a b : List V) : Prop :=
  ∀ v t, a=v::t → v.1∈P → ∃ u, b=v::u

theorem normalize (a : List V) (P : Finset (Fin 6)) (H : Finset (Fin 5))
    (legal : HoleChart H a) (room : H.card ≤ P.card) :
    ∃ b : List V, b.length = a.length ∧ Chart P H b ∧ SameFirst P a b ∧
      ∀ x, Thin x → Occupied P H x → Both a x → Both b x := by
  classical
  induction a generalizing P H with
  | nil => exact ⟨[],rfl,trivial,by simp [SameFirst],fun _ _ _ h => h⟩
  | cons v t ih =>
    rcases v with ⟨p,h⟩
    obtain ⟨hh,lt⟩ := legal
    have cp := Finset.card_erase_of_mem hh
    have nonempty : P.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr ⟨h,hh⟩) room)
    obtain ⟨other,otherP⟩ := nonempty
    let q := if p∈P then p else other
    have hq : q∈P := by by_cases e : p∈P <;> simp [q,e,otherP]
    have cq := Finset.card_erase_of_mem hq
    obtain ⟨b,len,leg,_,owns⟩ := ih (P.erase q) (H.erase h) lt (by omega)
    refine ⟨(q,h)::b,by simp [len],⟨hq,hh,leg⟩,?_,?_⟩
    · intro v rest eq vp
      have e : (p,h) = v := (List.cons.inj eq).1
      subst v
      have hp : p∈P := vp
      exact ⟨b,by simp [q,hp]⟩
    · intro x thin occ hit
      by_cases hp : p∈P
      · have eq : q=p := if_pos hp
        rw [eq] at owns ⊢
        rcases hit with ab|⟨yes,tw|nxt⟩
        · exact Or.inl ab
        · exact Or.inr ⟨yes,Or.inl tw⟩
        · apply Or.inr
          refine ⟨yes,Or.inr (owns x thin ?_ nxt)⟩
          intro r hr
          by_cases e : r=p
          · subst r
            exact ⟨h,Finset.notMem_erase _ _,yes⟩
          · have out : r∉P := fun hrP => hr (Finset.mem_erase.mpr ⟨e,hrP⟩)
            obtain ⟨g,hg,on⟩ := occ r out
            exact ⟨g,fun z => hg (Finset.mem_erase.mp z).2,on⟩
      · obtain ⟨g,hg,on⟩ := occ p hp
        rcases hit with ab|⟨yes,_⟩
        · exact False.elim (ab g on)
        · have eq := thin p g h on yes
          exact False.elim (hg (eq.symm ▸ hh))

theorem firstNormalized (v : V) (t : List V) (legal : HoleChart Finset.univ (v::t)) :
    ∃ u, u.length=t.length ∧ Chart Finset.univ Finset.univ (v::u) ∧
      ∀ x,Thin x → Both (v::t) x → Both (v::u) x := by
  obtain ⟨b,len,ok,first,h⟩ := normalize (v::t) Finset.univ _ legal (by decide)
  obtain ⟨u,rfl⟩ := first v t rfl (Finset.mem_univ _)
  refine ⟨u,by simpa using len,ok,fun x thin hit => h x thin (by simp [Occupied]) hit⟩

def JointAccount : List C → Prop
  | [] => True
  | c::cs => (∃ v : V, ∃ full matching : List V, full.length=4 ∧ matching.length=4 ∧
      HoleChart Finset.univ (v::full) ∧ Chart Finset.univ Finset.univ (v::matching) ∧
      ∀ x : Xt, (∀ d∈cs,Sat x d) → ¬Sat x c →
        Both (v::full) x ∧ (Thin x → Both (v::matching) x)) ∧ JointAccount cs

theorem joinAccount {cs : List C} {bank : List (List V)} (h : Account cs bank) :
    JointAccount cs := by
  induction cs generalizing bank with
  | nil => trivial
  | cons c cs ih =>
    cases bank with
    | nil => exact False.elim h
    | cons t ts =>
      obtain ⟨len,ok,owns,rest⟩ := h
      refine ⟨?_,ih rest⟩
      cases t with
      | nil => simp at len
      | cons v t =>
        obtain ⟨u,ul,ug,cov⟩ := firstNormalized v t ok
        refine ⟨v,t,u,by simpa using len,?_,ok,ug,?_⟩
        · simpa [ul] using len
        · intro x sat miss
          exact ⟨owns x sat miss,fun thin => cov x thin (owns x sat miss)⟩

theorem physicalJoint {cs : List C} (run : IsRUPRun (PHP 6 5) cs) : JointAccount cs := by
  obtain ⟨bank,_,acc⟩ := physicalAccount run
  exact joinAccount acc
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
