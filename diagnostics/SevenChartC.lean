import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies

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
end PEqualNP.Outside.L_meta_9248.BoundedFamilies
namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def Absent (x : Xt) (p : Fin 5) : Prop := ∀ h : Fin 4,x (p,h) ≠ true
def Both : List V → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (p,h)::rest,x => Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Both rest x))

theorem useHead {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (H : Finset (Fin 4)) (hn : H.Nonempty)
    (A : Set Xt) (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (fixed : ∀ h, h∉H → ∀ x∈A,∀ y∈A,∀ q : Fin 5,x (q,h)=y (q,h))
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → h∈H) :
    ∃ p,∃ h∈H,(∀ x∈A, x (p,h)=true) ∨ (∀ x∈A, ∀ j, x (p,j)=true → j=h) := by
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
        refine ⟨p,h,hv,Or.inr ?_⟩
        have unknown {t : Fin 4} {u : Xt} (hu : u∈A) (atT : u (p,t)=true) : s (p,t)=none := by
          apply unknown_of_neither (l:=((p,t),true))
          · intro b
            exact lost t ((ag _).1 b x hx)
          · intro b
            have n := (ag _).1 b u hu
            change u (p,t)=false at n
            rw [atT] at n
            contradiction
        intro u hu t et
        by_contra eq
        exact bad (Or.inr ⟨((p,t),true),Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,
          ((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
          by simp [eq],unknown hu et,unknown hy e⟩)
      · obtain ⟨h,hh⟩ := hn
        exact ⟨p,h,hh,Or.inr (fun y hy t e => (hit ⟨t,y,hy,e⟩).elim)⟩
    · rcases commonCollision ag p q h neq bad with ⟨common,x,hx,other⟩|⟨common,x,hx,other⟩
      · have port := ports x hx p h (common x hx) ⟨q,Ne.symm neq,other⟩
        exact ⟨p,h,port,Or.inl common⟩
      · have port := ports x hx q h (common x hx) ⟨p,neq,other⟩
        exact ⟨q,h,port,Or.inl common⟩
  · obtain ⟨h,hh⟩ := hn
    exact ⟨0,h,hh,Or.inl (fun x hx => (ne ⟨x,hx⟩).elim)⟩


def Eligible (b : Bool) (v : V) (x : Xt) : Prop :=
  if b then x v=true else ∀ j,x (v.1,j)=true → j=v.2
def Marked : List (Bool × V) → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (b,(p,h))::rest,x => Eligible b (p,h) x ∧
    (Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Marked rest x)))

theorem gate {b : Bool} {x : Xt} {p h} (ok : Eligible b (p,h) x) : Absent x p ∨ x (p,h)=true := by
  classical
  cases b with
  | true => exact Or.inr (show x (p,h)=true from ok)
  | false =>
    by_cases hab : Absent x p
    · exact Or.inl hab
    · obtain ⟨j,hj⟩ : ∃ j,x (p,j)=true := by simpa [Absent] using hab
      have eq : j=h := (show ∀ k,x (p,k)=true → k=h from ok) j hj
      exact Or.inr (eq ▸ hj)
def HoleChart : Finset (Fin 4) → List V → Prop
  | _, [] => True
  | H, (_,h)::ch => h ∈ H ∧ HoleChart (H.erase h) ch

theorem markedAux {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (n : Nat) (H : Finset (Fin 4)) (A : Set Xt) (eqn : H.card=n)
    (surv : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (fixed : ∀ h, h∉H → ∀ x∈A,∀ y∈A,∀ q : Fin 5,x (q,h)=y (q,h))
    (ports : ∀ x∈A,∀ p h,x (p,h)=true → Twin x p h → h∈H) :
    ∃ ch : List (Bool × V), ch.length=n ∧ HoleChart H (ch.map Prod.snd) ∧ ∀ x∈A,Marked ch x := by
  classical
  induction n generalizing H A with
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
    have use := (ports x hx p h (common x rfl) ⟨q,Ne.symm neq,yq⟩)
    have pos := Finset.card_pos.mpr ⟨h,use⟩
    omega
  | succ n ih =>
    have hh : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,h,memH,test⟩ := useHead step H hh A surv miss fixed ports
    have mode : ∃ b : Bool, ∀ x∈A,Eligible b (p,h) x := by
      rcases test with a|d
      · exact ⟨true,a⟩
      · exact ⟨false,d⟩
    obtain ⟨b,on⟩ := mode
    let B : Set Xt := {x | x∈A ∧ x (p,h)=true ∧ ¬Twin x p h}
    have cc := Finset.card_erase_of_mem memH
    have col (x : Xt) (hx : x∈B) (q : Fin 5) : x (q,h)=decide (q=p) := by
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
    refine ⟨(b,(p,h))::ch,by simp [len],⟨memH,legal⟩,?_⟩
    intro y hy
    refine ⟨on y hy,?_⟩
    rcases gate (on y hy) with absent|hit
    · exact Or.inl absent
    · by_cases twin : Twin y p h
      · exact Or.inr ⟨hit,Or.inl twin⟩
      · exact Or.inr ⟨hit,Or.inr (cover y ⟨hy,hit,twin⟩)⟩

def ModeAccount : List C → List (List (Bool × V)) → Prop
  | [], [] => True
  | c::cs, ch::chs => ch.length=4 ∧ HoleChart Finset.univ (ch.map Prod.snd) ∧
      (∀ x : Xt, (∀ d∈cs, Sat x d) → ¬Sat x c → Marked ch x) ∧ ModeAccount cs chs
  | _, _ => False

theorem physicalModeAccount {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank : List (List (Bool × V)), bank.length=cs.length ∧ ModeAccount cs bank := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,trivial⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,len,rest⟩ := ih
    let A : Set Xt := {x | (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,sz,ok,cov⟩ := markedAux pay 4 Finset.univ A (by decide)
      (fun d hd y hy => hy.1 d hd) (fun y hy => hy.2) (by simp) (by simp)
    exact ⟨ch::bank,by simp [len],sz,ok,fun x sat miss => cov x ⟨sat,miss⟩,rest⟩
end PEqualNP.Outside.L_meta_9248.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search
def named (bank : List (List (Bool×V))) (b : Bool) (v : V) : Prop :=
  ∃ tail,(b,v)::tail ∈ bank

theorem extractTag {cs : List C} {bank : List (List (Bool×V))} (ok : ModeAccount cs bank) (x : Xt)
    (loss : ∃ c∈cs,¬Sat x c) : ∃ b v,named bank b v ∧ Eligible b v x := by
  classical
  induction cs generalizing bank with
  | nil => simp at loss
  | cons c cs ih =>
    cases bank with
    | nil => exact False.elim ok
    | cons ch tail =>
      obtain ⟨len,leg,own,rest⟩ := ok
      by_cases earlier : ∃ d∈cs,¬Sat x d
      · obtain ⟨b,v,⟨t,mem⟩,e⟩ := ih rest earlier
        exact ⟨b,v,⟨t,List.mem_cons_of_mem _ mem⟩,e⟩
      · have prev : ∀ d∈cs,Sat x d := by
          intro d hd
          by_contra gone
          exact earlier ⟨d,hd,gone⟩
        obtain ⟨d,hd,fail⟩ := loss
        rcases List.mem_cons.mp hd with eq|again
        · subst d
          have pay := own x prev fail
          cases ch with
          | nil => simp at len
          | cons h t =>
            rcases h with ⟨b,p,k⟩
            exact ⟨b,(p,k),⟨t,List.mem_cons_self⟩,pay.1⟩
        · exact False.elim (earlier ⟨d,again,fail⟩)

theorem fiveOnRow (heads : Bool → V → Prop)
    (cover : ∀ x : Xt,∃ b v,heads b v ∧ Eligible b v x) :
    ∃ p h,heads false (p,h) ∧ ∀ j,j≠h → heads true (p,j) := by
  classical
  let x : Xt := fun v => decide (¬heads true v)
  obtain ⟨b,⟨p,h⟩,hit,on⟩ := cover x
  cases b with
  | true =>
    have k : x (p,h)=true := on
    simp [x,hit] at k
  | false =>
    refine ⟨p,h,hit,?_⟩
    intro j ne
    by_contra no
    have one : x (p,j)=true := by simp [x,no]
    exact ne ((show ∀ k,x (p,k)=true → k=h from on) j one)

theorem ledgerRow {cs : List C} (run : IsRUPRun (PHP 5 4) cs) (ending : (∅:C)∈cs) :
    ∃ bank,bank.length=cs.length ∧ ModeAccount cs bank ∧
      ∃ p h,named bank false (p,h) ∧ ∀ j,j≠h → named bank true (p,j) := by
  obtain ⟨bank,len,ok⟩ := physicalModeAccount run
  exact ⟨bank,len,ok,fiveOnRow (named bank) (fun x => extractTag ok x ⟨∅,ending,by simp [Sat]⟩)⟩
end PEqualNP.Outside.L_meta_9248.BoundedFamilies

namespace RUP9248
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

theorem clean65 : ¬conflict (PHP 5 4) ∅ := by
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
    obtain ⟨ps,prev,lim,more⟩ := pairPrefix clean65 run member
    exact ⟨ps,prev,by omega,more⟩
  · rintro ⟨ps,run,lim,l,one,two⟩
    exact ⟨_,pairSuffices run l one two,by simp,by simp only [List.length_cons]; omega⟩

end RUP9248
namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
theorem negativeMarked {prior : List C} (v : V)
    (step : IsRUP (PHP 5 4 ∪ {d | d ∈ prior}) {((v,false) : L)}) :
    ∃ t : List (Bool×V), t.length=3 ∧ HoleChart Finset.univ (v::t.map Prod.snd) ∧
      ∀ x, (∀ c∈prior, Sat x c) → x v=true → Marked ((true,v)::t) x := by
  classical
  rcases v with ⟨p,h⟩
  let H := (Finset.univ : Finset (Fin 4)).erase h
  let A : Set Xt := {x | (∀ d∈prior, Sat x d) ∧ x (p,h)=true ∧ ¬Twin x p h}
  have col (x : Xt) (hx : x ∈ A) (q : Fin 5) : x (q,h)=decide (q=p) := by
    by_cases e : q=p
    · subst q
      simpa using hx.2.1
    · simp only [e,decide_false]
      cases en : x (q,h) with
      | false => rfl
      | true => exact False.elim (hx.2.2 ⟨q,e,en⟩)
  obtain ⟨t,tl,leg,cov⟩ := markedAux step 3 H A (by simp [H,Finset.card_erase_of_mem])
    (fun d hd x hx => hx.1 d hd)
    (fun x hx => by simp [Sat,hx.2.1]) (by
      intro j hj x hx y hy q
      have eq : j=h := by
        by_contra ne
        exact hj (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
      subst j
      exact (col x hx q).trans (col y hy q).symm) (by
      intro x hx q g hit tw
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rintro rfl
      have qp : q=p := by
        by_contra ne
        exact hx.2.2 ⟨q,ne,hit⟩
      subst q
      exact hx.2.2 tw)
  refine ⟨t,tl,⟨Finset.mem_univ _,leg⟩,?_⟩
  intro x prev yes
  refine ⟨yes,?_⟩
  by_cases tw : Twin x p h
  · exact Or.inr ⟨yes,Or.inl tw⟩
  · exact Or.inr ⟨yes,Or.inr (cov x ⟨prev,yes,tw⟩)⟩

theorem signedMarked (can : ∃ cs : List C,IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (ps : List C) (bank : List (List (Bool×V))) (v : V) (a t : List (Bool×V)),IsRUPRun (PHP 5 4) ps ∧ ps.length≤10 ∧ bank.length=ps.length ∧
      ModeAccount ps bank ∧ a.length=4 ∧ HoleChart Finset.univ (a.map Prod.snd) ∧ t.length=3 ∧
      HoleChart Finset.univ (v::t.map Prod.snd) ∧ ∀ x : Xt,
      (∃ c∈ps,¬Sat x c) ∨
      (x v=false ∧ Marked a x) ∨ (x v=true ∧ Marked ((true,v)::t) x) := by
  classical
  obtain ⟨ps,run,len,⟨v,o⟩,f,g⟩ := RUP9248.exact54.mp can
  have both : IsRUP (RUP9248.db (PHP 5 4) ps) {((v,true) : L)} ∧
      IsRUP (RUP9248.db (PHP 5 4) ps) {((v,false) : L)} := by
    cases o <;> first | exact ⟨g,f⟩ | exact ⟨f,g⟩
  obtain ⟨bank,sz,k⟩ := physicalModeAccount run
  obtain ⟨t,szn,neg,n⟩ := negativeMarked v both.2
  let S : Set Xt := {x | (∀ c∈ps,Sat x c) ∧ x v=false}
  obtain ⟨a,szp,pos,p⟩ := markedAux both.1 4 Finset.univ S (by decide)
    (fun c hc x hx => hx.1 c hc) (fun x hx => by simp [Sat,hx.2]) (by simp) (by simp)
  refine ⟨ps,bank,v,a,t,run,len,sz,k,szp,pos,szn,neg,?_⟩
  intro x
  by_cases lost : ∃ c∈ps,¬Sat x c
  · exact Or.inl lost
  · have live : ∀ d∈ps,Sat x d := by
      intro d hd
      by_contra no
      exact lost ⟨d,hd,no⟩
    cases oh : x v with
    | false => exact Or.inr (Or.inl ⟨rfl,p x ⟨live,oh⟩⟩)
    | true => exact Or.inr (Or.inr ⟨rfl,n x live oh⟩)
theorem someFail {cs : List C} {bs : List (List (Bool×V))} (account : ModeAccount cs bs)
    (x : Xt) (bad : ∃ c∈cs, ¬Sat x c) :
    ∃ c w, (c,w)∈cs.zip bs ∧ ¬Sat x c ∧ Marked w x := by
  induction cs generalizing bs with
  | nil => obtain ⟨d,hd,_⟩ := bad; simp at hd
  | cons c cs ih =>
    cases bs with
    | nil => exact False.elim account
    | cons w ws =>
      by_cases old : ∃ d∈cs, ¬Sat x d
      · obtain ⟨d,v,mem,ds,mk⟩ := ih account.2.2.2 old
        exact ⟨d,v,List.mem_cons_of_mem _ mem,ds,mk⟩
      · have clean : ∀ d∈cs, Sat x d := by
          intro d hd
          by_contra no
          exact old ⟨d,hd,no⟩
        have no : ¬Sat x c := by
          obtain ⟨d,mem,fail⟩ := bad
          rcases List.mem_cons.mp mem with eq|prior
          · simpa [eq] using fail
          · exact False.elim (fail (clean d prior))
        exact ⟨c,w,List.mem_cons_self,no,account.2.2.1 x clean no⟩

theorem oneRawPerSlot (can : ∃ cs : List C, IsRUPRun (PHP 5 4) cs ∧ (∅:C)∈cs ∧ cs.length≤12) :
    ∃ (ps : List C) (bank : List (List (Bool×V))) (v : V) (a t : List (Bool×V)),
      IsRUPRun (PHP 5 4) ps ∧ ps.length≤10 ∧ bank.length=ps.length ∧ ModeAccount ps bank ∧
      a.length=4 ∧ HoleChart Finset.univ (a.map Prod.snd) ∧ t.length=3 ∧
      HoleChart Finset.univ (v::t.map Prod.snd) ∧ ∀ x : Xt,
      (∃ c w, (c,w)∈ps.zip bank ∧ ¬Sat x c ∧ Marked w x) ∨
      ((∀ c∈ps,Sat x c) ∧ ((x v=false ∧ Marked a x) ∨ (x v=true ∧ Marked ((true,v)::t) x))) := by
  obtain ⟨ps,bank,v,a,t,r,b,len,acct,al,ac,tl,tc,cover⟩ := signedMarked can
  refine ⟨ps,bank,v,a,t,r,b,len,acct,al,ac,tl,tc,?_⟩
  intro x
  by_cases old : ∃ d∈ps, ¬Sat x d
  · exact Or.inl (someFail acct x old)
  · refine Or.inr ⟨?_,(cover x).resolve_left old⟩
    intro c hc
    by_contra no
    exact old ⟨c,hc,no⟩
end PEqualNP.Outside.L_meta_9248.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def Alone (x : Xt) (v : V) : Prop := x v=true ∧ ¬Twin x v.1 v.2

def Gates : List (Bool × V) → Xt → Prop
  | [],_ => True
  | (b,v)::w,x => Eligible b v x ∧ (Alone x v → Gates w x)

theorem markedGates (w : List (Bool × V)) (x : Xt)
    (last : (∀ u ∈ w, Alone x u.2) → ∃ p, Absent x p) :
    Marked w x ↔ Gates w x := by
  induction w with
  | nil => exact ⟨fun _ => trivial,fun _ => last (by simp)⟩
  | cons u w ih =>
    obtain ⟨b,p,h⟩ := u
    change (Eligible b (p,h) x ∧
      (Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Marked w x)))) ↔
      (Eligible b (p,h) x ∧ (Alone x (p,h) → Gates w x))
    have recur (here : Alone x (p,h)) : Marked w x ↔ Gates w x := by
      apply ih
      intro tail
      apply last
      intro z mem
      rcases List.mem_cons.mp mem with eq|hz
      · subst z; exact here
      · exact tail _ hz
    constructor
    · rintro ⟨g,tail⟩
      refine ⟨g,fun here => (recur here).mp ?_⟩
      rcases tail with a|⟨_,tw|next⟩
      · exact False.elim (a h here.1)
      · exact False.elim (here.2 tw)
      · exact next
    · rintro ⟨g,tail⟩
      refine ⟨g,?_⟩
      rcases gate g with miss|bit
      · exact Or.inl miss
      · refine Or.inr ⟨bit,?_⟩
        by_cases tw : Twin x p h
        · exact Or.inl tw
        · exact Or.inr ((recur ⟨bit,tw⟩).mpr (tail ⟨bit,tw⟩))

theorem allHoles (H : Finset (Fin 4)) (ws : List (Bool × V))
    (leg : HoleChart H (ws.map Prod.snd)) (len : ws.length=H.card) :
    ∀ h ∈ H, ∃ u ∈ ws,u.2.2=h := by
  induction ws generalizing H with
  | nil => simp at len; intro h hh; have := Finset.card_pos.mpr ⟨h,hh⟩; omega
  | cons u ws ih =>
    rcases u with ⟨b,p,k⟩
    change k∈H ∧ HoleChart (H.erase k) (ws.map Prod.snd) at leg
    have card := Finset.card_erase_add_one leg.1
    have eq : ws.length=(H.erase k).card := by simp at len; omega
    intro h hh
    by_cases same : k=h
    · exact ⟨(b,p,k),List.mem_cons_self,same⟩
    · obtain ⟨z,hz,ok⟩ := ih (H.erase k) leg.2 eq h (Finset.mem_erase.mpr ⟨Ne.symm same,hh⟩)
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

theorem fullGates (w : List (Bool × V)) (len : w.length=4)
    (legal : HoleChart Finset.univ (w.map Prod.snd)) (x : Xt) :
    Marked w x ↔ Gates w x := by
  apply markedGates
  intro single
  by_contra! no
  have hot (p : Fin 5) : ∃ h : Fin 4,x (p,h)=true := by
    simpa [Absent] using no p
  choose f hf using hot
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨⟨b,r,h⟩,mem,here⟩ := allHoles Finset.univ w legal
      (by simpa using len) (f p) (Finset.mem_univ _)
    change h=f p at here
    have alone := (single (b,(r,h)) mem).2
    have p0 : p=r := by
      by_contra ne
      exact alone ⟨p,ne,here.symm ▸ hf p⟩
    have q0 : q=r := by
      by_contra ne
      have qh : h=f q := here.trans eq
      exact alone ⟨q,ne,qh.symm ▸ hf q⟩
    exact p0.trans q0.symm
  have bad := Fintype.card_le_of_injective f inj
  norm_num at bad

end PEqualNP.Outside.L_meta_9248.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def escape (v : V) : C := insert (v,false) <|
  (Finset.univ.erase v.1).image (fun q : Fin 5 => ((q,v.2),true))

theorem satEscape (x : Xt) (v : V) : Sat x (escape v) ↔ ¬ Alone x v := by
  rcases v with ⟨p,h⟩
  have E : Sat x (escape (p,h)) ↔ x (p,h)=false ∨ Twin x p h := by
    constructor
    · rintro ⟨l,hl,e⟩
      rcases Finset.mem_insert.mp hl with rfl|mem
      · exact Or.inl e
      · rcases Finset.mem_image.mp mem with ⟨q,hq,rfl⟩
        exact Or.inr ⟨q,(Finset.mem_erase.mp hq).1,e⟩
    · rintro (off|⟨q,ne,on⟩)
      · exact ⟨_,Finset.mem_insert_self _ _,off⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨q,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩),on⟩
  rw [E]
  cases e : x (p,h) <;> simp [Alone,e]

def gateAtoms : Bool → V → Finset L
  | true,v => {(v,true)}
  | false,v => (Finset.univ.erase v.2).image (fun h : Fin 4 => ((v.1,h),false))

theorem atomsEligible (b : Bool) (v : V) (x : Xt) :
    (∀ l ∈ gateAtoms b v, x l.1=l.2) ↔ Eligible b v x := by
  rcases v with ⟨p,h⟩
  cases b with
  | true => simp [gateAtoms,Eligible]
  | false =>
    change (∀ l ∈ (Finset.univ.erase h).image (fun j : Fin 4 => ((p,j),false)),
      x l.1=l.2) ↔ ∀ j,x (p,j)=true → j=h
    constructor
    · intro hyp j on
      by_contra ne
      have off := hyp ((p,j),false) (Finset.mem_image.mpr
        ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩)
      change x (p,j)=false at off
      simp [on] at off
    · intro ok l mem
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
      have ne := (Finset.mem_erase.mp hj).1
      change x (p,j)=false
      cases eq : x (p,j)
      · rfl
      · exact (ne (ok j eq)).elim

def compileChart (carry : C) : List (Bool × V) → Finset C
  | [] => ∅
  | (b,v)::w => ((gateAtoms b v).image (fun l => insert l carry)) ∪
      compileChart (carry ∪ escape v) w

theorem satUnion (x : Xt) (a b : C) : Sat x (a ∪ b) ↔ Sat x a ∨ Sat x b := by
  constructor
  · rintro ⟨l,m,e⟩
    rcases Finset.mem_union.mp m with h|h
    · exact Or.inl ⟨l,h,e⟩
    · exact Or.inr ⟨l,h,e⟩
  · rintro (⟨l,m,e⟩|⟨l,m,e⟩)
    · exact ⟨l,Finset.mem_union_left _ m,e⟩
    · exact ⟨l,Finset.mem_union_right _ m,e⟩
theorem satInsert (x : Xt) (l : L) (a : C) :
    Sat x (insert l a) ↔ x l.1=l.2 ∨ Sat x a := by
  constructor
  · rintro ⟨t,m,e⟩
    rcases Finset.mem_insert.mp m with rfl|h
    · exact Or.inl e
    · exact Or.inr ⟨t,h,e⟩
  · rintro (e|⟨t,m,e⟩)
    · exact ⟨l,Finset.mem_insert_self _ _,e⟩
    · exact ⟨t,Finset.mem_insert_of_mem m,e⟩

theorem compileCorrect (w : List (Bool × V)) (x : Xt) (carry : C) :
    (∀ c ∈ compileChart carry w, Sat x c) ↔ Sat x carry ∨ Gates w x := by
  induction w generalizing carry with
  | nil => simp [compileChart,Gates]
  | cons u w ih =>
    obtain ⟨b,v⟩ := u
    constructor
    · intro ok
      by_cases satisfiedCarry : Sat x carry
      · exact Or.inl satisfiedCarry
      · right
        constructor
        · apply (atomsEligible b v x).mp
          intro l hl
          have hit := (satInsert x l carry).mp <| ok _ <|
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
          exact hit.resolve_right satisfiedCarry
        · intro alone
          have tail := (ih (carry ∪ escape v)).mp (fun c m => ok c (Finset.mem_union_right _ m))
          rcases tail with cached|next
          · rcases (satUnion x carry (escape v)).mp cached with hit|bad
            · exact (satisfiedCarry hit).elim
            · exact ((satEscape x v).mp bad alone).elim
          · exact next
    · intro satisfied c m
      rcases Finset.mem_union.mp m with head|tail
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp head
        apply (satInsert x l carry).mpr
        rcases satisfied with satisfiedCarry|gates
        · exact Or.inr satisfiedCarry
        · exact Or.inl ((atomsEligible b v x).mpr gates.1 l hl)
      · apply (ih (carry ∪ escape v)).mpr _ c tail
        rcases satisfied with satisfiedCarry|gates
        · exact Or.inl ((satUnion _ _ _).mpr (Or.inl satisfiedCarry))
        · by_cases here : Alone x v
          · exact Or.inr (gates.2 here)
          · exact Or.inl ((satUnion _ _ _).mpr (Or.inr ((satEscape _ _).mpr here)))

theorem fullChartCNF (w : List (Bool × V)) (len : w.length=4)
    (legal : HoleChart Finset.univ (w.map Prod.snd)) (x : Xt) :
    Marked w x ↔ ∀ c ∈ compileChart ∅ w, Sat x c := by
  rw [fullGates w len legal x,compileCorrect]
  simp [Sat]

end PEqualNP.Outside.L_meta_9248.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9248.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

def Inventory (x : Xt) (R : Finset (Fin 5)) (H : Finset (Fin 4)) : Prop :=
  (∀ h ∉ H, ∃ p ∈ R, Alone x (p,h)) ∧ (∀ p ∈ R, ∃ h ∉ H, Alone x (p,h))

theorem inventoryStep {x : Xt} {R : Finset (Fin 5)} {H : Finset (Fin 4)}
    {p : Fin 5} {h : Fin 4} (state : Inventory x R H) (now : Alone x (p,h)) :
    Inventory x (insert p R) (H.erase h) := by
  constructor
  · intro j missing
    by_cases eq : j=h
    · subst j; exact ⟨p,Finset.mem_insert_self _ _,now⟩
    · have old : j∉H := fun mem => missing (Finset.mem_erase.mpr ⟨eq,mem⟩)
      obtain ⟨q,hq,on⟩ := state.1 j old
      exact ⟨q,Finset.mem_insert_of_mem hq,on⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|prior
    · exact ⟨h,Finset.notMem_erase _ _,now⟩
    · obtain ⟨j,absent,on⟩ := state.2 q prior
      exact ⟨j,fun hj => absent (Finset.mem_of_mem_erase hj),on⟩

def slimHead (carry : C) (R : Finset (Fin 5)) (H : Finset (Fin 4)) (b : Bool) (v : V) :
    Finset C :=
  if b then {insert (v,true) carry} else if v.1∈R then {carry}
    else (H.erase v.2).image (fun j => insert ((v.1,j),false) carry)

theorem slimHeadCorrect {x : Xt} {R : Finset (Fin 5)} {H : Finset (Fin 4)}
    (carry : C) (b : Bool) (v : V) (fresh : v.2∈H)
    (inv : ¬ Sat x carry → Inventory x R H) :
    (∀ c ∈ slimHead carry R H b v, Sat x c) ↔ Sat x carry ∨ Eligible b v x := by
  rcases v with ⟨p,h⟩
  cases b with
  | true => simp [slimHead,satInsert,Eligible,or_comm]
  | false =>
    by_cases used : p∈R
    · rw [show slimHead carry R H false (p,h)={carry} by simp [slimHead,used]]
      simp only [Finset.mem_singleton,forall_eq]
      constructor
      · exact Or.inl
      · rintro (satisfiedCarry|ok)
        · exact satisfiedCarry
        · by_contra no
          obtain ⟨j,old,on⟩ := (inv no).2 p used
          have eq := (show ∀ k,x (p,k)=true → k=h from ok) j on.1
          exact old (eq.symm ▸ fresh)
    · rw [show slimHead carry R H false (p,h)=
            (H.erase h).image (fun j => insert ((p,j),false) carry) by simp [slimHead,used]]
      constructor
      · intro all
        by_cases satisfiedCarry : Sat x carry
        · exact Or.inl satisfiedCarry
        · right
          intro j on
          by_contra ne
          by_cases live : j∈H
          · have t := all _ (Finset.mem_image.mpr
              ⟨j,Finset.mem_erase.mpr ⟨ne,live⟩,rfl⟩)
            have off := ((satInsert _ _ _).mp t).resolve_right satisfiedCarry
            change x (p,j)=false at off
            simp [on] at off
          · obtain ⟨q,hq,solo⟩ := (inv satisfiedCarry).1 j live
            have pq : p≠q := fun eq => used (eq.symm ▸ hq)
            exact solo.2 ⟨p,pq,on⟩
      · rintro (satisfiedCarry|ok) c mem
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
          exact (satInsert _ _ _).mpr (Or.inr satisfiedCarry)
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
          apply (satInsert _ _ _).mpr
          left
          change x (p,j)=false
          cases eq : x (p,j)
          · rfl
          · exact ((Finset.mem_erase.mp hj).1
                ((show ∀ k,x (p,k)=true → k=h from ok) j eq)).elim

def slimCompile (carry : C) (R : Finset (Fin 5)) (H : Finset (Fin 4)) :
    List (Bool × V) → Finset C
  | [] => ∅
  | (b,v)::w => slimHead carry R H b v ∪
      slimCompile (carry ∪ escape v) (insert v.1 R) (H.erase v.2) w

theorem slimCorrect (w : List (Bool × V)) (x : Xt) (carry : C)
    (R : Finset (Fin 5)) (H : Finset (Fin 4))
    (legal : HoleChart H (w.map Prod.snd)) (inv : ¬ Sat x carry → Inventory x R H) :
    (∀ c ∈ slimCompile carry R H w, Sat x c) ↔ Sat x carry ∨ Gates w x := by
  induction w generalizing carry R H with
  | nil => simp [slimCompile,Gates]
  | cons u w ih =>
    obtain ⟨b,v⟩ := u
    have next : ¬ Sat x (carry ∪ escape v) → Inventory x (insert v.1 R) (H.erase v.2) := by
      intro blocked
      have split : ¬ (Sat x carry ∨ Sat x (escape v)) := fun hit =>
        blocked ((satUnion x carry (escape v)).mpr hit)
      have old : ¬ Sat x carry := fun hit => split (Or.inl hit)
      have alone : Alone x v := by
        by_contra no
        exact split (Or.inr ((satEscape x v).mpr no))
      exact inventoryStep (inv old) alone
    have h := slimHeadCorrect carry b v legal.1 inv
    have t := ih (carry ∪ escape v) (insert v.1 R) (H.erase v.2) legal.2 next
    constructor
    · intro ok
      have head := h.mp (fun c m => ok c (Finset.mem_union_left _ m))
      have tail := t.mp (fun c m => ok c (Finset.mem_union_right _ m))
      rw [satUnion,satEscape] at tail
      change Sat x carry ∨ (Eligible b v x ∧ (Alone x v → Gates w x))
      tauto
    · intro ok c m
      change Sat x carry ∨ (Eligible b v x ∧ (Alone x v → Gates w x)) at ok
      rcases Finset.mem_union.mp m with a|z
      · apply h.mpr _ c a
        tauto
      · apply t.mpr _ c z
        rw [satUnion,satEscape]
        tauto

def chartCost : Nat → Nat
  | 0 => 0
  | n+1 => max 1 n + chartCost n

theorem slimSize (w : List (Bool × V)) (carry : C) (R : Finset (Fin 5))
    (H : Finset (Fin 4)) (legal : HoleChart H (w.map Prod.snd)) :
    (slimCompile carry R H w).card ≤ chartCost H.card := by
  induction w generalizing carry R H with
  | nil => simp [slimCompile]
  | cons u w ih =>
    obtain ⟨b,p,h⟩ := u
    have fresh : h ∈ H := legal.1
    have card := Finset.card_erase_add_one fresh
    have head : (slimHead carry R H b (p,h)).card ≤ max 1 (H.erase h).card := by
      cases b with
      | true => simp [slimHead]
      | false =>
        by_cases used : p∈R
        · simp [slimHead,used]
        · rw [show slimHead carry R H false (p,h)=
            (H.erase h).image (fun j => insert ((p,j),false) carry) by simp [slimHead,used]]
          exact Finset.card_image_le.trans (le_max_right _ _)
    have tail := ih (carry ∪ escape (p,h)) (insert p R) (H.erase h) legal.2
    change (slimHead carry R H b (p,h) ∪
      slimCompile (carry ∪ escape (p,h)) (insert p R) (H.erase h) w).card ≤ chartCost H.card
    rw [← card,chartCost]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add head tail)

theorem sevenChart (w : List (Bool × V)) (len : w.length=4)
    (legal : HoleChart Finset.univ (w.map Prod.snd)) :
    ∃ cs : Finset C, cs.card ≤ 7 ∧ ∀ x : Xt, Marked w x ↔ ∀ c ∈ cs, Sat x c := by
  refine ⟨slimCompile ∅ ∅ Finset.univ w,?_,?_⟩
  · exact slimSize w ∅ ∅ Finset.univ legal
  · intro x
    have init : Inventory x ∅ Finset.univ := by simp [Inventory]
    rw [fullGates w len legal x,slimCorrect w x ∅ ∅ Finset.univ legal (fun _ => init)]
    simp [Sat]

end PEqualNP.Outside.L_meta_9248.BoundedFamilies
