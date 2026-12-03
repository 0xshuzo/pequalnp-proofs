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
    cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption
  · rw [if_neg t]
    by_cases f : ∀ x∈A,x v=false
    · rw [if_pos f]
      cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption
    · rw [if_neg f]
      cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption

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
def ShortAccount (cs : List C) : Prop := cs=[] ∨
  ∃ (first : C) (initial : List V) (later : List (List V)),
    Chart Finset.univ Finset.univ initial ∧
    (∀ x,OneHot x → ¬Sat x first → Captured initial x) ∧
    (∀ ch∈later,Chart Finset.univ Finset.univ ch) ∧
    later.length+1=cs.length ∧
    ∀ x, OneHot x → (∃ c∈cs,¬Sat x c) → ¬Sat x first ∨ ∃ ch∈later,Captured ch x

theorem firstAccount {cs : List C} (run : IsRUPRun (PHP 5 4) cs) : ShortAccount cs := by
  classical
  induction run with
  | nil => exact Or.inl rfl
  | @learn xs c old pay ih =>
    let A : Set Xt := {x | OneHot x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,g,own⟩ := paidChart (A:=A) pay (fun x h => h.1.1)
      (fun x h => h.1.2) (fun d m x h => h.2.1 d m) (fun x h => h.2.2)
    right
    rcases ih with z|⟨f,first,rest,ok,missing,good,sz,cov⟩
    · subst xs
      refine ⟨c,ch,[],g,fun x h m => own x ⟨h,by simp,m⟩,by simp,by simp,?_⟩
      intro x _ loss
      obtain ⟨d,hd,bad⟩ := loss
      simpa using (show ¬Sat x c from (List.mem_singleton.mp hd) ▸ bad)
    · refine ⟨f,first,ch::rest,ok,missing,?_,by simpa using congrArg Nat.succ sz,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|ur
        · exact g
        · exact good _ ur
      · intro x hot loss
        by_cases older : ∃ d∈xs,¬Sat x d
        · rcases cov x hot older with h|⟨j,hj,v⟩
          · exact Or.inl h
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,v⟩
        · obtain ⟨d,hd,bd⟩ := loss
          rcases List.mem_cons.mp hd with rfl|hx
          · refine Or.inr ⟨ch,List.mem_cons_self,own x ⟨hot,?_,bd⟩⟩
            intro u hu
            exact Classical.byContradiction (fun bad => older ⟨u,hu,bad⟩)
          · exact False.elim (older ⟨d,hx,bd⟩)

end PEqualNP.Outside.L_meta_9246.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9246.CountNine
open PEqualNP.ProofComplexity
variable {X V CH : Type} [DecidableEq X]
open Classical
attribute [local instance] propDecidable
def Sat (x : V → Bool) (c : Clause V) := ∃ l∈c, x l.1=l.2

theorem firstPrice (value : X → V → Bool) (U S : Finset X) (c : Clause V)
    (inside : ∀ i∈U, ¬Sat (value i) c → i∈S) (w : X) (uw : w∈U) (sw : w∉S)
    (price : ∀ j : V,(S.filter (fun i => value i j ≠ value w j)).card ≤ 25) :
    (U.filter (fun i => ¬Sat (value i) c)).card ≤ 25 := by
  classical
  have ok : Sat (value w) c := Classical.byContradiction (fun h => sw (inside w uw h))
  obtain ⟨l,hl,hv⟩ := ok
  apply le_trans (Finset.card_le_card (t:=S.filter (fun i => value i l.1 ≠ value w l.1)) ?_) (price l.1)
  intro i hi
  obtain ⟨ui,hc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨inside _ ui hc,fun e => hc ⟨l,hl,e.trans hv⟩⟩

def unions (f : CH → Finset X) : List CH → Finset X
  | [] => ∅
  | c::cs => f c ∪ unions f cs

theorem partOf (f : CH → Finset X) {c : CH} {cs : List CH} (mem : c∈cs) :
    f c ⊆ unions f cs := by
  induction cs with
  | nil => simp at mem
  | cons d ds ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih m) Finset.subset_union_right

theorem totalSmall (f : CH → Finset X) (k : Nat) (cs : List CH)
    (small : ∀ c∈cs,(f c).card≤k) : (unions f cs).card≤k*cs.length := by
  induction cs with
  | nil => simp [unions]
  | cons c cs ih =>
    have first := small c List.mem_cons_self
    have later := ih (fun v hv => small v (List.mem_cons_of_mem _ hv))
    have bound := Finset.card_union_le (f c) (unions f cs)
    simp only [unions,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem heads (imm : CH → Finset X) (col : CH → Fin 4) (cs : List CH)
    (per : ∀ c∈cs,(imm c).card ≤ 24)
    (overlap : ∀ c∈cs,∀ d∈cs,col c=col d → 6 ≤ (imm c ∩ imm d).card) :
    (unions imm cs).card ≤ 18*cs.length + 6*((cs.map col).toFinset.card) := by
  classical
  induction cs with
  | nil => simp [unions]
  | cons c cs ih =>
    have later := ih (fun d h => per d (List.mem_cons_of_mem _ h))
      (fun d h e k => overlap d (List.mem_cons_of_mem _ h) e (List.mem_cons_of_mem _ k))
    have ub := per c List.mem_cons_self
    have add := Finset.card_union_add_card_inter (imm c) (unions imm cs)
    simp only [unions,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.toFinset_cons]
    by_cases covered : col c ∈ (cs.map col).toFinset
    · rw [Finset.insert_eq_of_mem covered]
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp covered)
      have six := overlap c List.mem_cons_self d (List.mem_cons_of_mem _ hd) eq.symm
      have sub : imm c ∩ imm d ⊆ imm c ∩ unions imm cs := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨a,partOf imm hd b⟩
      have lt := Finset.card_le_card sub
      omega
    · rw [Finset.card_insert_of_notMem covered]
      omega

theorem enough (U A : Finset X) (cs : List CH) (imm extra : CH → Finset X) (col : CH → Fin 4)
    (cov : U ⊆ A ∪ (unions imm cs ∪ unions extra cs))
    (total : U.card=240) (first : A.card≤25)
    (small : ∀ c∈cs,(extra c).card≤9) (per : ∀ c∈cs,(imm c).card≤24)
    (overlap : ∀ c∈cs,∀ d∈cs,col c=col d → 6≤(imm c∩imm d).card) :
    8 ≤ cs.length := by
  have b := Finset.card_le_card cov
  have l := Finset.card_union_le A (unions imm cs ∪ unions extra cs)
  have r := Finset.card_union_le (unions imm cs) (unions extra cs)
  have e := totalSmall extra 9 cs small
  have h := heads imm col cs per overlap
  have cc : (cs.map col).toFinset.card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (cs.map col).toFinset
  omega
end PEqualNP.Outside.L_meta_9246.CountNine
namespace PEqualNP.Outside.L_meta_9246.NineBoard
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 4).all fun h => (List.finRange 5).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 5).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3)]
def outside : X := ![0,1,3,3,2]
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem total : U.card=240 := by decide +kernel
theorem immediate : (imm (0,0)).card=24 := by decide +kernel
theorem collision : (imm (0,0) ∩ imm (1,0)).card=6 := by decide +kernel
theorem beyond : (S canonical \ imm (0,0)).card=9 := by decide +kernel
theorem witness : outside∈U ∧ outside∉S canonical := by decide +kernel
def price (v : V) := ((S canonical).filter (fun x => bit x v ≠ bit outside v)).card
theorem price0_0 : price (0,0) ≤ 25 := by decide +kernel
theorem price0_1 : price (0,1) ≤ 25 := by decide +kernel
theorem price0_2 : price (0,2) ≤ 25 := by decide +kernel
theorem price0_3 : price (0,3) ≤ 25 := by decide +kernel
theorem price1_0 : price (1,0) ≤ 25 := by decide +kernel
theorem price1_1 : price (1,1) ≤ 25 := by decide +kernel
theorem price1_2 : price (1,2) ≤ 25 := by decide +kernel
theorem price1_3 : price (1,3) ≤ 25 := by decide +kernel
theorem price2_0 : price (2,0) ≤ 25 := by decide +kernel
theorem price2_1 : price (2,1) ≤ 25 := by decide +kernel
theorem price2_2 : price (2,2) ≤ 25 := by decide +kernel
theorem price2_3 : price (2,3) ≤ 25 := by decide +kernel
theorem price3_0 : price (3,0) ≤ 25 := by decide +kernel
theorem price3_1 : price (3,1) ≤ 25 := by decide +kernel
theorem price3_2 : price (3,2) ≤ 25 := by decide +kernel
theorem price3_3 : price (3,3) ≤ 25 := by decide +kernel
theorem price4_0 : price (4,0) ≤ 25 := by decide +kernel
theorem price4_1 : price (4,1) ≤ 25 := by decide +kernel
theorem price4_2 : price (4,2) ≤ 25 := by decide +kernel
theorem price4_3 : price (4,3) ≤ 25 := by decide +kernel
theorem bound (v : V) : price v ≤ 25 := by
  obtain ⟨p,h⟩ := v
  fin_cases p <;> fin_cases h
  · exact price0_0
  · exact price0_1
  · exact price0_2
  · exact price0_3
  · exact price1_0
  · exact price1_1
  · exact price1_2
  · exact price1_3
  · exact price2_0
  · exact price2_1
  · exact price2_2
  · exact price2_3
  · exact price3_0
  · exact price3_1
  · exact price3_2
  · exact price3_3
  · exact price4_0
  · exact price4_1
  · exact price4_2
  · exact price4_3
end PEqualNP.Outside.L_meta_9246.NineBoard
namespace PEqualNP.Outside.L_meta_9246.NineAssembly
open PEqualNP.ProofComplexity
open NineBoard
open Classical
attribute [local instance] propDecidable

theorem hot (x : X) : BoundedFamilies.OneHot (bit x) := by
  constructor
  · intro p
    exact ⟨x p,by simp [bit]⟩
  · intro p h k e f
    unfold bit at e f
    exact (of_decide_eq_true e).symm.trans (of_decide_eq_true f)

theorem readChart (ch : List V) (x : X) :
    BoundedFamilies.Captured ch (bit x) ↔ caught ch x=true := by
  induction ch with
  | nil => simp [BoundedFamilies.Captured,caught]
  | cons v vs ih =>
    obtain ⟨p,h⟩ := v
    simp [BoundedFamilies.Captured,BoundedFamilies.Twin,caught,twin,ih]

def label (ch : List V) : V := ch.head?.getD (0,0)
def legal (ch : List V) := BoundedFamilies.Chart Finset.univ Finset.univ ch
end PEqualNP.Outside.L_meta_9246.NineAssembly
namespace PEqualNP.Outside.L_meta_9246.SupportTickets
open Finset PEqualNP.ProofComplexity NineBoard NineAssembly

theorem subadd {A B : Finset X} (w : X → Nat) :
    (∑ x ∈ A ∪ B,w x) ≤ (∑ x ∈ A,w x)+(∑ x ∈ B,w x) := by
  have eq := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  omega

theorem bill (qs : List (List V)) (w : X → Nat) (cost : V → Nat)
    (bound : ∀ q ∈ qs, (∑ x ∈ S q,w x) ≤ cost (label q)) :
    (∑ x ∈ CountNine.unions S qs,w x) ≤ ((qs.map label).map cost).sum := by
  induction qs with
  | nil => simp [CountNine.unions]
  | cons q qs ih =>
    have hd := bound q List.mem_cons_self
    have tl := ih (fun r mem => bound r (List.mem_cons_of_mem q mem))
    have auth := subadd (A := S q) (B := CountNine.unions S qs) w
    simp only [CountNine.unions,List.map_cons,List.sum_cons]
    omega

theorem surplus (ls : List V) (cost : V → Nat) (M : Nat)
    (bounded : ∀ h∈ls, cost h ≤ M) :
    (ls.map cost).sum ≤ (∑ h ∈ ls.toFinset,cost h)+(ls.length-ls.toFinset.card)*M := by
  induction ls with
  | nil => simp
  | cons h ls ih =>
    have tl := ih (fun x hx => bounded x (List.mem_cons_of_mem h hx))
    have hd := bounded h List.mem_cons_self
    have lc := List.toFinset_card_le ls
    by_cases hh : h ∈ ls.toFinset
    · have lens : (h::ls).length-ls.toFinset.card=(ls.length-ls.toFinset.card)+1 := by simp only [List.length_cons]; omega
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.insert_eq_of_mem hh,lens,Nat.add_mul,one_mul]
      omega
    · have lens : (h::ls).length-(ls.toFinset.card+1)=ls.length-ls.toFinset.card := by simp
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hh,
        Finset.card_insert_of_notMem hh,lens]
      omega

def Priced (k : Nat) (T : Finset V) := ∃ (w : X → Nat) (fee : V → Nat) (M : Nat),
  (∀ h ∈ T, fee h ≤ M) ∧
  (∀ q : List V, legal q → label q ∈ T → (∑ x ∈ S q,w x) ≤ fee (label q)) ∧
  (∑ h ∈ T,fee h)+(k-T.card)*M < ∑ x ∈ U,w x

theorem physical {cs : List (Clause V)} (run : PEqualNP.Search.IsRUPRun (PHP 5 4) cs)
    (ending : ∅∈cs) {k : Nat} (short : cs.length≤k) :
    ∃ T : Finset V, T.card ≤ k ∧ ¬Priced k T := by
  classical
  obtain ⟨qs,len,each,cov⟩ := BoundedFamilies.physicalCharts run ending
  let T := (qs.map label).toFinset
  have lt : (qs.map label).length ≤ k := by simpa [len] using short
  refine ⟨T,(List.toFinset_card_le _).trans lt,?_⟩
  rintro ⟨w,fee,M,upper,one,gap⟩
  have sub : U ⊆ CountNine.unions S qs := by
    intro x hx
    obtain ⟨q,mem,owns⟩ := cov (bit x) (hot x)
    exact CountNine.partOf S mem (Finset.mem_filter.mpr ⟨hx,(readChart q x).mp owns⟩)
  have sumLE := Finset.sum_le_sum_of_subset_of_nonneg sub (f := w) (by intros; omega)
  have hT (q) (mem : q∈qs) : label q ∈ T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,mem,rfl⟩)
  have bound := bill qs w fee (fun q h => one q (each q h) (hT q h))
  have duplicate := surplus (qs.map label) fee M (fun h mem => upper h (List.mem_toFinset.mpr mem))
  have dif := Nat.sub_le_sub_right lt T.card
  have sm := Nat.mul_le_mul_right M dif
  change (∑ h ∈ T, fee h)+(k-T.card)*M < _ at gap
  change _ ≤ (∑ h ∈ T,fee h)+((qs.map label).length-T.card)*M at duplicate
  omega
end PEqualNP.Outside.L_meta_9246.SupportTickets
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
namespace PEqualNP.Outside.L_meta_9246.NineNormalize
open NineBoard
open ChartSymmetry (cell board)

theorem paths {A : Finset P} {B : Finset H} {ch : List V}
    (ok : BoundedFamilies.Chart A B ch) :
    (ch.map Prod.fst).Nodup ∧ (ch.map Prod.snd).Nodup ∧
    (∀ v∈ch, v.1∈A ∧ v.2∈B) ∧ ch.length ≤ B.card := by
  induction ch generalizing A B with
  | nil => simp
  | cons v vs ih =>
    rcases v with ⟨p,h⟩
    obtain ⟨pp,hh,rest⟩ := ok
    obtain ⟨r,c,avail,len⟩ := ih rest
    have noP : p ∉ vs.map Prod.fst := by
      rintro m
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
      exact (Finset.mem_erase.mp (avail v hv).1).1 eq
    have noH : h ∉ vs.map Prod.snd := by
      rintro m
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
      exact (Finset.mem_erase.mp (avail v hv).2).1 eq
    refine ⟨List.nodup_cons.mpr ⟨noP,r⟩,List.nodup_cons.mpr ⟨noH,c⟩,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with eq|tail
      · subst v; exact ⟨pp,hh⟩
      · exact ⟨(Finset.mem_erase.mp (avail v tail).1).2,(Finset.mem_erase.mp (avail v tail).2).2⟩
    · have drop := Finset.card_erase_add_one hh
      simpa only [List.length_cons] using (show vs.length + 1 ≤ B.card by omega)

theorem joinMaps {a b : List V}
    (r : a.map Prod.fst = b.map Prod.fst) (c : a.map Prod.snd = b.map Prod.snd) :
    a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons v vs ih =>
    cases b with
    | nil => simp at r
    | cons w ws =>
      obtain ⟨rh,rt⟩ := List.cons.inj r
      obtain ⟨ch,ct⟩ := List.cons.inj c
      exact congrArg₂ List.cons (Prod.ext rh ch) (ih rt ct)

theorem prefixProps (k : Nat) (hk : k≤4) :
    ((canonical.take k).map Prod.fst).Nodup ∧ ((canonical.take k).map Prod.snd).Nodup ∧
    (canonical.take k).length = k := by
  interval_cases k <;> decide

theorem normalize (ch : List V) (ok : BoundedFamilies.Chart Finset.univ Finset.univ ch) :
    ∃ (r : Equiv.Perm P) (c : Equiv.Perm H), ch.map (cell r c) = canonical.take ch.length := by
  obtain ⟨rows,cols,_,le⟩ := paths ok
  have bound : ch.length≤4 := by simpa using le
  obtain ⟨rnod,cnod,clen⟩ := prefixProps ch.length bound
  obtain ⟨r,hr⟩ := ChartSymmetry.extendPerm _ _ rows rnod (by simpa only [List.length_map] using clen.symm)
  obtain ⟨c,hc⟩ := ChartSymmetry.extendPerm _ _ cols cnod (by simpa only [List.length_map] using clen.symm)
  refine ⟨r,c,joinMaps ?_ ?_⟩
  · simpa only [List.map_map,Function.comp_def,ChartSymmetry.cell] using hr
  · simpa only [List.map_map,Function.comp_def,ChartSymmetry.cell] using hc
theorem inU (x : X) : x ∈ U ↔ ChartSymmetry.valid x := by
  simp [U,onto,ChartSymmetry.valid, Function.Surjective]

theorem doubled (x : X) (v : V) : twin x v=true ↔ ChartSymmetry.doubled x v := by
  simp [twin,bit,ChartSymmetry.doubled]
theorem flag (x : X) (v : V) : bit x v=true ↔ ChartSymmetry.flag x v := by
  simp [bit,ChartSymmetry.flag]
theorem catches (xs : List V) (x : X) : caught xs x=true ↔ ChartSymmetry.selected xs x := by
  induction xs with
  | nil => simp [caught,ChartSymmetry.selected]
  | cons v vs ih => simp only [caught,Bool.and_eq_true,Bool.or_eq_true,flag,doubled,ih,ChartSymmetry.selected]
theorem transportU (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) :
    board r c x ∈ U ↔ x∈U := by rw [inU,inU,ChartSymmetry.valid_transport]
theorem transportS (r : Equiv.Perm P) (c : Equiv.Perm H) (ch : List V) (x : X) :
    board r c x ∈ S (ch.map (cell r c)) ↔ x∈S ch := by
  simp only [S,Finset.mem_filter,transportU,catches,ChartSymmetry.selected_transport]
end PEqualNP.Outside.L_meta_9246.NineNormalize
namespace PEqualNP.Outside.L_meta_9246.PricingTransport
open NineBoard NineAssembly SupportTickets
open ChartSymmetry (cell board)
theorem renamed (r : Equiv.Perm P) (c : Equiv.Perm H)
    {A A' : Finset P} {D D' : Finset H} {q : List V}
    (ok : BoundedFamilies.Chart A D q)
    (rows : ∀ p∈A, r p∈A') (cols : ∀ h∈D,c h∈D') :
    BoundedFamilies.Chart A' D' (q.map (cell r c)) := by
  induction q generalizing A A' D D' with
  | nil => trivial
  | cons u vs ih =>
    rcases u with ⟨p,h⟩
    obtain ⟨ap,dh,rest⟩ := ok
    refine ⟨rows p ap,cols h dh,ih rest ?_ ?_⟩
    · intro y mem
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp mem
      exact Finset.mem_erase.mpr ⟨fun bad => ne (r.injective bad),rows y m⟩
    · intro y mem
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp mem
      exact Finset.mem_erase.mpr ⟨fun bad => ne (c.injective bad),cols y m⟩

theorem mass {α : Type} [DecidableEq α] (e : Equiv.Perm α) (A D : Finset α)
    (move : ∀ x, x∈A ↔ e x∈D) (w : α → Nat) :
    (∑ x ∈ A,w (e x))=∑ y ∈ D,w y := by
  have eq : A.map e.toEmbedding = D := by
    ext y
    constructor
    · intro m
      obtain ⟨x,mem,rfl⟩ := Finset.mem_map.mp m
      exact (move x).mp mem
    · intro m
      exact Finset.mem_map.mpr ⟨e.symm y,(move _).mpr (by simpa using m),by simp⟩
  rw [←eq,Finset.sum_map]
  rfl

theorem pullPrice (r : Equiv.Perm P) (c : Equiv.Perm H) (s t : Finset V)
    (eq : ∀ x, x ∈ s ↔ cell r c x ∈ t) (k : Nat) (paid : Priced k t) :
    Priced k s := by
  classical
  obtain ⟨w,fee,M,upper,one,gap⟩ := paid
  let e : Equiv.Perm V := r.prodCongr c
  have eq' : ∀ x, x∈s ↔ e x∈t := eq
  have card : s.card=t.card := by simpa using mass e s t eq' (fun _ => 1)
  have total := mass (board r c) U U (fun x => (NineNormalize.transportU r c x).symm) w
  have charged := mass e s t eq' fee
  refine ⟨fun x => w (board r c x), fun x => fee (e x),M,fun h hh => upper _ ((eq' h).mp hh),?_,?_⟩
  · intro q valid head
    cases q with
    | nil => simp [S,caught]
    | cons v vs =>
      let q := v::vs
      have good : legal (q.map (cell r c)) :=
        renamed r c valid (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      have loc : label (q.map (cell r c))=e v := rfl
      have mem : label (q.map (cell r c)) ∈ t := by rw [loc]; exact (eq' v).mp head
      have m := one _ good mem
      have tight := mass (board r c) (S q) (S (q.map (cell r c)))
        (fun x => (NineNormalize.transportS r c q x).symm) w
      change (∑ x ∈ S q,w (board r c x)) ≤ fee (e v)
      rw [tight,←loc]
      exact m
  · rw [total,charged,card]
    exact gap
end PEqualNP.Outside.L_meta_9246.PricingTransport

namespace PEqualNP.Outside.L_meta_9246.Indexed
open NineBoard Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
def words : Array Nat := #[27,30,39,45,54,57,75,78,91,94,99,103,107,108,109,110,111,114,118,120,121,122,123,126,135,141,147,151,155,156,157,158,159,167,173,177,180,181,182,183,185,189,198,201,210,214,216,217,218,219,222,225,228,229,230,231,233,237,246,249,267,270,283,286,291,295,299,300,301,302,303,306,310,312,313,314,315,318,331,334,355,364,370,376,387,391,395,396,397,398,399,403,412,419,428,432,433,434,435,436,440,444,450,454,456,457,458,459,462,466,472,480,481,482,483,484,488,492,498,504,519,525,531,535,539,540,541,542,543,551,557,561,564,565,566,567,569,573,579,583,587,588,589,590,591,595,604,611,620,624,625,626,627,628,632,636,647,653,659,668,689,692,705,708,709,710,711,713,717,720,721,722,723,724,728,732,737,740,753,756,774,777,786,790,792,793,794,795,798,801,804,805,806,807,809,813,822,825,834,838,840,841,842,843,846,850,856,864,865,866,867,868,872,876,882,888,897,900,901,902,903,905,909,912,913,914,915,916,920,924,929,932,945,948,966,969,978,984,993,996]
def inverse : Array Nat := #[240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,0,240,240,1,240,240,240,240,240,240,240,240,2,240,240,240,240,240,3,240,240,240,240,240,240,240,240,4,240,240,5,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,6,240,240,7,240,240,240,240,240,240,240,240,240,240,240,240,8,240,240,9,240,240,240,240,10,240,240,240,11,240,240,240,12,13,14,15,16,240,240,17,240,240,240,18,240,19,20,21,22,240,240,23,240,240,240,240,240,240,240,240,24,240,240,240,240,240,25,240,240,240,240,240,26,240,240,240,27,240,240,240,28,29,30,31,32,240,240,240,240,240,240,240,33,240,240,240,240,240,34,240,240,240,35,240,240,36,37,38,39,240,40,240,240,240,41,240,240,240,240,240,240,240,240,42,240,240,43,240,240,240,240,240,240,240,240,44,240,240,240,45,240,46,47,48,49,240,240,50,240,240,51,240,240,52,53,54,55,240,56,240,240,240,57,240,240,240,240,240,240,240,240,58,240,240,59,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,60,240,240,61,240,240,240,240,240,240,240,240,240,240,240,240,62,240,240,63,240,240,240,240,64,240,240,240,65,240,240,240,66,67,68,69,70,240,240,71,240,240,240,72,240,73,74,75,76,240,240,77,240,240,240,240,240,240,240,240,240,240,240,240,78,240,240,79,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,80,240,240,240,240,240,240,240,240,81,240,240,240,240,240,82,240,240,240,240,240,83,240,240,240,240,240,240,240,240,240,240,84,240,240,240,85,240,240,240,86,87,88,89,90,240,240,240,91,240,240,240,240,240,240,240,240,92,240,240,240,240,240,240,93,240,240,240,240,240,240,240,240,94,240,240,240,95,96,97,98,99,240,240,240,100,240,240,240,101,240,240,240,240,240,102,240,240,240,103,240,104,105,106,107,240,240,108,240,240,240,109,240,240,240,240,240,110,240,240,240,240,240,240,240,111,112,113,114,115,240,240,240,116,240,240,240,117,240,240,240,240,240,118,240,240,240,240,240,119,240,240,240,240,240,240,240,240,240,240,240,240,240,240,120,240,240,240,240,240,121,240,240,240,240,240,122,240,240,240,123,240,240,240,124,125,126,127,128,240,240,240,240,240,240,240,129,240,240,240,240,240,130,240,240,240,131,240,240,132,133,134,135,240,136,240,240,240,137,240,240,240,240,240,138,240,240,240,139,240,240,240,140,141,142,143,144,240,240,240,145,240,240,240,240,240,240,240,240,146,240,240,240,240,240,240,147,240,240,240,240,240,240,240,240,148,240,240,240,149,150,151,152,153,240,240,240,154,240,240,240,155,240,240,240,240,240,240,240,240,240,240,156,240,240,240,240,240,157,240,240,240,240,240,158,240,240,240,240,240,240,240,240,159,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,160,240,240,161,240,240,240,240,240,240,240,240,240,240,240,240,162,240,240,163,164,165,166,240,167,240,240,240,168,240,240,169,170,171,172,173,240,240,240,174,240,240,240,175,240,240,240,240,176,240,240,177,240,240,240,240,240,240,240,240,240,240,240,240,178,240,240,179,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,180,240,240,181,240,240,240,240,240,240,240,240,182,240,240,240,183,240,184,185,186,187,240,240,188,240,240,189,240,240,190,191,192,193,240,194,240,240,240,195,240,240,240,240,240,240,240,240,196,240,240,197,240,240,240,240,240,240,240,240,198,240,240,240,199,240,200,201,202,203,240,240,204,240,240,240,205,240,240,240,240,240,206,240,240,240,240,240,240,240,207,208,209,210,211,240,240,240,212,240,240,240,213,240,240,240,240,240,214,240,240,240,240,240,215,240,240,240,240,240,240,240,240,216,240,240,217,218,219,220,240,221,240,240,240,222,240,240,223,224,225,226,227,240,240,240,228,240,240,240,229,240,240,240,240,230,240,240,231,240,240,240,240,240,240,240,240,240,240,240,240,232,240,240,233,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,234,240,240,235,240,240,240,240,240,240,240,240,236,240,240,240,240,240,237,240,240,240,240,240,240,240,240,238,240,240,239,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240]
def atRow (i : Nat) (p : P) : H := Fin.ofNat 4 ((words[i]! >>> (2*(4-p.val))) % 4)
def index (x : X) := inverse[256*(x 0).val+64*(x 1).val+16*(x 2).val+4*(x 3).val+(x 4).val]!
theorem indexed : ∀ i : Fin 240, onto (atRow i.val) = true ∧ index (atRow i.val) = i.val := by decide +kernel
theorem decoded : ∀ x : X, onto x = true → index x < 240 ∧ ∀ p : P, atRow (index x) p = x p := by decide +kernel
def row (i : Fin 240) : X := atRow i.val
theorem inj : Function.Injective row := by
  intro i j e
  apply Fin.ext
  exact (indexed i).2.symm.trans ((congrArg index e).trans (indexed j).2)
theorem image : (Finset.univ : Finset (Fin 240)).image row = U := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(indexed i).1⟩
  · intro hx
    have o : onto x = true := (Finset.mem_filter.mp hx).2
    have h := decoded x o
    exact Finset.mem_image.mpr ⟨⟨index x,h.1⟩,Finset.mem_univ _,funext h.2⟩
theorem mass (w : X → Nat) : (∑ x ∈ U,w x) = ∑ i : Fin 240,w (row i) := by
  classical
  rw [←image,Finset.sum_image]
  exact fun a _ b _ h => inj h
def heading (v : V) := 4*v.1.val+v.2.val
def flags : Array Nat := #[0xfffffffffffffff,0xfffffffffffffff000000000000000,0xfffffffffffffff000000000000000000000000000000,0xfffffffffffffff000000000000000000000000000000000000000000000,0x3ffff00000000003ffff00000000003ffff00000000000003f,0xffffc0000000000ffffc0000000000000fc0000000000000ffffc0,0x3ffff00000000000003f00000000000003ffff00000000003ffff000000,0xfc0000000000000ffffc0000000000ffffc0000000000ffffc0000000000,0xc007f001fc0003001fc3001fc0003001fc007f0c00030000c00030000c0,0x303f800060001fc0fe00c0060001fc00600018000000c007f001fc000303,0xc0c0003f800fe003000000180006003f80006003007f03f800060001fc0c,0x30000c00030000c00030fe003f800c0003f800c3f800c0003f800fe0030,0x51478147a04020451e0541ea04080447a047a81500810008100804020400,0x86881e080093c09a207a120008f2090800880020010204f024f209040814,0x281020904f240f2040800400110010904f1000485e045903c90010781161,0x204020100810008100a815e205e22010205782a078a2040205e281e28a,0xa2b882b8c100410ae20a8e34201020b8c138d08a02080010401020082000,0x49416501022ca22505952040432c42010201010004100b288b2c42104028,0x1402084234d114d0082000808040804234c20204a9a0a445344080a68292,0x41004080208001040510b1c831d0408042c715047508200831d411d45]
def doubles : Array Nat := #[0xfffffffffffffffffffffffffffffffffffffffffffff0185c18270a24ff,0xffffffffffffffffffffffffffffff096289192fc512cfffffffffffffff,0xfffffffffffffff348a3f498914690ffffffffffffffffffffffffffffff,0xff2450e4183a180fffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffc0617ffffffffffc1827ffffffffffc2893fffffffffffffff,0xffffff0962bffffffffff2464bffffffffffffffffffffffffffff144b3f,0xfcd228ffffffffffffffffffffffffffffd2624ffffffffffd4690ffffff,0xfffffffffffffffc9143ffffffffffe4183ffffffffffe8603ffffffffff,0xf3ff83ffe17ffffffe0fcffe27ffffffe17ff89f3fffffffffffffffffff,0xcfc97fffffffe2bf25ff3ffffffe4bfffffffffffffffff8affe4bfffffc,0x3fffffd27ff51fffffffffffffffffd27ffffffcffa4fd47fffffffe93f3,0xfffffffffffffffffffcf91ffe87ffffffe47ff3f07ffffffe87ffc1ffcf,0xaeb8ffb8dffffffae3febe35ffffffb8dff8d7faffffffffffffffffffff,0x797fe5ffffecbfe5ff95efffff2dfefffffffffffffffb2ffb2dfeffffeb,0xd7ffff7fb4dff4dfffffffffffffff7fb4fffff7a9ffa7fd37ffffa7fe9e,0xffffffffffffffffffff5feb1ffb1dffffffac7d7fc75ffffffb1dff1d75,0x5d47ff47bffffff51ffd71ebffffff47bfc7aff5ffffffffffffffffffff,0xb6bf9effffd3dfdafe7adffffcf3fdfffffffffffffff4f7f4f3fdffffd7,0xebffffbfcf2fef2fffffffffffffffbfcf3ffffb5e7f5bfbcbffff79fd6d,0xffffffffffffffffffffaff5e3fde2ffffffd78ebff8affffffde2ffe2ba]
theorem vectors : ∀ v : V, ∀ i : Fin 240,
    (flags[heading v]!).testBit i.val = bit (row i) v ∧
    (doubles[heading v]!).testBit i.val = twin (row i) v := by decide +kernel
def mask : List V → Nat
  | [] => 0
  | v::vs => flags[heading v]! &&& (doubles[heading v]! ||| mask vs)
theorem test (q : List V) (i : Fin 240) : (mask q).testBit i.val = caught q (row i) := by
  induction q with
  | nil => simp [mask,caught]
  | cons v vs ih =>
    simp only [mask,caught,Nat.testBit_and,Nat.testBit_or,(vectors v i).1,(vectors v i).2,ih]
theorem submass (q : List V) (w : X → Nat) :
    (∑ x ∈ S q,w x) = ∑ i : Fin 240, if (mask q).testBit i.val then w (row i) else 0 := by
  classical
  simp only [S,Finset.sum_filter]
  rw [mass]
  simp only [test]
end PEqualNP.Outside.L_meta_9246.Indexed

namespace PEqualNP.Outside.L_meta_9246.Indexed
open NineBoard
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def catalogue : Array (Array Nat) := #[
#[0x185c18271fffff,0x185c1827fe6fff,0x185d5fff0a24ff,0x185ffeb70a24ff,0xe9ffc18270a24ff,0xffe5c18270a24ff,0x185c18277e7fff,0x185c18279fefff,0x185dfebf0a24ff,0x185f5ff70a24ff,0xefe7c18270a24ff,0xf9fdc18270a24ff,0x185c1827beefff,0x185c18275f7fff,0x185f7ef70a24ff,0x185ddfbf0a24ff,0xfbedc18270a24ff,0xedf7c18270a24ff,0x18fc19ff0a27ff,0x1ffc186f0a27ff,0x1585c1e270bfcff,0x3f85c1e270ab4ff,0xc185e9827fe24ff,0xc185ff827ca24ff,0x1bfc187f0a27ff,0x1cfc19ef0a27ff,0x1f85c1e270abcff,0x3585c1e270bf4ff,0xc185ef827ce24ff,0xc185f9827fa24ff,0x1dfc18ef0a27ff,0x1afc197f0a27ff,0x3785c1e270af4ff,0x1d85c1e270bbcff,0xc185fb827da24ff,0xc185ed827ee24ff,0x387cfa2f0e2cff,0x4f87c382f0e2cff,0x1195d18377a35ff,0x91bdd18372a34ff,0x21c5e19278be6ff,0x21c5e1de78b24ff,0xf87c3a2f0e2cff,0x4387cf82f0e2cff,0x11bdd18372a35ff,0x9195d18377a34ff,0x21c5e19e78b26ff,0x21c5e1d278be4ff,0x4787c782f0e2cff,0xb87cba2f0e2cff,0x919dd18373a34ff,0x11b5d18376a35ff,0x21c5e1d678b64ff,0x21c5e19a78ba6ff,0x38df3c671a64ff,0xb38dc38671a64ff,0x595c58a7aea6ff,0x45d7c58a72aa4ff,0x9a5c99274b3dff,0x9a5c9b3f4b24ff,0x338dc3c671a64ff,0x838df38671a64ff,0x5d7c58a72aa6ff,0x4595c58a7aea4ff,0x9a5c993f4b25ff,0x9a5c9b274b3cff,0x938dd38671a64ff,0x238de3c671a64ff,0x4597c58a72ea4ff,0x5d5c58a7aaa6ff,0x9a5c9b2f4b2cff,0x9a5c99374b35ff],
#[0x96289192fc7fff000000000000000,0x96289192fff9bf000000000000000,0x9629b7fffc512c000000000000000,0x962bffb6fc512c000000000000000,0xed7fc9192fc512c000000000000000,0xfffa89192fc512c000000000000000,0x96289192fdf9ff000000000000000,0x96289192fe7fbf000000000000000,0x9629ffb7fc512c000000000000000,0x962bb7fefc512c000000000000000,0xeffac9192fc512c000000000000000,0xfd7f89192fc512c000000000000000,0x96289192fefbbf000000000000000,0x96289192fd7dff000000000000000,0x962bbfbefc512c000000000000000,0x9629f7f7fc512c000000000000000,0xfdfb89192fc512c000000000000000,0xef7ec9192fc512c000000000000000,0x963c91fffc512f000000000000000,0x97fc919bfc512f000000000000000,0x1b6289792fc57fc000000000000000,0x3fe289792fc536c000000000000000,0xc962ad192fff92c000000000000000,0xc962bf992ff512c000000000000000,0x96fc919ffc512f000000000000000,0x973c91fbfc512f000000000000000,0x1fe289792fc537c000000000000000,0x3b6289792fc57ec000000000000000,0xc962af992ff592c000000000000000,0xc962bd192fff12c000000000000000,0x977c91bbfc512f000000000000000,0x96bc91dffc512f000000000000000,0x3be289792fc53ec000000000000000,0x1f6289792fc577c000000000000000,0xc962bd992ff712c000000000000000,0xc962af192ffd92c000000000000000,0x9e2cfb93fc593c000000000000000,0x4fe2c9993fc593c000000000000000,0x196699196fdf16d000000000000000,0x996f99196fcd16c000000000000000,0x2972a91d2fe57ae000000000000000,0x2972a95fafe552c000000000000000,0xfe2c9b93fc593c000000000000000,0x49e2cf993fc593c000000000000000,0x196f99196fcd16d000000000000000,0x996699196fdf16c000000000000000,0x2972a91fafe552e000000000000000,0x2972a95d2fe57ac000000000000000,0x4be2cb993fc593c000000000000000,0xde2cdb93fc593c000000000000000,0x996799196fcf16c000000000000000,0x196e99196fdd16d000000000000000,0x2972a95dafe55ac000000000000000,0x2972a91f2fe572e000000000000000,0x9e3b9d9afc71ac000000000000000,0xb9e38999afc71ac000000000000000,0xb668b1b2fedb2e000000000000000,0x4b76cb1b2fcd32c000000000000000,0xd6a8d1d2fd557d000000000000000,0xd6a8d3d7fd552c000000000000000,0x39e389d9afc71ac000000000000000,0x89e3b999afc71ac000000000000000,0xb76cb1b2fcd32e000000000000000,0x4b668b1b2fedb2c000000000000000,0xd6a8d1d7fd552d000000000000000,0xd6a8d3d2fd557c000000000000000,0x99e39999afc71ac000000000000000,0x29e3a9d9afc71ac000000000000000,0x4b66cb1b2fcdb2c000000000000000,0xb768b1b2fed32e000000000000000,0xd6a8d3d3fd553c000000000000000,0xd6a8d1d6fd556d000000000000000],
#[0x348a3f498915fff000000000000000000000000000000,0x348a3f49893feb7000000000000000000000000000000,0x348a3f6dffd4690000000000000000000000000000000,0x348a3fffed94690000000000000000000000000000000,0xfd9fff498914690000000000000000000000000000000,0xfffe3f498914690000000000000000000000000000000,0x348a3f49891febf000000000000000000000000000000,0x348a3f498935ff7000000000000000000000000000000,0x348a3f7fedd4690000000000000000000000000000000,0x348a3fedff94690000000000000000000000000000000,0xfdfe7f498914690000000000000000000000000000000,0xff9fbf498914690000000000000000000000000000000,0x348a3f498937ef7000000000000000000000000000000,0x348a3f49891dfbf000000000000000000000000000000,0x348a3fefef94690000000000000000000000000000000,0x348a3f7dfdd4690000000000000000000000000000000,0xffbebf498914690000000000000000000000000000000,0xfddf7f498914690000000000000000000000000000000,0x348aff499fd4693000000000000000000000000000000,0x349fff498b54693000000000000000000000000000000,0x36ca3f49e9147fc000000000000000000000000000000,0x3fea3f49e9146d8000000000000000000000000000000,0xf48a3fd9893fe90000000000000000000000000000000,0xf48a3fff893c690000000000000000000000000000000,0x348fff498bd4693000000000000000000000000000000,0x349aff499f54693000000000000000000000000000000,0x37ea3f49e9146dc000000000000000000000000000000,0x3eca3f49e9147f8000000000000000000000000000000,0xf48a3fdf893ce90000000000000000000000000000000,0xf48a3ff9893f690000000000000000000000000000000,0x349bff498f54693000000000000000000000000000000,0x348eff499bd4693000000000000000000000000000000,0x3eea3f49e9146f8000000000000000000000000000000,0x37ca3f49e9147dc000000000000000000000000000000,0xf48a3ffb893d690000000000000000000000000000000,0xf48a3fdd893ee90000000000000000000000000000000,0x34aa7f5fa954e94000000000000000000000000000000,0x75ea7f4b8954e94000000000000000000000000000000,0x368b3f69899f699000000000000000000000000000000,0xb68fbf698996698000000000000000000000000000000,0x3c9a3fc999347f2000000000000000000000000000000,0x3c9a3fc9df34790000000000000000000000000000000,0x35ea7f4ba954e94000000000000000000000000000000,0x74aa7f5f8954e94000000000000000000000000000000,0x368fbf698996699000000000000000000000000000000,0xb68b3f69899f698000000000000000000000000000000,0x3c9a3fc99f34792000000000000000000000000000000,0x3c9a3fc9d9347f0000000000000000000000000000000,0x74ea7f4f8954e94000000000000000000000000000000,0x35aa7f5ba954e94000000000000000000000000000000,0xb68bbf698997698000000000000000000000000000000,0x368f3f69899e699000000000000000000000000000000,0x3c9a3fc9db347b0000000000000000000000000000000,0x3c9a3fc99d347d2000000000000000000000000000000,0x34aabfebcb156b0000000000000000000000000000000,0xbeaabf4b8b156b0000000000000000000000000000000,0x34cb3f4d8d36ed2000000000000000000000000000000,0x74db7f4d8d166d0000000000000000000000000000000,0x358e3f59991c79d000000000000000000000000000000,0x358e3f59b9dc790000000000000000000000000000000,0x3eaabf4bcb156b0000000000000000000000000000000,0xb4aabfeb8b156b0000000000000000000000000000000,0x34db7f4d8d166d2000000000000000000000000000000,0x74cb3f4d8d36ed0000000000000000000000000000000,0x358e3f5999dc791000000000000000000000000000000,0x358e3f59b91c79c000000000000000000000000000000,0xb6aabf6b8b156b0000000000000000000000000000000,0x3caabfcbcb156b0000000000000000000000000000000,0x74cb7f4d8d16ed0000000000000000000000000000000,0x34db3f4d8d366d2000000000000000000000000000000,0x358e3f59b95c794000000000000000000000000000000,0x358e3f59999c799000000000000000000000000000000],
#[0xff2450e4183a7ff000000000000000000000000000000000000000000000,0xff2450e4183ff97000000000000000000000000000000000000000000000,0xff2450ed7ffa180000000000000000000000000000000000000000000000,0xff2450fffaba180000000000000000000000000000000000000000000000,0xfff67fe4183a180000000000000000000000000000000000000000000000,0xfffff8e4183a180000000000000000000000000000000000000000000000,0xff2450e4183bf9f000000000000000000000000000000000000000000000,0xff2450e4183e7f7000000000000000000000000000000000000000000000,0xff2450effafa180000000000000000000000000000000000000000000000,0xff2450fd7fba180000000000000000000000000000000000000000000000,0xfff7f9e4183a180000000000000000000000000000000000000000000000,0xfffe7ee4183a180000000000000000000000000000000000000000000000,0xff2450e4183efb7000000000000000000000000000000000000000000000,0xff2450e4183b7df000000000000000000000000000000000000000000000,0xff2450fdfbba180000000000000000000000000000000000000000000000,0xff2450ef7efa180000000000000000000000000000000000000000000000,0xfffefae4183a180000000000000000000000000000000000000000000000,0xfff77de4183a180000000000000000000000000000000000000000000000,0xff2453e41ffa183000000000000000000000000000000000000000000000,0xff247fe4197a183000000000000000000000000000000000000000000000,0xff2d50e4783a1fc000000000000000000000000000000000000000000000,0xff3fd0e4783a1a8000000000000000000000000000000000000000000000,0xffe450f6183ff80000000000000000000000000000000000000000000000,0xffe450ff983f180000000000000000000000000000000000000000000000,0xff245fe419fa183000000000000000000000000000000000000000000000,0xff2473e41f7a183000000000000000000000000000000000000000000000,0xff2fd0e4783a1ac000000000000000000000000000000000000000000000,0xff3d50e4783a1f8000000000000000000000000000000000000000000000,0xffe450f7983f380000000000000000000000000000000000000000000000,0xffe450fe183fd80000000000000000000000000000000000000000000000,0xff2477e41b7a183000000000000000000000000000000000000000000000,0xff245be41dfa183000000000000000000000000000000000000000000000,0xff3dd0e4783a1b8000000000000000000000000000000000000000000000,0xff2f50e4783a1ec000000000000000000000000000000000000000000000,0xffe450fe983f580000000000000000000000000000000000000000000000,0xffe450f7183fb80000000000000000000000000000000000000000000000,0xff24d1e7b87a384000000000000000000000000000000000000000000000,0xff67d1e4987a384000000000000000000000000000000000000000000000,0xff2c54ec18bbd89000000000000000000000000000000000000000000000,0xffac5eec18ba988000000000000000000000000000000000000000000000,0xff3470f41c3e1f2000000000000000000000000000000000000000000000,0xff3470f45f3e1c0000000000000000000000000000000000000000000000,0xff27d1e4b87a384000000000000000000000000000000000000000000000,0xff64d1e7987a384000000000000000000000000000000000000000000000,0xff2c5eec18ba989000000000000000000000000000000000000000000000,0xffac54ec18bbd88000000000000000000000000000000000000000000000,0xff3470f41f3e1c2000000000000000000000000000000000000000000000,0xff3470f45c3e1f0000000000000000000000000000000000000000000000,0xff65d1e5987a384000000000000000000000000000000000000000000000,0xff26d1e6b87a384000000000000000000000000000000000000000000000,0xffac56ec18bad88000000000000000000000000000000000000000000000,0xff2c5cec18bb989000000000000000000000000000000000000000000000,0xff3470f45d3e1d0000000000000000000000000000000000000000000000,0xff3470f41e3e1e2000000000000000000000000000000000000000000000,0xff24d2fcd93a590000000000000000000000000000000000000000000000,0xffbcd2e4993a590000000000000000000000000000000000000000000000,0xff2554e51a3eba2000000000000000000000000000000000000000000000,0xff6575e51a3a9a0000000000000000000000000000000000000000000000,0xff2658e61c3b1cd000000000000000000000000000000000000000000000,0xff2658e63cfb1c0000000000000000000000000000000000000000000000,0xff3cd2e4d93a590000000000000000000000000000000000000000000000,0xffa4d2fc993a590000000000000000000000000000000000000000000000,0xff2575e51a3a9a2000000000000000000000000000000000000000000000,0xff6554e51a3eba0000000000000000000000000000000000000000000000,0xff2658e61cfb1c1000000000000000000000000000000000000000000000,0xff2658e63c3b1cc000000000000000000000000000000000000000000000,0xffacd2ec993a590000000000000000000000000000000000000000000000,0xff34d2f4d93a590000000000000000000000000000000000000000000000,0xff6555e51a3aba0000000000000000000000000000000000000000000000,0xff2574e51a3e9a2000000000000000000000000000000000000000000000,0xff2658e63c7b1c4000000000000000000000000000000000000000000000,0xff2658e61cbb1c9000000000000000000000000000000000000000000000],
#[0x617000000000001827000000000007fff00000000000003f,0x61700000000000182700000000003f9bf00000000000003f,0x617000000000015fff00000000000289300000000000003f,0x61700000000003feb700000000000289300000000000003f,0x3a7ff00000000000182700000000000289300000000000003f,0x3ff9700000000000182700000000000289300000000000003f,0x61700000000000182700000000001f9ff00000000000003f,0x617000000000001827000000000027fbf00000000000003f,0x61700000000001febf00000000000289300000000000003f,0x617000000000035ff700000000000289300000000000003f,0x3bf9f00000000000182700000000000289300000000000003f,0x3e7f700000000000182700000000000289300000000000003f,0x61700000000000182700000000002fbbf00000000000003f,0x617000000000001827000000000017dff00000000000003f,0x617000000000037ef700000000000289300000000000003f,0x61700000000001dfbf00000000000289300000000000003f,0x3efb700000000000182700000000000289300000000000003f,0x3b7df00000000000182700000000000289300000000000003f,0x63f0000000000019ff00000000000289f00000000000003f,0x7ff00000000000186f00000000000289f00000000000003f,0x5617000000000001e27000000000002ff300000000000003f,0xfe17000000000001e27000000000002ad300000000000003f,0x3061700000000002982700000000003f89300000000000003f,0x3061700000000003f82700000000003289300000000000003f,0x6ff00000000000187f00000000000289f00000000000003f,0x73f0000000000019ef00000000000289f00000000000003f,0x7e17000000000001e27000000000002af300000000000003f,0xd617000000000001e27000000000002fd300000000000003f,0x3061700000000002f82700000000003389300000000000003f,0x3061700000000003982700000000003e89300000000000003f,0x77f0000000000018ef00000000000289f00000000000003f,0x6bf00000000000197f00000000000289f00000000000003f,0xde17000000000001e27000000000002bd300000000000003f,0x7617000000000001e27000000000002ef300000000000003f,0x3061700000000003b82700000000003689300000000000003f,0x3061700000000002d82700000000003b89300000000000003f,0xe1f00000000000fa2f0000000000038b300000000000003f,0x13e1f00000000000382f0000000000038b300000000000003f,0x465700000000001183700000000001e8d700000000000003f,0x246f700000000001183700000000000a8d300000000000003f,0x8717000000000021927000000000022f9b00000000000003f,0x8717000000000021de7000000000022c9300000000000003f,0x3e1f000000000003a2f0000000000038b300000000000003f,0x10e1f00000000000f82f0000000000038b300000000000003f,0x46f700000000001183700000000000a8d700000000000003f,0x2465700000000001183700000000001e8d300000000000003f,0x87170000000000219e7000000000022c9b00000000000003f,0x8717000000000021d27000000000022f9300000000000003f,0x11e1f00000000000782f0000000000038b300000000000003f,0x2e1f00000000000ba2f0000000000038b300000000000003f,0x2467700000000001183700000000000e8d300000000000003f,0x46d700000000001183700000000001a8d700000000000003f,0x8717000000000021d67000000000022d9300000000000003f,0x87170000000000219a7000000000022e9b00000000000003f,0xe37000000000033c6700000000000699300000000000003f,0x2ce3700000000000386700000000000699300000000000003f,0x16570000000000058a700000000002ba9b00000000000003f,0x1175f0000000000058a700000000000aa9300000000000003f,0x2697000000000009927000000000012cf700000000000003f,0x2697000000000009b3f000000000012c9300000000000003f,0xce37000000000003c6700000000000699300000000000003f,0x20e3700000000003386700000000000699300000000000003f,0x175f0000000000058a700000000000aa9b00000000000003f,0x116570000000000058a700000000002ba9300000000000003f,0x269700000000000993f000000000012c9700000000000003f,0x2697000000000009b27000000000012cf300000000000003f,0x24e3700000000001386700000000000699300000000000003f,0x8e37000000000023c6700000000000699300000000000003f,0x1165f0000000000058a700000000000ba9300000000000003f,0x17570000000000058a700000000002aa9b00000000000003f,0x2697000000000009b2f000000000012cb300000000000003f,0x2697000000000009937000000000012cd700000000000003f],
#[0x96280000000000246480000000000000fc00000000000001fffc0,0x96280000000000246480000000000000fc0000000000000fe6fc0,0x962800000000006dffc0000000000000fc0000000000000144b00,0x96280000000000ffed80000000000000fc0000000000000144b00,0xed7fc0000000000246480000000000000fc0000000000000144b00,0xfffa80000000000246480000000000000fc0000000000000144b00,0x96280000000000246480000000000000fc00000000000007e7fc0,0x96280000000000246480000000000000fc00000000000009fefc0,0x962800000000007fedc0000000000000fc0000000000000144b00,0x96280000000000edff80000000000000fc0000000000000144b00,0xeffac0000000000246480000000000000fc0000000000000144b00,0xfd7f80000000000246480000000000000fc0000000000000144b00,0x96280000000000246480000000000000fc0000000000000beefc0,0x96280000000000246480000000000000fc00000000000005f7fc0,0x96280000000000efef80000000000000fc0000000000000144b00,0x962800000000007dfdc0000000000000fc0000000000000144b00,0xfdfb80000000000246480000000000000fc0000000000000144b00,0xef7ec0000000000246480000000000000fc0000000000000144b00,0x963c0000000000247fc0000000000000fc0000000000000144bc0,0x97fc00000000002466c0000000000000fc0000000000000144bc0,0x1b628000000000025e480000000000000fc000000000000015ff00,0x3fe28000000000025e480000000000000fc000000000000014db00,0xc96280000000000b46480000000000000fc0000000000000fe4b00,0xc96280000000000fe6480000000000000fc0000000000000d44b00,0x96fc00000000002467c0000000000000fc0000000000000144bc0,0x973c0000000000247ec0000000000000fc0000000000000144bc0,0x1fe28000000000025e480000000000000fc000000000000014df00,0x3b628000000000025e480000000000000fc000000000000015fb00,0xc96280000000000be6480000000000000fc0000000000000d64b00,0xc96280000000000f46480000000000000fc0000000000000fc4b00,0x977c0000000000246ec0000000000000fc0000000000000144bc0,0x96bc00000000002477c0000000000000fc0000000000000144bc0,0x3be28000000000025e480000000000000fc000000000000014fb00,0x1f628000000000025e480000000000000fc000000000000015df00,0xc96280000000000f66480000000000000fc0000000000000dc4b00,0xc96280000000000bc6480000000000000fc0000000000000f64b00,0x9e2c00000000003ee4c0000000000000fc0000000000000164f00,0x4fe2c00000000002664c0000000000000fc0000000000000164f00,0x196680000000000646580000000000000fc00000000000007c5b40,0x996f80000000000646580000000000000fc0000000000000345b00,0x297280000000000a47480000000000000fc000000000000095eb80,0x297280000000000a57e80000000000000fc0000000000000954b00,0xfe2c000000000026e4c0000000000000fc0000000000000164f00,0x49e2c00000000003e64c0000000000000fc0000000000000164f00,0x196f80000000000646580000000000000fc0000000000000345b40,0x996680000000000646580000000000000fc00000000000007c5b00,0x297280000000000a47e80000000000000fc0000000000000954b80,0x297280000000000a57480000000000000fc000000000000095eb00,0x4be2c00000000002e64c0000000000000fc0000000000000164f00,0xde2c000000000036e4c0000000000000fc0000000000000164f00,0x996780000000000646580000000000000fc00000000000003c5b00,0x196e80000000000646580000000000000fc0000000000000745b40,0x297280000000000a57680000000000000fc0000000000000956b00,0x297280000000000a47c80000000000000fc000000000000095cb80,0x9e380000000000e76680000000000000fc00000000000001c6b00,0xb9e380000000000266680000000000000fc00000000000001c6b00,0xb66800000000002c6c80000000000000fc0000000000000b6cb80,0x4b76c00000000002c6c80000000000000fc000000000000034cb00,0xd6a80000000000347480000000000000fc0000000000000555f40,0xd6a8000000000034f5c0000000000000fc0000000000000554b00,0x39e380000000000276680000000000000fc00000000000001c6b00,0x89e380000000000e66680000000000000fc00000000000001c6b00,0xb76c00000000002c6c80000000000000fc000000000000034cb80,0x4b66800000000002c6c80000000000000fc0000000000000b6cb00,0xd6a800000000003475c0000000000000fc0000000000000554b40,0xd6a8000000000034f480000000000000fc0000000000000555f00,0x99e380000000000666680000000000000fc00000000000001c6b00,0x29e380000000000a76680000000000000fc00000000000001c6b00,0x4b66c00000000002c6c80000000000000fc000000000000036cb00,0xb76800000000002c6c80000000000000fc0000000000000b4cb80,0xd6a8000000000034f4c0000000000000fc0000000000000554f00,0xd6a80000000000347580000000000000fc0000000000000555b40],
#[0xd22800000000000003f000000000000012624000000000015fff000000,0xd22800000000000003f00000000000001262400000000003feb7000000,0xd22800000000000003f00000000000001b7ff000000000014690000000,0xd22800000000000003f00000000000003ffb6000000000014690000000,0x3f67f00000000000003f000000000000012624000000000014690000000,0x3fff800000000000003f000000000000012624000000000014690000000,0xd22800000000000003f00000000000001262400000000001febf000000,0xd22800000000000003f000000000000012624000000000035ff7000000,0xd22800000000000003f00000000000001ffb7000000000014690000000,0xd22800000000000003f00000000000003b7fe000000000014690000000,0x3f7f900000000000003f000000000000012624000000000014690000000,0x3fe7e00000000000003f000000000000012624000000000014690000000,0xd22800000000000003f000000000000012624000000000037ef7000000,0xd22800000000000003f00000000000001262400000000001dfbf000000,0xd22800000000000003f00000000000003bfbe000000000014690000000,0xd22800000000000003f00000000000001f7f7000000000014690000000,0x3fefa00000000000003f000000000000012624000000000014690000000,0x3f77d00000000000003f000000000000012624000000000014690000000,0xd22b00000000000003f00000000000001267f000000000014693000000,0xd27f00000000000003f00000000000001262d000000000014693000000,0xdb2800000000000003f0000000000000127a40000000000147fc000000,0xffa800000000000003f0000000000000127a40000000000146d8000000,0x3d22800000000000003f00000000000003662400000000003fe90000000,0x3d22800000000000003f00000000000003fe2400000000003c690000000,0xd23f00000000000003f00000000000001262f000000000014693000000,0xd26b00000000000003f00000000000001267d000000000014693000000,0xdfa800000000000003f0000000000000127a40000000000146dc000000,0xfb2800000000000003f0000000000000127a40000000000147f8000000,0x3d22800000000000003f000000000000037e2400000000003ce90000000,0x3d22800000000000003f00000000000003e62400000000003f690000000,0xd26f00000000000003f00000000000001263d000000000014693000000,0xd23b00000000000003f00000000000001266f000000000014693000000,0xfba800000000000003f0000000000000127a40000000000146f8000000,0xdf2800000000000003f0000000000000127a40000000000147dc000000,0x3d22800000000000003f00000000000003ee2400000000003d690000000,0x3d22800000000000003f00000000000003762400000000003ee90000000,0xd2a900000000000003f000000000000017ea5000000000014e94000000,0x1d7a900000000000003f000000000000012e25000000000014e94000000,0xda2c00000000000003f00000000000001a62600000000001f699000000,0x2da3e00000000000003f00000000000001a626000000000016698000000,0xf26800000000000003f0000000000000326640000000000347f2000000,0xf26800000000000003f00000000000003277c000000000034790000000,0xd7a900000000000003f000000000000012ea5000000000014e94000000,0x1d2a900000000000003f000000000000017e25000000000014e94000000,0xda3e00000000000003f00000000000001a626000000000016699000000,0x2da2c00000000000003f00000000000001a62600000000001f698000000,0xf26800000000000003f00000000000003267c000000000034792000000,0xf26800000000000003f0000000000000327640000000000347f0000000,0x1d3a900000000000003f000000000000013e25000000000014e94000000,0xd6a900000000000003f000000000000016ea5000000000014e94000000,0x2da2e00000000000003f00000000000001a626000000000017698000000,0xda3c00000000000003f00000000000001a62600000000001e699000000,0xf26800000000000003f00000000000003276c0000000000347b0000000,0xf26800000000000003f0000000000000326740000000000347d2000000,0xd2aa00000000000003f00000000000003af2c0000000000156b0000000,0x2faaa00000000000003f000000000000012e2c0000000000156b0000000,0xd32c00000000000003f000000000000013634000000000036ed2000000,0x1d36d00000000000003f0000000000000136340000000000166d0000000,0xd63800000000000003f00000000000001666400000000001c79d000000,0xd63800000000000003f0000000000000166e700000000001c790000000,0xfaaa00000000000003f000000000000012f2c0000000000156b0000000,0x2d2aa00000000000003f00000000000003ae2c0000000000156b0000000,0xd36d00000000000003f0000000000000136340000000000166d2000000,0x1d32c00000000000003f000000000000013634000000000036ed0000000,0xd63800000000000003f00000000000001666700000000001c791000000,0xd63800000000000003f0000000000000166e400000000001c79c000000,0x2daaa00000000000003f00000000000001ae2c0000000000156b0000000,0xf2aa00000000000003f000000000000032f2c0000000000156b0000000,0x1d32d00000000000003f000000000000013634000000000016ed0000000,0xd36c00000000000003f0000000000000136340000000000366d2000000,0xd63800000000000003f0000000000000166e500000000001c794000000,0xd63800000000000003f00000000000001666600000000001c799000000],
#[0xfc0000000000000c91400000000000e41800000000000e9ffc0000000000,0xfc0000000000000c91400000000000e41800000000000ffe5c0000000000,0xfc0000000000000c91400000000000ed7fc0000000000e86000000000000,0xfc0000000000000c91400000000000fffa80000000000e86000000000000,0xfc0000000000000fd9fc0000000000e41800000000000e86000000000000,0xfc0000000000000fffe00000000000e41800000000000e86000000000000,0xfc0000000000000c91400000000000e41800000000000efe7c0000000000,0xfc0000000000000c91400000000000e41800000000000f9fdc0000000000,0xfc0000000000000c91400000000000effac0000000000e86000000000000,0xfc0000000000000c91400000000000fd7f80000000000e86000000000000,0xfc0000000000000fdfe40000000000e41800000000000e86000000000000,0xfc0000000000000ff9f80000000000e41800000000000e86000000000000,0xfc0000000000000c91400000000000e41800000000000fbedc0000000000,0xfc0000000000000c91400000000000e41800000000000edf7c0000000000,0xfc0000000000000c91400000000000fdfb80000000000e86000000000000,0xfc0000000000000c91400000000000ef7ec0000000000e86000000000000,0xfc0000000000000ffbe80000000000e41800000000000e86000000000000,0xfc0000000000000fddf40000000000e41800000000000e86000000000000,0xfc0000000000000c914c0000000000e41fc0000000000e860c0000000000,0xfc0000000000000c91fc0000000000e41940000000000e860c0000000000,0xfc0000000000000cb5400000000000e47800000000000e87f00000000000,0xfc0000000000000cff400000000000e47800000000000e86a00000000000,0xfc0000000000000f91400000000000f61800000000000ffe000000000000,0xfc0000000000000f91400000000000ff9800000000000fc6000000000000,0xfc0000000000000c917c0000000000e419c0000000000e860c0000000000,0xfc0000000000000c91cc0000000000e41f40000000000e860c0000000000,0xfc0000000000000cbf400000000000e47800000000000e86b00000000000,0xfc0000000000000cf5400000000000e47800000000000e87e00000000000,0xfc0000000000000f91400000000000f79800000000000fce000000000000,0xfc0000000000000f91400000000000fe1800000000000ff6000000000000,0xfc0000000000000c91dc0000000000e41b40000000000e860c0000000000,0xfc0000000000000c916c0000000000e41dc0000000000e860c0000000000,0xfc0000000000000cf7400000000000e47800000000000e86e00000000000,0xfc0000000000000cbd400000000000e47800000000000e87b00000000000,0xfc0000000000000f91400000000000fe9800000000000fd6000000000000,0xfc0000000000000f91400000000000f71800000000000fee000000000000,0xfc0000000000000c93440000000000e7b840000000000e8e100000000000,0xfc0000000000000d9f440000000000e49840000000000e8e100000000000,0xfc0000000000000cb1500000000000ec1880000000000ef6240000000000,0xfc0000000000000eb1780000000000ec1880000000000ea6200000000000,0xfc0000000000000cd1c00000000000f41c00000000000f87c80000000000,0xfc0000000000000cd1c00000000000f45f00000000000f87000000000000,0xfc0000000000000c9f440000000000e4b840000000000e8e100000000000,0xfc0000000000000d93440000000000e79840000000000e8e100000000000,0xfc0000000000000cb1780000000000ec1880000000000ea6240000000000,0xfc0000000000000eb1500000000000ec1880000000000ef6200000000000,0xfc0000000000000cd1c00000000000f41f00000000000f87080000000000,0xfc0000000000000cd1c00000000000f45c00000000000f87c00000000000,0xfc0000000000000d97440000000000e59840000000000e8e100000000000,0xfc0000000000000c9b440000000000e6b840000000000e8e100000000000,0xfc0000000000000eb1580000000000ec1880000000000eb6200000000000,0xfc0000000000000cb1700000000000ec1880000000000ee6240000000000,0xfc0000000000000cd1c00000000000f45d00000000000f87400000000000,0xfc0000000000000cd1c00000000000f41e00000000000f87880000000000,0xfc0000000000000c93480000000000fcd900000000000e96400000000000,0xfc0000000000000ef3480000000000e49900000000000e96400000000000,0xfc0000000000000c95500000000000e51a00000000000fae880000000000,0xfc0000000000000d95d40000000000e51a00000000000ea6800000000000,0xfc0000000000000c99600000000000e61c00000000000ec7340000000000,0xfc0000000000000c99600000000000e63cc0000000000ec7000000000000,0xfc0000000000000cf3480000000000e4d900000000000e96400000000000,0xfc0000000000000e93480000000000fc9900000000000e96400000000000,0xfc0000000000000c95d40000000000e51a00000000000ea6880000000000,0xfc0000000000000d95500000000000e51a00000000000fae800000000000,0xfc0000000000000c99600000000000e61cc0000000000ec7040000000000,0xfc0000000000000c99600000000000e63c00000000000ec7300000000000,0xfc0000000000000eb3480000000000ec9900000000000e96400000000000,0xfc0000000000000cd3480000000000f4d900000000000e96400000000000,0xfc0000000000000d95540000000000e51a00000000000eae800000000000,0xfc0000000000000c95d00000000000e51a00000000000fa6880000000000,0xfc0000000000000c99600000000000e63c40000000000ec7100000000000,0xfc0000000000000c99600000000000e61c80000000000ec7240000000000],
#[0x30001400030000c00002400030003c007f0c00030000c00030000c0,0x30001400030000c0000240003001fc001b0c00030000c00030000c0,0x3000140003000ac3001fc00030001400090000030000c00030000c0,0x3000140003001fc3000b400030001400090000030000c00030000c0,0xc0053001fc00030000c00002400030001400090000030000c00030000c0,0xc007f0019400030000c00002400030001400090000030000c00030000c0,0x30001400030000c0000240003000fc001f0c00030000c00030000c0,0x30001400030000c00002400030013c007b0c00030000c00030000c0,0x3000140003000fc3000bc00030001400090000030000c00030000c0,0x3000140003001ac3001f400030001400090000030000c00030000c0,0xc005f0019c00030000c00002400030001400090000030000c00030000c0,0xc0073001f400030000c00002400030001400090000030000c00030000c0,0x30001400030000c00002400030017c003b0c00030000c00030000c0,0x30001400030000c0000240003000bc005f0c00030000c00030000c0,0x3000140003001bc3000f400030001400090000030000c00030000c0,0x3000140003000ec3001bc00030001400090000030000c00030000c0,0xc0077001b400030000c00002400030001400090000030000c00030000c0,0xc005b001dc00030000c00002400030001400090000030000c00030000c0,0x30003c00030000c0001fc00030001400090c00030000c00030000c0,0x3001fc00030000c00006c00030001400090c00030000c00030000c0,0x2b0001400030000c300024000300014007f0000030000c00030000c0,0x7f0001400030000c300024000300014002d0000030000c00030000c0,0xc00030001400030014c0000240003001fc00090000030000c00030000c0,0xc0003000140003001fc00002400030019400090000030000c00030000c0,0x3000fc00030000c00007c00030001400090c00030000c00030000c0,0x30013c00030000c0001ec00030001400090c00030000c00030000c0,0x3f0001400030000c300024000300014002f0000030000c00030000c0,0x6b0001400030000c300024000300014007d0000030000c00030000c0,0xc00030001400030017c00002400030019c00090000030000c00030000c0,0xc0003000140003001cc0000240003001f400090000030000c00030000c0,0x30017c00030000c0000ec00030001400090c00030000c00030000c0,0x3000bc00030000c00017c00030001400090c00030000c00030000c0,0x6f0001400030000c300024000300014003d0000030000c00030000c0,0x3b0001400030000c300024000300014006f0000030000c00030000c0,0xc0003000140003001dc0000240003001b400090000030000c00030000c0,0xc00030001400030016c0000240003001dc00090000030000c00030000c0,0x70001c00030007c10002c00030001c000b0000030000c00030000c0,0x4001f0001c00030001c00002c00030001c000b0000030000c00030000c0,0x230005400030008c0000340003000f4000d0400030000c00030000c0,0x80023000f400030008c000034000300054000d0000030000c00030000c0,0x430011400030010c00012400030011400790800030000c00030000c0,0x430011400030010c2001e400030011400490000030000c00030000c0,0x1f0001c00030001c10002c00030001c000b0000030000c00030000c0,0x400070001c00030007c00002c00030001c000b0000030000c00030000c0,0x23000f400030008c000034000300054000d0400030000c00030000c0,0x800230005400030008c0000340003000f4000d0000030000c00030000c0,0x430011400030010c0001e400030011400490800030000c00030000c0,0x430011400030010c20012400030011400790000030000c00030000c0,0x4000f0001c00030003c00002c00030001c000b0000030000c00030000c0,0x170001c00030005c10002c00030001c000b0000030000c00030000c0,0x800230007400030008c000034000300074000d0000030000c00030000c0,0x23000d400030008c0000340003000d4000d0400030000c00030000c0,0x430011400030010c20016400030011400590000030000c00030000c0,0x430011400030010c0001a400030011400690800030000c00030000c0,0x70003400030019c20006400030003400190000030000c00030000c0,0x800670003400030001c00006400030003400190000030000c00030000c0,0xb0005400030002c0000a400030015c00290800030000c00030000c0,0x4000b0015c00030002c0000a400030005400290000030000c00030000c0,0x130009400030004c000124000300094004f0400030000c00030000c0,0x130009400030004c10013c00030009400490000030000c00030000c0,0x670003400030001c20006400030003400190000030000c00030000c0,0x800070003400030019c00006400030003400190000030000c00030000c0,0xb0015c00030002c0000a400030005400290800030000c00030000c0,0x4000b0005400030002c0000a400030015c00290000030000c00030000c0,0x130009400030004c00013c00030009400490400030000c00030000c0,0x130009400030004c100124000300094004f0000030000c00030000c0,0x800270003400030009c00006400030003400190000030000c00030000c0,0x470003400030011c20006400030003400190000030000c00030000c0,0x4000b0005c00030002c0000a400030005c00290000030000c00030000c0,0xb0015400030002c0000a400030015400290800030000c00030000c0,0x130009400030004c10012c000300094004b0000030000c00030000c0,0x130009400030004c000134000300094004d0400030000c00030000c0],
#[0x90000600002802400000600004800600018000000c000f001fc000303,0x90000600002802400000600004800600018000000c007f0006c000303,0x90000600002806c00c0060001fc00600018000000c000a00048000300,0x9000060000280fe00c0060000d800600018000000c000a00048000300,0x302d000060001fc02400000600004800600018000000c000a00048000300,0x303f800060001a802400000600004800600018000000c000a00048000300,0x90000600002802400000600004800600018000000c003f0007c000303,0x90000600002802400000600004800600018000000c004f001ec000303,0x90000600002807e00c0060000dc00600018000000c000a00048000300,0x9000060000280ec00c0060001f800600018000000c000a00048000300,0x302f800060001ac02400000600004800600018000000c000a00048000300,0x303d000060001f802400000600004800600018000000c000a00048000300,0x90000600002802400000600004800600018000000c005f000ec000303,0x90000600002802400000600004800600018000000c002f0017c000303,0x9000060000280ee00c0060000f800600018000000c000a00048000300,0x90000600002807c00c0060001dc00600018000000c000a00048000300,0x303d800060001b802400000600004800600018000000c000a00048000300,0x302f000060001ec02400000600004800600018000000c000a00048000300,0x90000600003c0240000060001fc00600018000000c000a00048000303,0x9000060001fc02400000600006c00600018000000c000a00048000303,0x1b0000600002802400c00600004800600018000000c000a001fc000300,0x3f8000600002802400c00600004800600018000000c000a000d8000300,0x3009000060000280b400000600004800600018000000c007f00048000300,0x3009000060000280fe00000600004800600018000000c006a00048000300,0x9000060000fc02400000600007c00600018000000c000a00048000303,0x90000600013c0240000060001ec00600018000000c000a00048000303,0x1f8000600002802400c00600004800600018000000c000a000dc000300,0x3b0000600002802400c00600004800600018000000c000a001f8000300,0x3009000060000280be00000600004800600018000000c006b00048000300,0x3009000060000280f400000600004800600018000000c007e00048000300,0x90000600017c0240000060000ec00600018000000c000a00048000303,0x9000060000bc02400000600017c00600018000000c000a00048000303,0x3b8000600002802400c00600004800600018000000c000a000f8000300,0x1f0000600002802400c00600004800600018000000c000a001dc000300,0x3009000060000280f600000600004800600018000000c006e00048000300,0x3009000060000280bc00000600004800600018000000c007b00048000300,0x98000600002c03e00400600004c00600018000000c000b0004c000300,0x100f8000600002c02600000600004c00600018000000c000b0004c000300,0x190000600006806400000600005800600018000000c003e00058000301,0x2019000060000f806400000600005800600018000000c001a00058000300,0x29000060001280a400000600014800600018000000c004a001e8000302,0x29000060001280a40080060001e800600018000000c004a00148000300,0xf8000600002c02600400600004c00600018000000c000b0004c000300,0x10098000600002c03e00000600004c00600018000000c000b0004c000300,0x19000060000f806400000600005800600018000000c001a00058000301,0x20190000600006806400000600005800600018000000c003e00058000300,0x29000060001280a40000060001e800600018000000c004a00148000302,0x29000060001280a400800600014800600018000000c004a001e8000300,0x100b8000600002c02e00000600004c00600018000000c000b0004c000300,0xd8000600002c03600400600004c00600018000000c000b0004c000300,0x20190000600007806400000600005800600018000000c001e00058000300,0x19000060000e806400000600005800600018000000c003a00058000301,0x29000060001280a400800600016800600018000000c004a00168000300,0x29000060001280a40000060001c800600018000000c004a001c8000302,0x9800060000380e600800600006800600018000000c000e00068000300,0x20398000600003802600000600006800600018000000c000e00068000300,0xb0000600006802c0000060000c800600018000000c005b000c8000302,0x100b0000600016c02c0000060000c800600018000000c001a000c8000300,0xd000060000a803400000600014800600018000000c002a0015c000301,0xd000060000a803400400600015c00600018000000c002a00148000300,0x398000600003802600800600006800600018000000c000e00068000300,0x2009800060000380e600000600006800600018000000c000e00068000300,0xb0000600016c02c0000060000c800600018000000c001a000c8000302,0x100b0000600006802c0000060000c800600018000000c005b000c8000300,0xd000060000a803400000600015c00600018000000c002a00148000301,0xd000060000a803400400600014800600018000000c002a0015c000300,0x20198000600003806600000600006800600018000000c000e00068000300,0x29800060000380a600800600006800600018000000c000e00068000300,0x100b0000600006c02c0000060000c800600018000000c001b000c8000300,0xb0000600016802c0000060000c800600018000000c005a000c8000302,0xd000060000a803400400600014c00600018000000c002a0014c000300,0xd000060000a803400000600015800600018000000c002a00158000301],
#[0xc00012000500030000001800060012000060000024015800060001fc0c,0xc0001200050003000000180006001200006000002403f800060000b40c,0xc0001200050003000000180006001b00006003007f0140000600009000,0xc0001200050003000000180006003f8000600300360140000600009000,0xc0c00036000fe00300000018000600120000600000240140000600009000,0xc0c0003f800f000300000018000600120000600000240140000600009000,0xc0001200050003000000180006001200006000002401f800060000bc0c,0xc00012000500030000001800060012000060000024035800060001f40c,0xc0001200050003000000180006001f8000600300370140000600009000,0xc0001200050003000000180006003b00006003007e0140000600009000,0xc0c00037800f200300000018000600120000600000240140000600009000,0xc0c0003e000fc00300000018000600120000600000240140000600009000,0xc00012000500030000001800060012000060000024037800060000f40c,0xc0001200050003000000180006001200006000002401d800060001bc0c,0xc0001200050003000000180006003b80006003003e0140000600009000,0xc0001200050003000000180006001f0000600300770140000600009000,0xc0c0003e800f400300000018000600120000600000240140000600009000,0xc0c00037000fa00300000018000600120000600000240140000600009000,0xc0001200056003000000180006001200006000007f014000060000900c,0xc00012000fe003000000180006001200006000002d014000060000900c,0xc0001b000500030000001800060012000060030024014000060001fc00,0xc0003f800500030000001800060012000060030024014000060000d800,0xc0c0001200050003000000180006003600006000002403f8000600009000,0xc0c0001200050003000000180006003f80006000002403c0000600009000,0xc000120007e003000000180006001200006000002f014000060000900c,0xc00012000d6003000000180006001200006000007d014000060000900c,0xc0001f800500030000001800060012000060030024014000060000dc00,0xc0003b000500030000001800060012000060030024014000060001f800,0xc0c0001200050003000000180006003780006000002403c8000600009000,0xc0c0001200050003000000180006003e00006000002403f0000600009000,0xc00012000de003000000180006001200006000003d014000060000900c,0xc0001200076003000000180006001200006000006f014000060000900c,0xc0003b800500030000001800060012000060030024014000060000f800,0xc0001f000500030000001800060012000060030024014000060001dc00,0xc0c0001200050003000000180006003e80006000002403d0000600009000,0xc0c0001200050003000000180006003700006000002403e8000600009000,0xc000128005200300000018000600178000600100250148000600009400,0x40c000178005200300000018000600128000600000250148000600009400,0xc0001a00058003000000180006001a00006000002601f0000600009804,0x80c0001a0007c003000000180006001a0000600000260160000600009800,0xc00032000d00030000001800060032000060000064034000060001f008,0xc00032000d0003000000180006003200006002007c0340000600019000,0xc000178005200300000018000600128000600100250148000600009400,0x40c000128005200300000018000600178000600000250148000600009400,0xc0001a0007c003000000180006001a0000600000260160000600009804,0x80c0001a00058003000000180006001a00006000002601f0000600009800,0xc00032000d0003000000180006003200006000007c0340000600019008,0xc00032000d00030000001800060032000060020064034000060001f000,0x40c000138005200300000018000600138000600000250148000600009400,0xc000168005200300000018000600168000600100250148000600009400,0x80c0001a0005c003000000180006001a0000600000260170000600009800,0xc0001a00078003000000180006001a00006000002601e0000600009804,0xc00032000d0003000000180006003200006002006c034000060001b000,0xc00032000d00030000001800060032000060000074034000060001d008,0xc0001280054003000000180006003a80006002002c015000060000b000,0x80c0003a80054003000000180006001280006000002c015000060000b000,0xc00013000580030000001800060013000060000034036800060000d008,0x40c00013000da0030000001800060013000060000034016000060000d000,0xc0001600070003000000180006001600006000006401c0000600019c04,0xc0001600070003000000180006001600006001006701c0000600019000,0xc0003a80054003000000180006001280006002002c015000060000b000,0x80c0001280054003000000180006003a80006000002c015000060000b000,0xc00013000da0030000001800060013000060000034016000060000d008,0x40c00013000580030000001800060013000060000034036800060000d000,0xc0001600070003000000180006001600006000006701c0000600019004,0xc0001600070003000000180006001600006001006401c0000600019c00,0x80c0001a80054003000000180006001a80006000002c015000060000b000,0xc0003280054003000000180006003280006002002c015000060000b000,0x40c000130005a0030000001800060013000060000034016800060000d000,0xc00013000d80030000001800060013000060000034036000060000d008,0xc0001600070003000000180006001600006001006501c0000600019400,0xc0001600070003000000180006001600006000006601c0000600019804],
#[0x30000c00030000c00000900028000c00024000030000c00029800fe0030,0x30000c00030000c00000900028000c00024000030000c0003f800ca0030,0x30000c00030000c00000900028000c0002d000c3f800c00028000c00000,0x30000c00030000c00000900028000c0003f800c35000c00028000c00000,0x30000c00030000c00030d8003f800c00024000030000c00028000c00000,0x30000c00030000c00030fe003c000c00024000030000c00028000c00000,0x30000c00030000c00000900028000c00024000030000c0002f800ce0030,0x30000c00030000c00000900028000c00024000030000c00039800fa0030,0x30000c00030000c00000900028000c0002f800c35800c00028000c00000,0x30000c00030000c00000900028000c0003d000c3f000c00028000c00000,0x30000c00030000c00030de003c800c00024000030000c00028000c00000,0x30000c00030000c00030f8003f000c00024000030000c00028000c00000,0x30000c00030000c00000900028000c00024000030000c0003b800da0030,0x30000c00030000c00000900028000c00024000030000c0002d800ee0030,0x30000c00030000c00000900028000c0003d800c37000c00028000c00000,0x30000c00030000c00000900028000c0002f000c3d800c00028000c00000,0x30000c00030000c00030fa003d000c00024000030000c00028000c00000,0x30000c00030000c00030dc003e800c00024000030000c00028000c00000,0x30000c00030000c00000900029800c0002400003f800c00028000c00030,0x30000c00030000c0000090003f800c00024000032800c00028000c00030,0x30000c00030000c00000b40028000c00024000c30000c00028000fe0000,0x30000c00030000c00000fe0028000c00024000c30000c00028000d40000,0x30000c00030000c00030900028000c00036000030000c0003f800c00000,0x30000c00030000c00030900028000c0003f800030000c0003c000c00000,0x30000c00030000c0000090002f800c00024000033800c00028000c00030,0x30000c00030000c00000900039800c0002400003e800c00028000c00030,0x30000c00030000c00000be0028000c00024000c30000c00028000d60000,0x30000c00030000c00000f40028000c00024000c30000c00028000fc0000,0x30000c00030000c00030900028000c00037800030000c0003c800c00000,0x30000c00030000c00030900028000c0003e000030000c0003f000c00000,0x30000c00030000c0000090003b800c00024000036800c00028000c00030,0x30000c00030000c0000090002d800c0002400003b800c00028000c00030,0x30000c00030000c00000f60028000c00024000c30000c00028000dc0000,0x30000c00030000c00000bc0028000c00024000c30000c00028000f60000,0x30000c00030000c00030900028000c0003e800030000c0003d000c00000,0x30000c00030000c00030900028000c00037000030000c0003e800c00000,0x30000c00030000c00000920028800c00027800430800c00028800c20000,0x30000c00030000c000109e0028800c00024800030800c00028800c20000,0x30000c00030000c00000b0002a000c0002c000031000c0002f000c40010,0x30000c00030000c00020b0002f000c0002c000031000c0002a000c40000,0x30000c00030000c00000d00038000c00034000038000c00038000f80020,0x30000c00030000c00000d00038000c0003400083e000c00038000e00000,0x30000c00030000c000009e0028800c00024800430800c00028800c20000,0x30000c00030000c00010920028800c00027800030800c00028800c20000,0x30000c00030000c00000b0002f000c0002c000031000c0002a000c40010,0x30000c00030000c00020b0002a000c0002c000031000c0002f000c40000,0x30000c00030000c00000d00038000c0003400003e000c00038000e00020,0x30000c00030000c00000d00038000c00034000838000c00038000f80000,0x30000c00030000c00010960028800c00025800030800c00028800c20000,0x30000c00030000c000009a0028800c00026800430800c00028800c20000,0x30000c00030000c00020b0002b000c0002c000031000c0002b000c40000,0x30000c00030000c00000b0002e000c0002c000031000c0002e000c40010,0x30000c00030000c00000d00038000c0003400083a000c00038000e80000,0x30000c00030000c00000d00038000c0003400003c000c00038000f00020,0x30000c00030000c00000920029000c0003c800832000c00029000c80000,0x30000c00030000c00020f20029000c00024800032000c00029000c80000,0x30000c00030000c0000094002a000c00025000034000c0003a800d00020,0x30000c00030000c0001094003a800c00025000034000c0002a000d00000,0x30000c00030000c0000098002c000c00026000038000c0002c000e60010,0x30000c00030000c0000098002c000c00026000439800c0002c000e00000,0x30000c00030000c00000f20029000c00024800832000c00029000c80000,0x30000c00030000c00020920029000c0003c800032000c00029000c80000,0x30000c00030000c0000094003a800c00025000034000c0002a000d00020,0x30000c00030000c0001094002a000c00025000034000c0003a800d00000,0x30000c00030000c0000098002c000c00026000039800c0002c000e00010,0x30000c00030000c0000098002c000c00026000438000c0002c000e60000,0x30000c00030000c00020b20029000c0002c800032000c00029000c80000,0x30000c00030000c00000d20029000c00034800832000c00029000c80000,0x30000c00030000c0001094002a800c00025000034000c0002a800d00000,0x30000c00030000c0000094003a000c00025000034000c0003a000d00020,0x30000c00030000c0000098002c000c00026000438800c0002c000e20000,0x30000c00030000c0000098002c000c00026000039000c0002c000e40010],
#[0x8100804020400204002004080401a047a81500810008100804020400,0x8100804020400204002004080447a041881500810008100804020400,0x8100804020410a0541ea040804008040801000810008100804020400,0x8100804020451e0540a8040804008040801000810008100804020400,0x51048147a040204002040020040804008040801000810008100804020400,0x514781448040204002040020040804008040801000810008100804020400,0x8100804020400204002004080407a041a81500810008100804020400,0x8100804020400204002004080441a047881500810008100804020400,0x8100804020411e0540aa040804008040801000810008100804020400,0x8100804020450a0541e8040804008040801000810008100804020400,0x51078144a040204002040020040804008040801000810008100804020400,0x514481478040204002040020040804008040801000810008100804020400,0x8100804020400204002004080443a043881500810008100804020400,0x8100804020400204002004080405a045a81500810008100804020400,0x8100804020450e0540e8040804008040801000810008100804020400,0x8100804020411a0541aa040804008040801000810008100804020400,0x514581458040204002040020040804008040801000810008100804020400,0x51068146a040204002040020040804008040801000810008100804020400,0x8101a0402040020401ea040804008040801500810008100804020400,0x8147a040204002040062040804008040801500810008100804020400,0x4281008040204002054020040804008047a81000810008100804020400,0x14781008040204002054020040804008042a01000810008100804020400,0x50008100804020441204002004080447a040801000810008100804020400,0x50008100804020451e040020040804448040801000810008100804020400,0x8107a04020400204006a040804008040801500810008100804020400,0x8141a0402040020401e2040804008040801500810008100804020400,0x4781008040204002054020040804008042a81000810008100804020400,0x14281008040204002054020040804008047a01000810008100804020400,0x50008100804020441e04002004080444a040801000810008100804020400,0x500081008040204512040020040804478040801000810008100804020400,0x8143a0402040020400e2040804008040801500810008100804020400,0x8105a04020400204016a040804008040801500810008100804020400,0x14381008040204002054020040804008043a01000810008100804020400,0x4681008040204002054020040804008046a81000810008100804020400,0x500081008040204516040020040804458040801000810008100804020400,0x50008100804020441a04002004080446a040801000810008100804020400,0x18100a04020401e04402204080400a040881000810008100804020400,0x10078100a04020400604002204080400a040881000810008100804020400,0x4081028040204102040028040804078040a01100810008100804020400,0x404081078040204102040028040804028040a01000810008100804020400,0x10081408040204402040120040804408047801400810008100804020400,0x100814080402044020501e0040804408044801000810008100804020400,0x78100a04020400604402204080400a040881000810008100804020400,0x10018100a04020401e04002204080400a040881000810008100804020400,0x4081078040204102040028040804028040a01100810008100804020400,0x404081028040204102040028040804078040a01000810008100804020400,0x100814080402044020401e0040804408044801400810008100804020400,0x10081408040204402050120040804408047801000810008100804020400,0x10038100a04020400e04002204080400a040881000810008100804020400,0x58100a04020401604402204080400a040881000810008100804020400,0x404081038040204102040028040804038040a01000810008100804020400,0x4081068040204102040028040804068040a01100810008100804020400,0x10081408040204402050160040804408045801000810008100804020400,0x100814080402044020401a0040804408046801400810008100804020400,0x181018040204506050060040804018041801000810008100804020400,0x414181018040204006040060040804018041801000810008100804020400,0x28102804020400a0400a004080442a042801400810008100804020400,0x10028142a04020400a0400a0040804028042801000810008100804020400,0x481048040204012040120040804048044a81100810008100804020400,0x48104804020401204412a040804048044801000810008100804020400,0x14181018040204006050060040804018041801000810008100804020400,0x400181018040204506040060040804018041801000810008100804020400,0x28142a04020400a0400a0040804028042801400810008100804020400,0x10028102804020400a0400a004080442a042801000810008100804020400,0x48104804020401204012a040804048044801100810008100804020400,0x481048040204012044120040804048044a81000810008100804020400,0x404181018040204106040060040804018041801000810008100804020400,0x10181018040204406050060040804018041801000810008100804020400,0x10028102a04020400a0400a004080402a042801000810008100804020400,0x28142804020400a0400a0040804428042801400810008100804020400,0x481048040204012044122040804048044881000810008100804020400,0x481048040204012040128040804048044a01100810008100804020400],
#[0x80408008080802010020008200808008800200102003024f209040814,0x8040800808080201002000820080800880020010204f0243009040814,0x80408008080822032120008f209080088002001020020202008040800,0x804080080808a207a1200086208080088002001020020202008040800,0x860814080093c09020100200082008080088002001020020202008040800,0x86881e080092808020100200082008080088002001020020202008040800,0x8040800808080201002000820080800880020010200f0243209040814,0x80408008080802010020008200808008800200102043024f009040814,0x8040800808082207a1200086209080088002001020020202008040800,0x804080080808a2032120008f208080088002001020020202008040800,0x86081e080092809020100200082008080088002001020020202008040800,0x868814080093c08020100200082008080088002001020020202008040800,0x804080080808020100200082008080088002001020470247009040814,0x8040800808080201002000820080800880020010200b024b209040814,0x804080080808a203a1200087208080088002001020020202008040800,0x80408008080822072120008e209080088002001020020202008040800,0x868816080092c08020100200082008080088002001020020202008040800,0x86081c080093809020100200082008080088002001020020202008040800,0x804080080c0902010020008f209080088002001020020202008040814,0x804080093c09020100200083009080088002001020020202008040814,0x880c08008080802012120008200808008800200102002020f209040800,0x2881e080080808020121200082008080088002001020020206208040800,0x8408040800808088205002000820080800880020010204f0242008040800,0x840804080080808a207802000820080800880020010204a0202008040800,0x804080083c09020100200083209080088002001020020202008040814,0x804080090c0902010020008f009080088002001020020202008040814,0x881e080080808020121200082008080088002001020020206209040800,0x2880c08008080802012120008200808008800200102002020f208040800,0x8408040800808088207802000820080800880020010204a0242008040800,0x840804080080808a205002000820080800880020010204f0202008040800,0x804080091c09020100200087009080088002001020020202008040814,0x804080082c0902010020008b209080088002001020020202008040814,0x2880e080080808020121200082008080088002001020020207208040800,0x881c08008080802012120008200808008800200102002020e209040800,0x840804080080808a205802000820080800880020010204b0202008040800,0x8408040800808088207002000820080800880020010204e0242008040800,0x806080080809020781200082009080088002001020020242009040800,0x4081e080080809020180200082009080088002001020020242009040800,0x88040800818082201002000822080800880020010200f0202208040804,0x808804080083c08220100200082208080088002001020060202208040800,0x2080408009080882010020008a00808008800200102042020f008040810,0x2080408009080882012020008f00808008800200102042020a008040800,0x81e080080809020181200082009080088002001020020242009040800,0x40806080080809020780200082009080088002001020020242009040800,0x8804080083c08220100200082208080088002001020060202208040804,0x8088040800818082201002000822080800880020010200f0202208040800,0x2080408009080882010020008f00808008800200102042020a008040810,0x2080408009080882012020008a00808008800200102042020f008040800,0x4080e080080809020380200082009080088002001020020242009040800,0x816080080809020581200082009080088002001020020242009040800,0x808804080081c08220100200082208080088002001020070202208040800,0x88040800838082201002000822080800880020010200e0202208040804,0x2080408009080882012020008b00808008800200102042020b008040800,0x2080408009080882010020008e00808008800200102042020e008040810,0x806080080c08a201a0200083008080088002001020030203008040800,0x828806080080c08020180200083008080088002001020030203008040800,0x80c080081808020300200086008080088002001020460246008040810,0x4080c080091809020300200086008080088002001020060206008040800,0x81408008280802050020008a0080800880020010200a020a209040804,0x81408008280802050120008a2090800880020010200a020a008040800,0x28806080080c080201a0200083008080088002001020030203008040800,0x800806080080c08a20180200083008080088002001020030203008040800,0x80c080091809020300200086008080088002001020060206008040810,0x4080c080081808020300200086008080088002001020460246008040800,0x81408008280802050020008a2090800880020010200a020a008040804,0x81408008280802050120008a0080800880020010200a020a209040800,0x808806080080c08220180200083008080088002001020030203008040800,0x20806080080c088201a0200083008080088002001020030203008040800,0x4080c080081809020300200086008080088002001020060246008040800,0x80c080091808020300200086008080088002001020460206008040810,0x81408008280802050120008a0090800880020010200a020a009040800,0x81408008280802050020008a2080800880020010200a020a208040804],
#[0x1020100404040040800400110010100410004008040101490010781161,0x1020100404040040800400110010100410004008040903c90010281061,0x102010040404004080040011001010461000485e045101010010201000,0x1020100404040040800400110010904f1000484c044101010010201000,0x281020900c240f2040800400110010100410004008040101010010201000,0x281020904f240c0040800400110010100410004008040101010010201000,0x1020100404040040800400110010100410004008040103c90010281161,0x1020100404040040800400110010100410004008040901490010781061,0x1020100404040040800400110010104f1000484c045101010010201000,0x102010040404004080040011001090461000485e044101010010201000,0x281020900f240c2040800400110010100410004008040101010010201000,0x281020904c240f0040800400110010100410004008040101010010201000,0x1020100404040040800400110010100410004008040901c90010381061,0x1020100404040040800400110010100410004008040103490010681161,0x102010040404004080040011001090471000484e044101010010201000,0x1020100404040040800400110010104e1000485c045101010010201000,0x281020904d240d0040800400110010100410004008040101010010201000,0x281020900e240e2040800400110010100410004008040101010010201000,0x102010040405204080040011001010041000401e045101010010201021,0x10201004240f204080040011001010041000400a041101010010201021,0x1020104604040040800400110010100410004848040101010010781140,0x1020904f04040040800400110010100410004848040101010010301100,0x281020100404040040800400110010900c10004008040903c90010201000,0x281020100404040040800400110010904f10004008040903010010201000,0x10201004040f204080040011001010041000400a045101010010201021,0x102010042405204080040011001010041000401e041101010010201021,0x1020104f04040040800400110010100410004848040101010010301140,0x1020904604040040800400110010100410004848040101010010781100,0x281020100404040040800400110010900f10004008040903090010201000,0x281020100404040040800400110010904c10004008040903c10010201000,0x102010042407204080040011001010041000400e041101010010201021,0x10201004040d204080040011001010041000401a045101010010201021,0x1020904704040040800400110010100410004848040101010010381100,0x1020104e04040040800400110010100410004848040101010010701140,0x281020100404040040800400110010904d10004008040903410010201000,0x281020100404040040800400110010900e10004008040903890010201000,0x1020100504042040800400110010100f10004048041101090010201040,0x81020100f04042040800400110010100510004008041101090010201040,0x1020104404060040800400110010104410004008044103c10010201101,0x2010201044040f0040800400110010104410004008044101810010201100,0x1020900424040040800400110010900410004018040901010010781020,0x102090042404004080040011001090041000481e040901010010601000,0x1020100f04042040800400110010100510004048041101090010201040,0x81020100504042040800400110010100f10004008041101090010201040,0x10201044040f0040800400110010104410004008044101810010201101,0x201020104404060040800400110010104410004008044103c10010201100,0x102090042404004080040011001090041000401e040901010010601020,0x1020900424040040800400110010900410004818040901010010781000,0x81020100704042040800400110010100710004008041101090010201040,0x1020100d04042040800400110010100d10004048041101090010201040,0x201020104404070040800400110010104410004008044101c10010201100,0x10201044040e0040800400110010104410004008044103810010201101,0x102090042404004080040011001090041000481a040901010010681000,0x102090042404004080040011001090041000401c040901010010701020,0x102010050405004080040011001090451000480a040101410010281000,0x20102090450405004080040011001010051000400a040101410010281000,0x102010060406004080040011001010061000400c040901890010301020,0x8102010062406204080040011001010061000400c040101810010301000,0x1020100c040c0040800400110010100c10004018040103010010601141,0x1020100c040c0040800400110010100c10004058045103010010601000,0x102090450405004080040011001010051000480a040101410010281000,0x20102010050405004080040011001090451000400a040101410010281000,0x102010062406204080040011001010061000400c040101810010301020,0x8102010060406004080040011001010061000400c040901890010301000,0x1020100c040c0040800400110010100c10004018045103010010601001,0x1020100c040c0040800400110010100c10004058040103010010601140,0x20102010450405004080040011001010451000400a040101410010281000,0x102090050405004080040011001090051000480a040101410010281000,0x8102010060406204080040011001010061000400c040101890010301000,0x102010062406004080040011001010061000400c040901810010301020,0x1020100c040c0040800400110010100c10004058041103010010601040,0x1020100c040c0040800400110010100c10004018044103010010601101],
#[0x204020100810008100080102010020102004002040020402012281e28a,0x20402010081000810008010201002010200400204002040205e281208a,0x20402010081000810008010201002010201502a078a204020100810000,0x20402010081000810008010201002010205782a0508204020100810000,0x204020100810008100a8118205e2201020040020400204020100810000,0x204020100810008100a815e20580201020040020400204020100810000,0x20402010081000810008010201002010200400204002040201e281228a,0x204020100810008100080102010020102004002040020402052281e08a,0x20402010081000810008010201002010201782a050a204020100810000,0x20402010081000810008010201002010205502a0788204020100810000,0x204020100810008100a811e20582201020040020400204020100810000,0x204020100810008100a8158205e0201020040020400204020100810000,0x204020100810008100080102010020102004002040020402056281608a,0x20402010081000810008010201002010200400204002040201a281a28a,0x20402010081000810008010201002010205582a0588204020100810000,0x20402010081000810008010201002010201702a070a204020100810000,0x204020100810008100a815a205a0201020040020400204020100810000,0x204020100810008100a811c205c2201020040020400204020100810000,0x204020100810008100080102012220102004002078a20402010081000a,0x20402010081000810008010205e220102004002048220402010081000a,0x20402010081000810008054201002010200402a040020402010081e280,0x2040201008100081000815e201002010200402a0400204020100814200,0x204020100810008100a8010201002010204600204002040205e2810000,0x204020100810008100a801020100201020578020400204020580810000,0x20402010081000810008010201e220102004002048a20402010081000a,0x204020100810008100080102052220102004002078220402010081000a,0x2040201008100081000805e201002010200402a0400204020100814280,0x20402010081000810008154201002010200402a040020402010081e200,0x204020100810008100a801020100201020478020400204020582810000,0x204020100810008100a8010201002010205600204002040205e0810000,0x204020100810008100080102056220102004002058220402010081000a,0x20402010081000810008010201a220102004002068a20402010081000a,0x20402010081000810008156201002010200402a0400204020100816200,0x2040201008100081000805c201002010200402a040020402010081c280,0x204020100810008100a8010201002010205680204002040205a0810000,0x204020100810008100a8010201002010204700204002040205c2810000,0x20402010081000810008012201022010200780a0402204020102810080,0x2040201008100081002801e20102201020048020402204020102810080,0x20402010081000810008050201402010201400204082040201e0810202,0x20402010081000810088050201e0201020140020408204020140810200,0x204020100810008100081102050020102044002060020402050081e008,0x2040201008100081000811020500201020440220780204020500818000,0x2040201008100081000801e201022010200480a0402204020102810080,0x2040201008100081002801220102201020078020402204020102810080,0x20402010081000810008050201e0201020140020408204020140810202,0x20402010081000810088050201402010201400204082040201e0810200,0x2040201008100081000811020500201020440020780204020500818008,0x204020100810008100081102050020102044022060020402050081e000,0x2040201008100081002801620102201020058020402204020102810080,0x2040201008100081000801a201022010200680a0402204020102810080,0x2040201008100081008805020160201020140020408204020160810200,0x20402010081000810008050201c02010201400204082040201c0810202,0x204020100810008100081102050020102044022068020402050081a000,0x204020100810008100081102050020102044002070020402050081c008,0x2040201008100081000801220120201020548220480204020120812000,0x2040201008100081008815220120201020048020480204020120812000,0x2040201008100081000801420140201020050020500204020542814008,0x2040201008100081002801420542201020050020500204020140814000,0x2040201008100081000801820180201020060020600204020180818282,0x20402010081000810008018201802010200600a060a204020180818000,0x2040201008100081000815220120201020048220480204020120812000,0x2040201008100081008801220120201020548020480204020120812000,0x2040201008100081000801420542201020050020500204020140814008,0x2040201008100081002801420140201020050020500204020542814000,0x204020100810008100080182018020102006002060a204020180818002,0x20402010081000810008018201802010200600a0600204020180818280,0x2040201008100081008805220120201020148020480204020120812000,0x2040201008100081000811220120201020448220480204020120812000,0x2040201008100081002801420142201020050020500204020142814000,0x2040201008100081000801420540201020050020500204020540814008,0x20402010081000810008018201802010200600a0602204020180818080,0x2040201008100081000801820180201020060020608204020180818202],
#[0x8200810041000208002020102008c138d08a02080010401020082000,0x82008100410002080020201020b8c108908a02080010401020082000,0x820081004102420a8e34201020008100808002080010401020082000,0x82008100410ae20a8430201020008100808002080010401020082000,0xa22082b8c100410002080020201020008100808002080010401020082000,0xa2b882a08100410002080020201020008100808002080010401020082000,0x8200810041000208002020102038c108d08a02080010401020082000,0x8200810041000208002020102088c138908a02080010401020082000,0x820081004102e20a8434201020008100808002080010401020082000,0x82008100410a420a8e30201020008100808002080010401020082000,0xa23882a0c100410002080020201020008100808002080010401020082000,0xa2a082b88100410002080020201020008100808002080010401020082000,0x8200810041000208002020102098c118908a02080010401020082000,0x8200810041000208002020102028c128d08a02080010401020082000,0x82008100410a620a8630201020008100808002080010401020082000,0x820081004102c20a8c34201020008100808002080010401020082000,0xa2a882a88100410002080020201020008100808002080010401020082000,0xa23082b0c100410002080020201020008100808002080010401020082000,0x8208c100410002080e34201020008100808a02080010401020082000,0x82b8c100410002080224201020008100808a02080010401020082000,0x90820081004100020a8020201020008138d08002080010401020082000,0x2b8820081004100020a8020201020008110c08002080010401020082000,0xa00082008100410882080020201020b8c100808002080010401020082000,0xa00082008100410ae2080020201020a08100808002080010401020082000,0x8238c100410002080234201020008100808a02080010401020082000,0x8288c100410002080e24201020008100808a02080010401020082000,0xb8820081004100020a8020201020008110d08002080010401020082000,0x290820081004100020a8020201020008138c08002080010401020082000,0xa000820081004108e2080020201020a0c100808002080010401020082000,0xa00082008100410a82080020201020b88100808002080010401020082000,0x8298c100410002080624201020008100808a02080010401020082000,0x8228c100410002080a34201020008100808a02080010401020082000,0x298820081004100020a8020201020008118c08002080010401020082000,0xb0820081004100020a8020201020008130d08002080010401020082000,0xa00082008100410aa2080020201020a88100808002080010401020082000,0xa000820081004108c2080020201020b0c100808002080010401020082000,0x88200c1004100e208802420102000c100908002080010401020082000,0x20388200c10041002208002420102000c100908002080010401020082000,0x8082108100410202080030201020388100c08202080010401020082000,0x808082388100410202080030201020108100c08002080010401020082000,0x20082808100410802080820201020808138808802080010401020082000,0x200828081004108020a0e20201020808120808002080010401020082000,0x388200c10041002208802420102000c100908002080010401020082000,0x20088200c1004100e208002420102000c100908002080010401020082000,0x8082388100410202080030201020108100c08202080010401020082000,0x808082108100410202080030201020388100c08002080010401020082000,0x20082808100410802080e20201020808120808802080010401020082000,0x200828081004108020a0820201020808138808002080010401020082000,0x20188200c10041006208002420102000c100908002080010401020082000,0x288200c1004100a208802420102000c100908002080010401020082000,0x808082188100410202080030201020188100c08002080010401020082000,0x8082308100410202080030201020308100c08202080010401020082000,0x200828081004108020a0a20201020808128808002080010401020082000,0x20082808100410802080c20201020808130808802080010401020082000,0x882088100410a220a0220201020088108808002080010401020082000,0x828882088100410022080220201020088108808002080010401020082000,0x108210810041004208042020102090c110808802080010401020082000,0x20108290c100410042080420201020108110808002080010401020082000,0x2082208100410082080820201020208120d08202080010401020082000,0x2082208100410082088834201020208120808002080010401020082000,0x288820881004100220a0220201020088108808002080010401020082000,0x800882088100410a22080220201020088108808002080010401020082000,0x108290c100410042080420201020108110808802080010401020082000,0x20108210810041004208042020102090c110808002080010401020082000,0x2082208100410082080834201020208120808202080010401020082000,0x2082208100410082088820201020208120d08002080010401020082000,0x808882088100410222080220201020088108808002080010401020082000,0x208820881004108220a0220201020088108808002080010401020082000,0x20108210c10041004208042020102010c110808002080010401020082000,0x1082908100410042080420201020908110808802080010401020082000,0x2082208100410082088824201020208120908002080010401020082000,0x2082208100410082080830201020208120c08202080010401020082000],
#[0x1040102008200041000404020400102010100041000288b2c42104028,0x104010200820004100040402040010201010004100b28882842104028,0x104010200820104912040432c42010201010004100020802040104000,0x104010200820505952040412440010201010004100020802040104000,0x49014401022ca22004100040402040010201010004100020802040104000,0x494165010228820004100040402040010201010004100020802040104000,0x104010200820004100040402040010201010004100328882c42104028,0x1040102008200041000404020400102010100041008288b2842104028,0x104010200820105952040412442010201010004100020802040104000,0x104010200820504912040432c40010201010004100020802040104000,0x490165010228822004100040402040010201010004100020802040104000,0x49414401022ca20004100040402040010201010004100020802040104000,0x104010200820004100040402040010201010004100928892842104028,0x1040102008200041000404020400102010100041002288a2c42104028,0x104010200820504952040412c40010201010004100020802040104000,0x104010200820105912040432442010201010004100020802040104000,0x494145010228a20004100040402040010201010004100020802040104000,0x49016401022c822004100040402040010201010004100020802040104000,0x104010200a22004100040432c42010201010004100020802040104028,0x10401022ca22004100040402842010201010004100020802040104028,0x4124010200820004112040402040010201010004100020832c42104000,0x14165010200820004112040402040010201010004100020812440104000,0x480104010200820405100040402040010201010004100b28882040104000,0x480104010200820505940040402040010201010004100a20802040104000,0x10401020ca22004100040402c42010201010004100020802040104028,0x104010220a22004100040432842010201010004100020802040104028,0x4165010200820004112040402040010201010004100020812442104000,0x14124010200820004112040402040010201010004100020832c40104000,0x480104010200820405940040402040010201010004100a20882040104000,0x480104010200820505100040402040010201010004100b28802040104000,0x104010224a22004100040412842010201010004100020802040104028,0x104010208a22004100040422c42010201010004100020802040104028,0x14125010200820004112040402040010201010004100020812c40104000,0x4164010200820004112040402040010201010004100020832442104000,0x480104010200820505140040402040010201010004100a28802040104000,0x480104010200820405900040402040010201010004100b20882040104000,0x105010200822005942040402042010201010004100020882042104000,0x80165010200822004140040402042010201010004100020882042104000,0x4104010204820104100040402440010201010004100328802440104008,0x40410401020ca20104100040402440010201010004100120802440104000,0x10104010220820404100040422040010201010004100820832840104020,0x10104010220820404110040432840010201010004100820822040104000,0x165010200822004142040402042010201010004100020882042104000,0x80105010200822005940040402042010201010004100020882042104000,0x410401020ca20104100040402440010201010004100120802440104008,0x404104010204820104100040402440010201010004100328802440104000,0x10104010220820404100040432840010201010004100820822040104020,0x10104010220820404110040422040010201010004100820832840104000,0x80125010200822004940040402042010201010004100020882042104000,0x145010200822005142040402042010201010004100020882042104000,0x404104010204a20104100040402440010201010004100128802440104000,0x410401020c820104100040402440010201010004100320802440104008,0x10104010220820404110040422840010201010004100820822840104000,0x10104010220820404100040432040010201010004100820832040104020,0x105010200a20504150040402840010201010004100028802840104000,0x414105010200a20004140040402840010201010004100028802840104000,0x124010204820004900040412040010201010004100920892040104020,0x80124010224822004900040412040010201010004100120812040104000,0x144010208820005100040422040010201010004100220822442104008,0x144010208820005102040422442010201010004100220822040104000,0x14105010200a20004150040402840010201010004100028802840104000,0x400105010200a20504140040402840010201010004100028802840104000,0x124010224822004900040412040010201010004100120812040104020,0x80124010204820004900040412040010201010004100920892040104000,0x144010208820005100040422442010201010004100220822040104008,0x144010208820005102040422040010201010004100220822442104000,0x404105010200a20104140040402840010201010004100028802840104000,0x10105010200a20404150040402840010201010004100028802840104000,0x80124010204822004900040412040010201010004100120892040104000,0x124010224820004900040412040010201010004100920812040104020,0x144010208820005102040422042010201010004100220822042104000,0x144010208820005100040422440010201010004100220822440104008],
#[0x208020401040008200080804080020402020008200041144080a68292,0x208020401040008200080804080020402020008200445344080228092,0x2080204010400082000808040800224820204a9a0a041004080208000,0x2080204010400082000808040804234c2020489208041004080208000,0x14020842141114d008200080804080020402020008200041004080208000,0x1402084234d1140008200080804080020402020008200041004080208000,0x208020401040008200080804080020402020008200045344080228292,0x208020401040008200080804080020402020008200441144080a68092,0x2080204010400082000808040800234c202048920a041004080208000,0x2080204010400082000808040804224820204a9a08041004080208000,0x1402084214d1141008200080804080020402020008200041004080208000,0x14020842341114c008200080804080020402020008200041004080208000,0x208020401040008200080804080020402020008200441344080268092,0x208020401040008200080804080020402020008200045144080a28292,0x2080204010400082000808040804224c2020489a08041004080208000,0x2080204010400082000808040800234820204a920a041004080208000,0x140208423451144008200080804080020402020008200041004080208000,0x140208421491149008200080804080020402020008200041004080208000,0x208020401045008200080804080020402020029a0a041004080208012,0x20802041114d008200080804080020402020008a02041004080208012,0x208022481040008200080804080020402020488200041004080a68280,0x2084234c1040008200080804080020402020488200041004080248200,0x140208020401040008200080804080421402020008200445344080208000,0x1402080204010400082000808040804234c2020008200445004080208000,0x20802040114d008200080804080020402020008a0a041004080208012,0x208020411045008200080804080020402020029a02041004080208012,0x2080234c1040008200080804080020402020488200041004080248280,0x208422481040008200080804080020402020488200041004080a68200,0x1402080204010400082000808040804214c2020008200445044080208000,0x140208020401040008200080804080423402020008200445304080208000,0x20802041104d008200080804080020402020009a02041004080208012,0x208020401145008200080804080020402020028a0a041004080208012,0x2084224c1040008200080804080020402020488200041004080268200,0x208023481040008200080804080020402020488200041004080a48280,0x140208020401040008200080804080423442020008200445104080208000,0x140208020401040008200080804080421482020008200445244080208000,0x2080204410410082000808040800214c2020088202041044080208080,0x402080214c1041008200080804080020442020008202041044080208080,0x208022401048008200080804080022402020008208045304080208202,0x10020802240114c008200080804080022402020008208041204080208200,0x208420411040008200080804080420402020028200441004080a68010,0x208420411040008200080804080420402020429a00441004080a08000,0x2080214c1041008200080804080020442020088202041044080208080,0x402080204410410082000808040800214c2020008202041044080208080,0x20802240114c008200080804080022402020008208041204080208202,0x100208022401048008200080804080022402020008208045304080208200,0x208420411040008200080804080420402020029a00441004080a08010,0x208420411040008200080804080420402020428200441004080a68000,0x402080204c10410082000808040800204c2020008202041044080208080,0x208021441041008200080804080021442020088202041044080208080,0x10020802240104c008200080804080022402020008208041304080208200,0x208022401148008200080804080022402020008208045204080208202,0x208420411040008200080804080420402020428a00441004080a28000,0x208420411040008200080804080420402020029200441004080a48010,0x208020441044008200080804080422442020408a00041104080228000,0x100208422441044008200080804080020442020008a00041104080228000,0x208020481048008200080804080020482020009200441244080248010,0x40208020491049008200080804080020482020009200041204080248000,0x208021401140008200080804080021402020028200045004080a08282,0x2080214011400082000808040800214020200a820a045004080a08000,0x208422441044008200080804080020442020408a00041104080228000,0x100208020441044008200080804080422442020008a00041104080228000,0x208020491049008200080804080020482020009200041204080248010,0x40208020481048008200080804080020482020009200441244080248000,0x20802140114000820008080408002140202002820a045004080a08002,0x2080214011400082000808040800214020200a8200045004080a08280,0x100208022441044008200080804080022442020008a00041104080228000,0x208420441044008200080804080420442020408a00041104080228000,0x40208020481049008200080804080020482020009200041244080248000,0x208020491048008200080804080020482020009200441204080248010,0x2080214011400082000808040800214020200a8202045004080a08080,0x208021401140008200080804080021402020028208045004080a08202],
#[0x410040802080010400101008100040804040010400082008105411d45,0x41004080208001040010100810004080404001040008200831d410445,0x4100408020800104001010081000408040c2150475082008100410000,0x4100408020800104001010081000408042c7150424082008100410000,0x41004080208001040510910831d040804040010400082008100410000,0x41004080208001040510b1c8310040804040010400082008100410000,0x41004080208001040010100810004080404001040008200811d410545,0x410040802080010400101008100040804040010400082008305411c45,0x4100408020800104001010081000408040c7150425082008100410000,0x4100408020800104001010081000408042c2150474082008100410000,0x4100408020800104051091c8311040804040010400082008100410000,0x41004080208001040510b10831c040804040010400082008100410000,0x41004080208001040010100810004080404001040008200830d410c45,0x410040802080010400101008100040804040010400082008115411545,0x4100408020800104001010081000408042c3150434082008100410000,0x4100408020800104001010081000408040c6150465082008100410000,0x41004080208001040510b148314040804040010400082008100410000,0x410040802080010405109188319040804040010400082008100410000,0x410040802080010400101008105040804040010475082008100410005,0x41004080208001040010100831d040804040010411082008100410005,0x410040802080010400103088100040804040150400082008100411d40,0x41004080208001040010b1c8100040804040150400082008100410900,0x41004080208001040510100810004080424401040008200831d410000,0x4100408020800104051010081000408042c7010400082008310410000,0x41004080208001040010100811d040804040010415082008100410005,0x410040802080010400101008305040804040010471082008100410005,0x4100408020800104001031c8100040804040150400082008100410940,0x41004080208001040010b088100040804040150400082008100411d00,0x410040802080010405101008100040804247010400082008311410000,0x4100408020800104051010081000408042c401040008200831c410000,0x41004080208001040010100830d040804040010431082008100410005,0x410040802080010400101008115040804040010455082008100410005,0x41004080208001040010b0c8100040804040150400082008100410d00,0x410040802080010400103188100040804040150400082008100411940,0x4100408020800104051010081000408042c5010400082008314410000,0x410040802080010405101008100040804246010400082008319410000,0x410040802080010400101048101040804047050401082008101410040,0x4100408020800104011011c8101040804041010401082008101410040,0x4100408020800104001030081080408040c001040408200811c410101,0x41004080208001040410300811c0408040c0010404082008108410100,0x410040802080010400109008300040804240010440082008300411c04,0x410040802080010400109008300040804240110470082008300411000,0x4100408020800104001011c8101040804041050401082008101410040,0x410040802080010401101048101040804047010401082008101410040,0x41004080208001040010300811c0408040c0010404082008108410101,0x4100408020800104041030081080408040c001040408200811c410100,0x410040802080010400109008300040804240010470082008300411004,0x410040802080010400109008300040804240110440082008300411c00,0x4100408020800104011010c8101040804043010401082008101410040,0x410040802080010400101148101040804045050401082008101410040,0x41004080208001040410300810c0408040c001040408200810c410100,0x4100408020800104001030081180408040c0010404082008118410101,0x410040802080010400109008300040804240110450082008300411400,0x410040802080010400109008300040804240010460082008300411804,0x4100408020800104001010481040408042c1110410082008104410400,0x41004080208001040410b048104040804041010410082008104410400,0x410040802080010400101088108040804042010420082008309410804,0x410040802080010401101088309040804042010420082008108410800,0x410040802080010400101108110040804044010440082008110411141,0x410040802080010400101108110040804044050445082008110411000,0x41004080208001040010b048104040804041110410082008104410400,0x4100408020800104041010481040408042c1010410082008104410400,0x410040802080010400101088309040804042010420082008108410804,0x410040802080010401101088108040804042010420082008309410800,0x410040802080010400101108110040804044010445082008110411001,0x410040802080010400101108110040804044050440082008110411140,0x4100408020800104041030481040408040c1010410082008104410400,0x410040802080010400109048104040804241110410082008104410400,0x410040802080010401101088109040804042010420082008109410800,0x410040802080010400101088308040804042010420082008308410804,0x410040802080010400101108110040804044050441082008110411040,0x410040802080010400101108110040804044010444082008110411101]]

def options (ps : Finset P) (hs : Finset H) : List V :=
  ((List.finRange 5).flatMap fun p => (List.finRange 4).map fun h => (p,h)).filter
    fun v => decide (v.1∈ps ∧ v.2∈hs)
theorem option_mem (ps : Finset P) (hs : Finset H) (v : V) (pv : v.1∈ps) (hv : v.2∈hs) :
    v ∈ options ps hs := by
  rcases v with ⟨p,h⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,by simp, List.mem_map.mpr ⟨h,by simp,rfl⟩⟩,?_⟩
  exact decide_eq_true ⟨pv,hv⟩
def forest : Nat → Finset P → Finset H → List (List V)
  | 0,_,_ => [[]]
  | n+1,ps,hs => [] :: (options ps hs).flatMap fun v =>
      (forest n (ps.erase v.1) (hs.erase v.2)).map (v::·)
theorem covers (n : Nat) (ps : Finset P) (hs : Finset H) (q : List V)
    (good : BoundedFamilies.Chart ps hs q) (limit : hs.card ≤ n) : q ∈ forest n ps hs := by
  induction n generalizing ps hs q with
  | zero =>
    cases q with
    | nil => simp [forest]
    | cons v vs =>
      rcases v with ⟨p,h⟩
      have hh : h∈hs := good.2.1
      have e := Finset.card_pos.mpr ⟨h,hh⟩
      omega
  | succ n ih =>
    cases q with
    | nil => simp [forest]
    | cons v vs =>
      rcases v with ⟨p,h⟩
      obtain ⟨hp,hh,rest⟩ := good
      have card := Finset.card_erase_add_one hh
      have tail := ih (ps.erase p) (hs.erase h) vs rest (by omega)
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨(p,h),option_mem ps hs (p,h) hp hh,
        List.mem_map.mpr ⟨vs,tail,rfl⟩⟩
def admits (h : V) (q : List V) : Bool :=
  (catalogue[heading h]!).toList.any fun w => (mask q &&& w) == mask q
def root (v : V) : Bool :=
  (forest 3 (Finset.univ.erase v.1) (Finset.univ.erase v.2)).all fun t => admits v (v::t)
theorem root00 : root (0,0) = true := by decide +kernel
theorem root01 : root (0,1) = true := by decide +kernel
theorem root02 : root (0,2) = true := by decide +kernel
theorem root03 : root (0,3) = true := by decide +kernel
theorem root10 : root (1,0) = true := by decide +kernel
theorem root11 : root (1,1) = true := by decide +kernel
theorem root12 : root (1,2) = true := by decide +kernel
theorem root13 : root (1,3) = true := by decide +kernel
theorem root20 : root (2,0) = true := by decide +kernel
theorem root21 : root (2,1) = true := by decide +kernel
theorem root22 : root (2,2) = true := by decide +kernel
theorem root23 : root (2,3) = true := by decide +kernel
theorem root30 : root (3,0) = true := by decide +kernel
theorem root31 : root (3,1) = true := by decide +kernel
theorem root32 : root (3,2) = true := by decide +kernel
theorem root33 : root (3,3) = true := by decide +kernel
theorem root40 : root (4,0) = true := by decide +kernel
theorem root41 : root (4,1) = true := by decide +kernel
theorem root42 : root (4,2) = true := by decide +kernel
theorem root43 : root (4,3) = true := by decide +kernel
theorem roots (v : V) : root v = true := by
  rcases v with ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact root00
  · exact root01
  · exact root02
  · exact root03
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root20
  · exact root21
  · exact root22
  · exact root23
  · exact root30
  · exact root31
  · exact root32
  · exact root33
  · exact root40
  · exact root41
  · exact root42
  · exact root43

theorem physicalMenu (v : V) (q : List V)
    (ok : BoundedFamilies.Chart Finset.univ Finset.univ (v::q)) :
    ∃ w ∈ (catalogue[heading v]!).toList, mask (v::q) &&& w = mask (v::q) := by
  rcases v with ⟨p,h⟩
  obtain ⟨hp,hh,t⟩ := ok
  have er := Finset.card_erase_add_one hh
  have total : (Finset.univ : Finset H).card = 4 := by decide
  have m := covers 3 _ _ q t (by omega)
  have a := List.all_eq_true.mp (roots (p,h)) q m
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp a
  exact ⟨w,hw,beq_iff_eq.mp eq⟩
end PEqualNP.Outside.L_meta_9246.Indexed

namespace TenTariff.BitWeight
open Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
def ones (n z : Nat) := ∑ i ∈ Finset.range n, (z.testBit i).toNat
def table : Array Nat := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]

theorem table_exact : ∀ i : Fin 256, table[i.val]! = ones 8 i.val := by decide +kernel
def bytes : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z => bytes n z + table[(z >>> (8*n)) % 256]!
theorem block (z b j : Nat) (hj : j < 8) :
    (((z >>> b) % 256).testBit j) = z.testBit (b+j) := by
  change (((z >>> b) % 2^8).testBit j) = z.testBit (b+j)
  rw [Nat.testBit_mod_two_pow]
  simp [hj,Nat.testBit_shiftRight,Nat.add_comm]
theorem exact_count (n z : Nat) : bytes n z = ones (8*n) z := by
  induction n with
  | zero => simp [bytes,ones]
  | succ n ih =>
    let j := (z >>> (8*n)) % 256
    have hj : j < 256 := Nat.mod_lt _ (by decide)
    have e := table_exact ⟨j,hj⟩
    change bytes n z + table[j]! = ones (8*(n+1)) z
    rw [ih,e]
    simp only [ones,Nat.mul_succ,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show j.testBit i = z.testBit (8*n+i) from block z _ i (Finset.mem_range.mp hi)]
theorem word_count (z : Nat) :
    bytes 30 z = ∑ i : Fin 240, (z.testBit i.val).toNat := by
  rw [exact_count]
  change (∑ i ∈ Finset.range 240, (z.testBit i).toNat) = _
  exact (Fin.sum_univ_eq_sum_range (fun i : Nat => (z.testBit i).toNat) 240).symm
end TenTariff.BitWeight
namespace ParallelBytes
def put (a u : Nat) := 2^8*u+a
def stage (k m z : Nat) := (z &&& m) + ((z >>> k) &&& m)
theorem masked (a u m M k : Nat) (ha : a<2^8) (hm : m<2^8) (hk : k≤8)
    (small : m<2^(8-k)) :
    ((put a u >>> k) &&& put m M) = put ((a >>> k) &&& m) ((u >>> k) &&& M) := by
  have hsmall : (a >>> k) &&& m < 2^8 := lt_of_le_of_lt Nat.and_le_right hm
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [put,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hm,Nat.testBit_two_pow_mul_add _ hsmall]
  by_cases h : j<8
  · by_cases e : k+j<8
    · simp [h,e,Nat.testBit_shiftRight,Nat.testBit_and]
    · have z : m.testBit j=false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h,e,z,Nat.testBit_shiftRight,Nat.testBit_and]
  · have e : ¬ k+j<8 := by omega
    have w : k+j-8=k+(j-8) := by omega
    simp [h,e,w,Nat.testBit_shiftRight,Nat.testBit_and]
theorem stage_join (a u m M k : Nat) (ha : a<2^8) (hm : m<2^8) (hk : k≤8) (sm : m<2^(8-k)) :
    stage k (put m M) (put a u) = put (stage k m a) (stage k M u) := by
  have unshifted := masked a u m M 0 ha hm (by decide) (by simpa using hm)
  simp only [Nat.shiftRight_zero] at unshifted
  unfold stage
  rw [unshifted,masked a u m M k ha hm hk sm]
  simp only [put]
  omega
end ParallelBytes
namespace ParallelBytes
def repeatByte : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,b => put b (repeatByte n b)
def swar (n z : Nat) :=
  stage 4 (repeatByte n 15) (stage 2 (repeatByte n 51) (stage 1 (repeatByte n 85) z))
def smallCount (a : Nat) := stage 4 15 (stage 2 51 (stage 1 85 a))
theorem stageBound (k m a : Nat) : stage k m a ≤ 2*m := by
  have h : (a &&& m) ≤ m := Nat.and_le_right
  have h' : ((a >>> k) &&& m) ≤ m := Nat.and_le_right
  unfold stage
  omega
theorem recur (n a u : Nat) (ha : a<2^8) :
    swar (n+1) (put a u) = put (smallCount a) (swar n u) := by
  have h1 : stage 1 85 a < 2^8 := by have := stageBound 1 85 a; omega
  have h2 : stage 2 51 (stage 1 85 a) < 2^8 := by have := stageBound 2 51 (stage 1 85 a); omega
  unfold swar
  rw [repeatByte,repeatByte,repeatByte]
  rw [stage_join a u 85 _ 1 ha (by decide) (by decide) (by decide)]
  rw [stage_join _ _ 51 _ 2 h1 (by decide) (by decide) (by decide)]
  rw [stage_join _ _ 15 _ 4 h2 (by decide) (by decide) (by decide)]
  try rfl
end ParallelBytes
namespace TenTariff.BitWeight
open ParallelBytes Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
theorem small_exact : ∀ i : Fin 256, smallCount i.val = ones 8 i.val := by decide +kernel
theorem small_le : ∀ i : Fin 256, smallCount i.val ≤ 8 := by decide +kernel
def down : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z => smallCount (z%256) + down n (z/256)
theorem down_le (n z : Nat) : down n z ≤ 8*n := by
  induction n generalizing z with
  | zero => simp [down]
  | succ n ih =>
    have h := small_le ⟨z%256,Nat.mod_lt _ (by decide)⟩
    have t := ih (z/256)
    change smallCount (z%256) ≤ 8 at h
    simp only [down]
    omega
theorem down_exact (n z : Nat) : down n z = ones (8*n) z := by
  induction n generalizing z with
  | zero => simp [down,ones]
  | succ n ih =>
    have e := small_exact ⟨z%256,Nat.mod_lt _ (by decide)⟩
    change smallCount (z%256) = ones 8 (z%256) at e
    rw [down,ih,e]
    unfold ones
    rw [show 8*(n+1)=8+8*n by omega, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have h : j<8 := Finset.mem_range.mp hj
      change ((z % (2^8)).testBit j).toNat = _
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    · apply Finset.sum_congr rfl
      intro j _
      change ((z / (2^8)).testBit j).toNat = _
      rw [Nat.testBit_div_two_pow]
      simp [Nat.add_comm]
theorem swar_down (n z : Nat) (hn : n≤30) : swar n z % 255 = down n z := by
  induction n generalizing z with
  | zero => simp [swar,stage,repeatByte,down]
  | succ n ih =>
    have e : z = put (z%256) (z/256) := by unfold put; omega
    have eqn := recur n (z%256) (z/256) (Nat.mod_lt _ (by decide))
    rw [←e] at eqn
    rw [eqn]
    have h := ih (z/256) (by omega)
    have t := down_le (n+1) z
    simp only [down] at t ⊢
    unfold put
    omega
def fast (z : Nat) : Nat :=
  let z := (z &&& 0x555555555555555555555555555555555555555555555555555555555555) + ((z >>> 1) &&& 0x555555555555555555555555555555555555555555555555555555555555)
  let z := (z &&& 0x333333333333333333333333333333333333333333333333333333333333) + ((z >>> 2) &&& 0x333333333333333333333333333333333333333333333333333333333333)
  let z := (z &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f) + ((z >>> 4) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
  z % 255
theorem fast_count (z : Nat) : fast z = ∑ i : Fin 240, (z.testBit i.val).toNat := by
  change swar 30 z % 255 = _
  rw [swar_down 30 z (by decide),down_exact,←exact_count,word_count]
end TenTariff.BitWeight


namespace PEqualNP.Outside.L_meta_9248.Conditioned
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.BoundedFamilies
open Classical
attribute [local instance] propDecidable

def owns (G : Set Xt) (cs : List C) (c : C) : Prop :=
  ∃ x ∈ G, (∀ d ∈ cs, Sat x d) ∧ ¬ Sat x c
noncomputable def cost (G : Set Xt) : List C → Nat
  | [] => 0
  | c::cs => cost G cs + if owns G cs c then 1 else 0

theorem cost_le (G : Set Xt) (cs : List C) : cost G cs ≤ cs.length := by
  induction cs with
  | nil => simp [cost]
  | cons c cs ih => simp only [cost,List.length_cons]; split <;> omega

theorem conditionalCharts (gs : List C) (X : Set Xt)
    (legal : ∀ x∈X, OneHot x) (guards : ∀ x∈X,∀ d∈gs, Sat x d)
    {cs : List C} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈gs}) cs) :
    ∃ charts : List (List V), charts.length=cost X cs ∧
      (∀ ch ∈ charts, Chart Finset.univ Finset.univ ch) ∧
      ∀ x ∈ X, (∃ c∈cs, ¬Sat x c) → ∃ ch∈charts,Captured ch x := by
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn cs c old pay ih =>
    obtain ⟨charts,len,ok,hit⟩ := ih
    by_cases owner : owns X cs c
    · let A : Set Xt := {x | x∈X ∧ (∀ d∈cs, Sat x d) ∧ ¬Sat x c}
      have hpay : IsRUP (PHP 5 4 ∪ {d | d∈gs++cs}) c := by
        convert pay using 1
        ext d
        simp [List.mem_append,or_assoc]
      obtain ⟨ch,g,ownsAll⟩ := paidChart (A:=A) hpay
        (fun x m => (legal x m.1).1) (fun x m => (legal x m.1).2)
        (fun d hd x m => (List.mem_append.mp hd).elim (guards x m.1 d) (m.2.1 d))
        (fun x m => m.2.2)
      refine ⟨ch::charts,by simp [cost,owner,len],?_,?_⟩
      · intro q mq
        exact (List.mem_cons.mp mq).elim (fun e => e ▸ g) (ok q)
      · intro x mx loss
        by_cases early : ∃ d∈cs, ¬Sat x d
        · obtain ⟨q,hq,h⟩ := hit x mx early
          exact ⟨q,List.mem_cons_of_mem _ hq,h⟩
        · have keep : ∀ d∈cs, Sat x d := by simpa using early
          obtain ⟨q,hq,miss⟩ := loss
          rcases List.mem_cons.mp hq with rfl|old
          · exact ⟨ch,List.mem_cons_self,ownsAll x ⟨mx,keep,miss⟩⟩
          · exact (miss (keep q old)).elim
    · refine ⟨charts,by simp [cost,owner,len],ok,?_⟩
      intro x mx loss
      apply hit x mx
      by_contra early
      have keep : ∀ d∈cs, Sat x d := by simpa using early
      obtain ⟨q,hq,miss⟩ := loss
      rcases List.mem_cons.mp hq with rfl|old
      · exact owner ⟨x,mx,keep,miss⟩
      · exact miss (keep q old)

theorem refuteCharts (gs : List C) (X : Set Xt)
    (legal : ∀ x∈X, OneHot x) (guards : ∀ x∈X,∀ d∈gs, Sat x d)
    {cs : List C} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈gs}) cs) (ended : (∅:C)∈cs) :
    ∃ charts : List (List V), charts.length=cost X cs ∧
      (∀ ch∈charts, Chart Finset.univ Finset.univ ch) ∧
      ∀ x∈X, ∃ ch∈charts,Captured ch x := by
  obtain ⟨ys,sz,ok,all⟩ := conditionalCharts gs X legal guards run
  exact ⟨ys,sz,ok,fun x m => all x m ⟨∅,ended,by simp [Sat]⟩⟩
end PEqualNP.Outside.L_meta_9248.Conditioned
namespace PEqualNP.Outside.L_meta_9248.LocalPrice
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open NineBoard NineAssembly Indexed TenTariff.BitWeight
def menu : List Nat := 0 :: (List.finRange 20).flatMap (fun j => (catalogue[j.val]!).toList)
def dominates (a b : Nat) := ∀ i : Fin 240,a.testBit i.val=true → b.testBit i.val=true
def join : List Nat → Nat
  | [] => 0
  | m::ms => m ||| join ms
def fee : List Nat → Nat → Nat
  | [],_ => 0
  | p::ps,m => fast (m &&& p) + 2*fee ps m
theorem addCost (p a b : Nat) : fast ((a ||| b) &&& p) ≤ fast (a &&& p) + fast (b &&& p) := by
  simp only [fast_count,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Nat.testBit_and,Nat.testBit_or]
  cases a.testBit i.val <;> cases b.testBit i.val <;> cases p.testBit i.val <;> decide
theorem monoCost (p : Nat) {a b : Nat} (h : dominates a b) : fast (a &&& p) ≤ fast (b &&& p) := by
  simp only [fast_count]
  apply Finset.sum_le_sum
  intro i _
  simp only [Nat.testBit_and]
  cases ea : a.testBit i.val <;> cases eb : b.testBit i.val <;> cases ep : p.testBit i.val <;> simp_all [dominates]
theorem subfee (ps : List Nat) (a b : Nat) : fee ps (a ||| b) ≤ fee ps a+fee ps b := by
  induction ps with
  | nil => simp [fee]
  | cons p ps ih =>
    simp only [fee]
    have k := addCost p a b
    omega
theorem monofee (ps : List Nat) {a b : Nat} (h : dominates a b) : fee ps a ≤ fee ps b := by
  induction ps with
  | nil => simp [fee]
  | cons p ps ih =>
    simp only [fee]
    have k := monoCost p h
    omega
theorem fee0 (ps : List Nat) : fee ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [fee,ih,fast_count]
theorem budget {ps : List Nat} (ms : List Nat) (b : Nat) (ok : ∀ m∈ms,fee ps m≤b) :
    fee ps (join ms) ≤ ms.length*b := by
  induction ms with
  | nil => simp [join,fee0]
  | cons m ms ih =>
    have m1 := ok m (by simp)
    have a := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    have add := subfee ps m (join ms)
    simp only [join,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem markedBudget {ps : List Nat} {b : Nat} (ms : List Nat) (m : Nat) (mem : m∈ms)
    (ok : ∀ x∈ms,fee ps x≤b) : fee ps (join ms) ≤ (ms.length-1)*b + fee ps m := by
  induction ms with
  | nil => simp at mem
  | cons h t ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst h
      have base := budget (ps:=ps) t b (fun x e => ok x (List.mem_cons_of_mem _ e))
      have add := subfee ps m (join t)
      simp only [join,List.length_cons,Nat.add_sub_cancel]
      omega
    · have a := ih later (fun x e => ok x (List.mem_cons_of_mem _ e))
      have add := subfee ps h (join t)
      have c := ok h (by simp)
      have nz := List.length_pos_of_mem later
      have split : t.length*b = (t.length-1)*b+b := by
        rw [←Nat.succ_mul, show (t.length-1).succ=t.length by omega]
      simp only [join,List.length_cons,Nat.add_sub_cancel]
      omega
theorem joinedAt {i : Fin 240} (ms : List Nat) :
    (join ms).testBit i.val=true ↔ ∃ m∈ms,m.testBit i.val=true := by
  induction ms with
  | nil => simp [join]
  | cons m ms ih => simp [join,Nat.testBit_or,ih]
theorem chartWord {q : List V} (g : legal q) : ∃ m∈menu,dominates (mask q) m := by
  cases q with
  | nil => exact ⟨0,by simp [menu],fun _ h => h⟩
  | cons v vs =>
    obtain ⟨m,mt,sub⟩ := physicalMenu v vs g
    have idx : heading v < 20 := by unfold heading; omega
    refine ⟨m,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨⟨heading v,idx⟩,List.mem_finRange _,mt⟩),?_⟩
    intro i h
    have eq := congrArg (fun a : Nat => a.testBit i.val) sub
    simpa [Nat.testBit_and,h] using eq
def deck (u : Nat) : Set BoundedFamilies.Xt :=
  {x | ∃ i : Fin 240,u.testBit i.val=true ∧ bit (row i)=x}
theorem physicalWords (u : Nat) (gs : List BoundedFamilies.C)
    (guards : ∀ i : Fin 240,u.testBit i.val=true → ∀ c∈gs,BoundedFamilies.Sat (bit (row i)) c)
    {cs} (run : IsRUPRun (PHP 5 4 ∪ {c | c∈gs}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    ∃ ms : List Nat, ms.length=Conditioned.cost (deck u) cs ∧
      (∀ m∈ms,m∈menu) ∧ dominates u (join ms) := by
  have hotDeck (x) (hx : x∈deck u) : BoundedFamilies.OneHot x := by
    obtain ⟨i,_,rfl⟩ := hx
    exact hot (row i)
  have gDeck (x) (hx : x∈deck u) : ∀ c∈gs,BoundedFamilies.Sat x c := by
    obtain ⟨i,h,rfl⟩ := hx
    exact guards i h
  obtain ⟨ys,le,lg,capt⟩ := Conditioned.refuteCharts gs _ hotDeck gDeck run ended
  classical
  have pick (q : List V) : ∃ m∈menu,legal q → dominates (mask q) m := by
    by_cases h : legal q
    · obtain ⟨m,m1,m2⟩ := chartWord h
      exact ⟨m,m1,fun _ => m2⟩
    · exact ⟨0,by simp [menu],fun good => (h good).elim⟩
  choose word mw sub using pick
  refine ⟨ys.map word,by simpa using le,?_,?_⟩
  · intro m hm
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact mw q
  · intro i hi
    obtain ⟨q,hq,owns⟩ := capt _ ⟨i,hi,rfl⟩
    apply (joinedAt _).mpr
    refine ⟨word q,List.mem_map.mpr ⟨q,hq,rfl⟩,sub q (lg q hq) i ?_⟩
    rw [test]
    exact (readChart q (row i)).mp owns
structure Ticket where
  planes : List Nat
  cap : Nat
  deriving Inhabited
def bounds (t : Ticket) := menu.all (fun m => decide (fee t.planes m ≤ t.cap))
def stops (u k m : Nat) (t : Ticket) := decide ((k-1)*t.cap+fee t.planes m < fee t.planes u)
def checkHead (u k point : Nat) (ts : List Ticket) :=
  menu.all fun m => !m.testBit point || ts.any (stops u k m)
theorem localBound (u k : Nat) (i : Fin 240) (point : u.testBit i.val=true)
    (ts : List Ticket) (priced : ∀ t∈ts,bounds t=true) (testHead : checkHead u k i.val ts=true)
    (ms : List Nat) (legalWords : ∀ m∈ms,m∈menu) (cov : dominates u (join ms)) : k < ms.length := by
  by_contra! small
  obtain ⟨m,mem,hit⟩ := (joinedAt _).mp (cov i point)
  have chosen := List.all_eq_true.mp testHead m (legalWords m mem)
  simp only [hit,Bool.not_true,Bool.false_or] at chosen
  obtain ⟨t,mt,lacks⟩ := List.any_eq_true.mp chosen
  have gap := of_decide_eq_true (show decide ((k-1)*t.cap+fee t.planes m < fee t.planes u)=true from lacks)
  have paid (x) (hx:x∈ms) : fee t.planes x ≤ t.cap :=
    of_decide_eq_true (List.all_eq_true.mp (priced t mt) x (legalWords x hx))
  have ub := markedBudget (ps:=t.planes) ms m mem paid
  have lo := monofee t.planes cov
  have mul := Nat.mul_le_mul_right t.cap (Nat.sub_le_sub_right small 1)
  omega
end PEqualNP.Outside.L_meta_9248.LocalPrice
namespace PEqualNP.Outside.L_meta_9248.LocalPrice
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9246
open NineBoard Indexed
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def negUnits (qs : List V) : List BoundedFamilies.C := qs.map (fun q => {(q,false)})
def agrees (u : Nat) (qs : List V) : Bool :=
  (List.finRange 240).all fun i => !(u.testBit i.val) || qs.all (fun q => !bit (row i) q)
theorem localPhysical {qs : List V} {u k : Nat} {i : Fin 240} (point : u.testBit i.val=true)
    (ok : agrees u qs=true) (ts : List Ticket) (priced : ∀ t∈ts,bounds t=true)
    (checked : checkHead u k i.val ts=true) {cs}
    (run : IsRUPRun (PHP 5 4 ∪ {d | d∈negUnits qs}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    k < Conditioned.cost (deck u) cs := by
  have guards (j : Fin 240) (hj : u.testBit j.val=true) (c : BoundedFamilies.C)
      (mem : c∈negUnits qs) : BoundedFamilies.Sat (bit (row j)) c := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    have good := List.all_eq_true.mp ok j (List.mem_finRange j)
    simp only [hj,Bool.not_true,Bool.false_or] at good
    have zero := List.all_eq_true.mp good q hq
    exact ⟨(q,false),by simp,by simpa using zero⟩
  obtain ⟨ms,sz,l,w⟩ := physicalWords u (negUnits qs) guards run ended
  rw [←sz]
  exact localBound u k i point ts priced checked ms l w
namespace Row
def territory : Nat := 0xffffffffffffffffffffffffffffff000000000000000000000000000000
def sites : List V := [(0,0),(0,1)]
def w0 : Ticket := ⟨[0xdbaf1be7c5e7fcb75c0b676eb96f000000000000000000000000000000,0x30a10c084806012500a02220841000000000000000000000000000000,0xd020020401040c81000101008100000000000000000000000000000000],31⟩
theorem b0 : bounds w0=true := by decide +kernel
def w1 : Ticket := ⟨[0xd228020405041ca50c0244063822000000000000000000000000000000,0xa090204000050261c0264643862000000000000000000000000000000,0xd020100005040c810008020a0000000000000000000000000000000000],28⟩
theorem b1 : bounds w1=true := by decide +kernel
def w2 : Ticket := ⟨[0xd228122401040ca50c0a6440180a000000000000000000000000000000,0xa090020810400261c026460386a000000000000000000000000000000,0xd020120404000c81000800020005000000000000000000000000000000],28⟩
theorem b2 : bounds w2=true := by decide +kernel
def w3 : Ticket := ⟨[0x90201121004138261c022260280d000000000000000000000000000000,0x91021204000108021001440c100c000000000000000000000000000000,0x81020201000108021001246c0008000000000000000000000000000000,0x90201204000028240c0346403805000000000000000000000000000000,0x4208000005040410400000008000000000000000000000000000000000],89⟩
theorem b3 : bounds w3=true := by decide +kernel
def w4 : Ticket := ⟨[0xc2840204856400121002670c0147000000000000000000000000000000,0x8120200014020440062440020000000000000000000000000000000,0x52ac0280052400b35400466c0166000000000000000000000000000000,0x8084108000000000000062240001000000000000000000000000000000,0xc0001200006000261c004448006f000000000000000000000000000000,0x1228000405040091400201000100000000000000000000000000000000],207⟩
theorem b4 : bounds w4=true := by decide +kernel
def w5 : Ticket := ⟨[0xd02b108400860026000827282163000000000000000000000000000000,0x1200000144008022000044061028000000000000000000000000000000,0x90aa1284058000200009672eb06d000000000000000000000000000000,0x4280008000800022000004000026000000000000000000000000000000,0xd2030000000000200002626c384b000000000000000000000000000000,0x28120405040004000901028100000000000000000000000000000000],207⟩
theorem b5 : bounds w5=true := by decide +kernel
def w6 : Ticket := ⟨[0x12ab10e2848280b6000001000000000000000000000000000000000000,0x128410e280868c935c0001000000000000000000000000000000000000,0xd2831066850680b7400901028000000000000000000000000000000000,0x12ab106285068c93400000028000000000000000000000000000000000,0x28008141868c014c0907000000000000000000000000000000000000,0xc000008400800000000001028000000000000000000000000000000000],180⟩
theorem b6 : bounds w6=true := by decide +kernel
def w7 : Ticket := ⟨[0xdbaf0ae584008cb7580244400000000000000000000000000000000000,0x938e02a5840088965c0020208100000000000000000000000000000000,0xdbaf122484008cb3480800008100000000000000000000000000000000,0x100005040000040941408100000000000000000000000000000000],58⟩
theorem b7 : bounds w7=true := by decide +kernel
def w8 : Ticket := ⟨[0x42001205c405ec10400105008100000000000000000000000000000000,0xd829182481248c80000806080008000000000000000000000000000000,0x42200205c405e410000101000100000000000000000000000000000000,0xca291a0101212c30440305008900000000000000000000000000000000,0x80000800000000000000000000000000000000000000],74⟩
theorem b8 : bounds w8=true := by decide +kernel
def w9 : Ticket := ⟨[0x40a31081010408030c0820208108000000000000000000000000000000,0x908318c100000000000820200000000000000000000000000000000000,0x83000000000c0000000002000d000000000000000000000000000000,0x28b0224814550924c010308810d000000000000000000000000000000,0x40a300004000808100000006000d000000000000000000000000000000,0x92080ae5c145d0904001232e8108000000000000000000000000000000,0x42ab0224800054914001030a0005000000000000000000000000000000,0xd2281a64c104d0134c09030e8100000000000000000000000000000000,0x4020100000410c01000800020008000000000000000000000000000000],1909⟩
theorem b9 : bounds w9=true := by decide +kernel
def w10 : Ticket := ⟨[0x9c1c004e4000009000a9900000000000000000000000000000000,0x122008e24005bc91000800428924000000000000000000000000000000,0x10201a2c003c000000800080800000000000000000000000000000000,0x4400680000008014a9124000000000000000000000000000000,0x102809a200078081400900429924000000000000000000000000000000,0x13a608408000fc91000900400024000000000000000000000000000000,0x11ae014480026483500001480824000000000000000000000000000000,0xa09088700050012500101029100000000000000000000000000000000,0x132a002040049891400800029100000000000000000000000000000000,0x132a092540048093500001029100000000000000000000000000000000,0x1aad09c680077c91400901028900000000000000000000000000000000],10908⟩
theorem b10 : bounds w10=true := by decide +kernel
def w11 : Ticket := ⟨[0x44c0e2e800000b41028004000000000000000000000000000000,0x1028006640a1bc81400b014a0020000000000000000000000000000000,0x1020003c0c1d000000200020004000000000000000000000000000000,0x5400480000009414a0124000000000000000000000000000000,0x1220000740e11091000b414a8020000000000000000000000000000000,0x11ae0060c0206c814000004a8020000000000000000000000000000000,0x13a6004180446893100200480124000000000000000000000000000000,0xa09000600a70012500941008100000000000000000000000000000000,0x132a002440009491400941020000000000000000000000000000000000,0x132a000440669093500941000100000000000000000000000000000000,0x1aad006780e56c91400b01028100000000000000000000000000000000],10908⟩
theorem b11 : bounds w11=true := by decide +kernel
def tickets : List Ticket := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11]
theorem allPriced : ∀ t∈tickets,bounds t=true := by
  intro t h
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
theorem allHeads : checkHead territory 6 130 tickets = true := by decide +kernel
theorem lower {cs} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈negUnits sites}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  exact localPhysical (i:=⟨130,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads run ended
theorem unrestricted {cs} (run : IsRUPRun (PHP 5 4) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  apply localPhysical (qs:=[]) (i:=⟨130,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads (cs:=cs) _ ended
  simpa [negUnits] using run
end Row
namespace Column
def territory : Nat := 0xffffffffffc0000ffffffffffc0000ffffffffffc0000000000000000000
def sites : List V := [(0,0),(1,0)]
def w0 : Ticket := ⟨[0xfc00830081400000020ff020240000008140809fc0000000000000000000,0xfc090412040000002413f901000000120424040fc0000000000000000000,0x9871285400000261c0921240000128564849000000000000000000000,0xfc000000000000000003f000000000000000000fc0000000000000000000,0x904120400000024100901000000120424040000000000000000000000],115⟩
theorem b0 : bounds w0=true := by decide +kernel
def w1 : Ticket := ⟨[0x844301f5480000426fd2805000000a41900808000000000000000000000,0xd430133e8000076f5d2e10000000541840808000000000000000000000,0x409d14a45200000271e60f44400000168c00808000000000000000000000,0x489f0cb36600000256580200000000f28540000000000000000000000000,0x4841251716800004330b2e40400000141d20000000000000000000000000,0x89a18d71c8000064553a844200000a21540800000000000000000000000,0xdb34e1588000076cb08000400000009860800000000000000000000000,0x9c111f0480000643ec0000000000129120008000000000000000000000,0x1154142000000124dad01000000100d60808000000000000000000000,0x473c083000000030460145400000548060808000000000000000000000,0x800120400000024100901000000120420000000000000000000000000],8141⟩
theorem b1 : bounds w1=true := by decide +kernel
def w2 : Ticket := ⟨[0xc6401800860000063c03402140000000c400940500000000000000000000,0xe6419800860000063803c920400000128200850f00000000000000000000,0xa00898008600000000028041400000010600850a00000000000000000000,0x800120400000020000901000000120424040000000000000000000000,0x4000000000000000000000000000000000000000000],59⟩
theorem b2 : bounds w2=true := by decide +kernel
def w3 : Ticket := ⟨[0x949600084800005c000826108000009a4008c0a00000000000000000000,0x5940e00084800005e401cb200800001a8080842f00000000000000000000,0xd001e0008480000024034001080000000480842500000000000000000000,0x800120400000024000901000000120424040000000000000000000000],59⟩
theorem b3 : bounds w3=true := by decide +kernel
def w4 : Ticket := ⟨[0x3400a48030800001021280211000007a4000a40e00000000000000000000,0x7400a490b08000002683c0211000006a4024804f00000000000000000000,0x5000a4029080000040914021100000000010044500000000000000000000,0x904020000000024100901000000020024040000000000000000000000,0x100000000000000000000000000000],59⟩
theorem b4 : bounds w4=true := by decide +kernel
def w5 : Ticket := ⟨[0xa000c400940000040210d01218000040843c300b00000000000000000000,0xf009c000940000000311d83218000012901c300f00000000000000000000,0x502044009400000003114120180000201400000500000000000000000000,0x904120400000024100100000000120404000000000000000000000000,0x20000000000000000000000000],59⟩
theorem b5 : bounds w5=true := by decide +kernel
def w6 : Ticket := ⟨[0x88084922a0000004a314021800000574012c40100000000000000000000,0xa8008c80aa0000002e23c021800000474026820b00000000000000000000,0xb0008c108a00000000328021800000000000060e00000000000000000000,0x904020000000024100901000000020024040000000000000000000000,0x100000000000000000000000000000],59⟩
theorem b6 : bounds w6=true := by decide +kernel
def w7 : Ticket := ⟨[0x502494008c00000802102912c00000a48427300400000000000000000000,0xf00d90008c0000000252a932c00000168823300e00000000000000000000,0xa00014008c0000000252c020c00000000c00000b00000000000000000000,0x904120400000024100800000000120420000000000000000000000000,0x4000000000000000000000000],59⟩
theorem b7 : bounds w7=true := by decide +kernel
def w8 : Ticket := ⟨[0x103e040301000000c06011446000000a430c0080c0000000000000000000,0xb03e060301000000c0629841600000110705008ac0000000000000000000,0xa8060203010000000012a140000000030005008a00000000000000000000,0x800120400000020000901000000120424040000000000000000000000,0x100000000000000000000000000000000000000000],59⟩
theorem b8 : bounds w8=true := by decide +kernel
def w9 : Ticket := ⟨[0x694060020180000a0182a10220000002210400aa00000000000000000000,0x6d4862022100000a0182b803200000102504088ac0000000000000000000,0xd40060221000000200031060000000260040880c0000000000000000000,0x4120400000000100901000000120424040000000000000000000000,0x20000000000000000000000000000000000000000000],59⟩
theorem b9 : bounds w9=true := by decide +kernel
def w10 : Ticket := ⟨[0x1001227824000003042a8108200000a8400442c800000000000000000000,0x1c41026821000003201ab108200000a840206488c0000000000000000000,0x8c41024025000001040031082000000004042002c0000000000000000000,0x904100000000024100901000000100024040000000000000000000000,0x400000000000000000000000000],59⟩
theorem b10 : bounds w10=true := by decide +kernel
def w11 : Ticket := ⟨[0x1ab9a472f7400004e2024c90140000c97749128c00000000000000000000,0xa29844f3a5400002850280905400009be621330e80000000000000000000,0x9429c6a264c0000c660850263800004840a0900280000000000000000000,0x229640100c00006650004a0740000528029800000000000000000000000,0x408060214000000200810020c0000420060010000000000000000000000,0x100500000000004100800100000101420000000000000000000000000,0x200000000000000000000000],235⟩
theorem b11 : bounds w11=true := by decide +kernel
def w12 : Ticket := ⟨[0xe03180ea960000002682a6282000002a016980ab80000000000000000000,0xb1900db8114000048696e4924000006a14489a6a80000000000000000000,0xa89827701240000426b784d0e0000058001b93ce40000000000000000000,0xa9b88e900240000c84a38400c00000188119834e40000000000000000000,0xe9a022388180000405a38a4ac000006a1413ab4f40000000000000000000,0x188100a810c00000a58442c0e000002a04622be040000000000000000000,0xb8b9631211c0000400b7c86220000018841220ce40000000000000000000,0x1128464010000008a624680a400000028521aa4080000000000000000000,0x5809c5d09440000423004a9a20000002016098e140000000000000000000,0x1010500000000042500080a000000421420004000000000000000000000,0x800120400000000100800000000100000002000000000000000000000],6799⟩
theorem b12 : bounds w12=true := by decide +kernel
def w13 : Ticket := ⟨[0xa3011202110000000508480b180000c20900506200000000000000000000,0xaf080642010000040408780b380000d005005062c0000000000000000000,0xd01004201000004040a300a2000004200200008c0000000000000000000,0x904120400000024100001000000120400040000000000000000000000,0x20000000000000000000000000],59⟩
theorem b13 : bounds w13=true := by decide +kernel
def w14 : Ticket := ⟨[0x40302050000000264100180200000000034440080000000000000000000,0x440904200480000020383901000000081a200680c0000000000000000000,0xa00a06150500000028128881200000100022040a00000000000000000000,0x100000000000004000100000000100404000000000000000000000000],42⟩
theorem b14 : bounds w14=true := by decide +kernel
def w15 : Ticket := ⟨[0x845068d000002ec900920000000050800008e80000000000000000000,0x10c51153840000590e00031000000170e00808c80000000000000000000,0x22017413280000651600a81000000132680008e80000000000000000000,0x1001c208c9400008ed9002908000001c6ae0800e80000000000000000000,0x5010a46c00004741002908000001f6680808e80000000000000000000,0x512129d0000026c300091800000152ac0000800000000000000000000,0x10981060c40000125100100000000120c20808000000000000000000000,0x804100000000000000901000000000020000000000000000000000000],817⟩
theorem b15 : bounds w15=true := by decide +kernel
def w16 : Ticket := ⟨[0xe05120601000000840908c1180000a20900036080000000000000000000,0xac0c160601000000140b80c0380000140d00036a80000000000000000000,0xa005000601000000140a98c0200000060020000a40000000000000000000,0x904120400000024100001000000120400040000000000000000000000,0x20000000000000000000000000],59⟩
theorem b16 : bounds w16=true := by decide +kernel
def tickets : List Ticket := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16]
theorem allPriced : ∀ t∈tickets,bounds t=true := by
  intro t h
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
theorem allHeads : checkHead territory 6 84 tickets = true := by decide +kernel
theorem lower {cs} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈negUnits sites}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  exact localPhysical (i:=⟨84,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads run ended
theorem unrestricted {cs} (run : IsRUPRun (PHP 5 4) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  apply localPhysical (qs:=[]) (i:=⟨84,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads (cs:=cs) _ ended
  simpa [negUnits] using run
end Column
namespace Diagonal
def territory : Nat := 0xffffff00003ffffffffff00003fffffffffffff03ffff000000000000000
def sites : List V := [(0,0),(1,1)]
def w0 : Ticket := ⟨[0xd64a95000000012632375000000022004200110000000000000000000000,0xd4fd9700001684fcee3f500002630f5d866ba5103e7cf000000000000000,0x4ecf97000000013e3e3ec000000023014201110010200000000000000000,0x87490b0000204827244d40000014828068005a0000000000000000000000,0x482332000030a500552a8000002f20c88608e5000840f000000000000000,0x2008850000030c802214200000c188060c460610261c0000000000000000,0x4000000000000020000100020000000000000000000000000],472⟩
theorem b0 : bounds w0=true := by decide +kernel
def w1 : Ticket := ⟨[0x8aa022000000a3b02b572000030502048030409020480000000000000000,0x8623860000050182cdab500000a48090013444c020811000000000000000,0x6a3100000004038001001000000100c00124001030810000000000000000,0x40c32200000504100e3a60000083106089040010008c1000000000000000,0x84000001868020040000020000100000040030400000000000000000],134⟩
theorem b1 : bounds w1=true := by decide +kernel
def w2 : Ticket := ⟨[0x57c8f0000035494a2600c00003bf48a2c8bc50401d694000000000000000,0x1aa9100000250a8b64614000029cd858742da22029178000000000000000,0x17c1600000351d4f0620c00001af80920c102e60115d8000000000000000,0x241f8000006900300010000035c9812f084f2200db44000000000000000,0x4800c8000014c60026010000023348401c00844022400000000000000000,0x8000400000000000008400840000000000000000000000],265⟩
theorem b2 : bounds w2=true := by decide +kernel
def w3 : Ticket := ⟨[0x204a00000015bb8a1b50c000020ea8b2d4b20000126c8000000000000000,0x1324000000321884774040000014a05a5809580020a84000000000000000,0x8116040000362bca2f104000001e90acc89128001008c000000000000000,0x137c00000010284c6c40000000188060c039790020a08000000000000000,0x226e04000021110e5b40c000001e30c4802b310032048000000000000000,0xb2060400002209068010c00002149c88e893100012808000000000000000,0x2029440000210a09fc1080000208bc0454ae610002288000000000000000,0x202c400000515031350400000a160d29080f10038000000000000000000,0x1084000030844000000000002700000c00a00008404000000000000000],2740⟩
theorem b3 : bounds w3=true := by decide +kernel
def w4 : Ticket := ⟨[0x4b452500001ca2a203daa00001b5400d8b08840012c80000000000000000,0x4149e3000024f9f60048e00000985a6dcb0d00e036c94000000000000000,0x6ee8e000002a61609543f00000166c00420de0e000164000000000000000,0x222c4700001e9a1ad44ae00000966d48c00d4ca004520000000000000000,0x44ecb7000010015243cc000003b340740025a59000090000000000000000,0x100000004008020040000020018500220005020000000000000000000,0x40000000000000000],389⟩
theorem b4 : bounds w4=true := by decide +kernel
def w5 : Ticket := ⟨[0xa36a380000070b82601a3000018129800d0850401e641000000000000000,0x222a5800000a09128048a0000135507342391000042aa000000000000000,0x34b4200000d43a64129000000643912092310c012268000000000000000,0x84097a00000850202072100001d1688b6e0854000b441000000000000000,0x6232a000001430641a92000018048321bb1048033242000000000000000,0x401000000d128000480000029010420102040010020000000000000000,0x4000000000000000000000000000000000000000000],388⟩
theorem b5 : bounds w5=true := by decide +kernel
def w6 : Ticket := ⟨[0x3924d000001e00322b300000220661be02411a000600000000000000000,0x2c0bf000034b001222200000080ee08a000923028640000000000000000,0x2fe990000317e234eb300000040a50b200489203c000000000000000000,0x153c900001060000013000003a16c1b6024013021240000000000000000,0x25cb00000402126c8100000160ef1020201eb005240000000000000000,0x32ca800002402106c83000001606f00600099300d240000000000000000,0x94800000568232622000001812f0940009ab019040000000000000000,0xffb4000025ea20488000000161881b802483901d440000000000000000,0x3a41c00000494206c3200000280e70080001c2000600000000000000000,0x33fef000001e8226e92000002612f1b80249db00c440000000000000000,0x7f7c0000059c2148a0000003c100128024040005400000000000000000,0x3405000000560120011000002a1481b6024809008240000000000000000,0x8903000000043000b00000028100126024800008000000000000000000,0x2000000000000000000040000000000000000000000],47075⟩
theorem b6 : bounds w6=true := by decide +kernel
def tickets : List Ticket := [w0,w1,w2,w3,w4,w5,w6]
theorem allPriced : ∀ t∈tickets,bounds t=true := by
  intro t h
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
theorem allHeads : checkHead territory 6 102 tickets = true := by decide +kernel
theorem lower {cs} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈negUnits sites}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  exact localPhysical (i:=⟨102,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads run ended
theorem unrestricted {cs} (run : IsRUPRun (PHP 5 4) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    7 ≤ Conditioned.cost (deck territory) cs := by
  apply localPhysical (qs:=[]) (i:=⟨102,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads (cs:=cs) _ ended
  simpa [negUnits] using run
end Diagonal
namespace TrueSide
def territory : Nat := 0xfffffffffffffff
def sites : List V := []
def w0 : Ticket := ⟨[0x244818050448800],3⟩
theorem b0 : bounds w0=true := by decide +kernel
def w1 : Ticket := ⟨[0x286014000140000,0x2000210000],4⟩
theorem b1 : bounds w1=true := by decide +kernel
def w2 : Ticket := ⟨[0x3c003c190144800,0x20000000210000],6⟩
theorem b2 : bounds w2=true := by decide +kernel
def w3 : Ticket := ⟨[0x3c0a3c048e00000,0x21000100000000],6⟩
theorem b3 : bounds w3=true := by decide +kernel
def w4 : Ticket := ⟨[0x3c0a3c048019000,0x1002100000000],6⟩
theorem b4 : bounds w4=true := by decide +kernel
def w5 : Ticket := ⟨[0x140a28000c00000,0x21000000010000],4⟩
theorem b5 : bounds w5=true := by decide +kernel
def w6 : Ticket := ⟨[0xa00048c09000,0x20000000210000],4⟩
theorem b6 : bounds w6=true := by decide +kernel
def w7 : Ticket := ⟨[0xdc3020580104300,0x40408000],6⟩
theorem b7 : bounds w7=true := by decide +kernel
def w8 : Ticket := ⟨[0xf45008310040b00,0x8801000],6⟩
theorem b8 : bounds w8=true := by decide +kernel
def w9 : Ticket := ⟨[0xe24a10610410900,0x20008001000],6⟩
theorem b9 : bounds w9=true := by decide +kernel
def w10 : Ticket := ⟨[0x404010610040200,0x100200000800000],4⟩
theorem b10 : bounds w10=true := by decide +kernel
def w11 : Ticket := ⟨[0xe04012440249b00,0x100220000000000],6⟩
theorem b11 : bounds w11=true := by decide +kernel
def w12 : Ticket := ⟨[0xc82000480004200,0x8040008000],4⟩
theorem b12 : bounds w12=true := by decide +kernel
def w13 : Ticket := ⟨[0x23002180104000,0x4000010040000],4⟩
theorem b13 : bounds w13=true := by decide +kernel
def w14 : Ticket := ⟨[0x802004680100100,0x40800000400000],4⟩
theorem b14 : bounds w14=true := by decide +kernel
def w15 : Ticket := ⟨[0x480004200104300,0x40808000000000],4⟩
theorem b15 : bounds w15=true := by decide +kernel
def w16 : Ticket := ⟨[0xa20810610c50b00,0x100020008000000],6⟩
theorem b16 : bounds w16=true := by decide +kernel
def w17 : Ticket := ⟨[0x90302c780104300,0x800000408000],6⟩
theorem b17 : bounds w17=true := by decide +kernel
def w18 : Ticket := ⟨[0x480004200104300,0x40008040000000],4⟩
theorem b18 : bounds w18=true := by decide +kernel
def w19 : Ticket := ⟨[0x445038710040b00,0x200000801000],6⟩
theorem b19 : bounds w19=true := by decide +kernel
def w20 : Ticket := ⟨[0x1a3212580114200,0x4000010000800],6⟩
theorem b20 : bounds w20=true := by decide +kernel
def w21 : Ticket := ⟨[0x1a3204580254200,0x200000010000800],6⟩
theorem b21 : bounds w21=true := by decide +kernel
def w22 : Ticket := ⟨[0x1a280d8c0d800,0x2000210000],6⟩
theorem b22 : bounds w22=true := by decide +kernel
def tickets : List Ticket := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22]
theorem allPriced : ∀ t∈tickets,bounds t=true := by
  intro t h
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
theorem allHeads : checkHead territory 4 0 tickets = true := by decide +kernel
theorem lower {cs} (run : IsRUPRun (PHP 5 4 ∪ {d | d∈negUnits sites}) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    5 ≤ Conditioned.cost (deck territory) cs := by
  exact localPhysical (i:=⟨0,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads run ended
theorem unrestricted {cs} (run : IsRUPRun (PHP 5 4) cs) (ended : (∅:BoundedFamilies.C)∈cs) :
    5 ≤ Conditioned.cost (deck territory) cs := by
  apply localPhysical (qs:=[]) (i:=⟨0,by decide⟩) (by decide +kernel) (by decide +kernel) tickets allPriced allHeads (cs:=cs) _ ended
  simpa [negUnits] using run
end TrueSide
end PEqualNP.Outside.L_meta_9248.LocalPrice
