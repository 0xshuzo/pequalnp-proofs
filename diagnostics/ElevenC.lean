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


namespace PEqualNP.Outside.L_meta_9246.Prices
open NineBoard NineAssembly SupportTickets Indexed Finset TenTariff.BitWeight
def weight (a b : Nat) (x : X) := (a.testBit (index x)).toNat + (b.testBit (index x)).toNat
theorem get (a b : Nat) (i : Fin 240) :
    weight a b (row i) = (a.testBit i.val).toNat + (b.testBit i.val).toNat := by
  simp only [weight,row,(indexed i).2]
theorem allMass (a b : Nat) :
    (∑ x ∈ U, weight a b x) = fast a + fast b := by
  rw [Indexed.mass,fast_count,fast_count,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => get a b i
theorem comparison (q : List V) (m a b : Nat) (dom : mask q &&& m = mask q) :
    (∑ x ∈ S q,weight a b x) ≤ fast (m &&& a) + fast (m &&& b) := by
  rw [Indexed.submass,fast_count,fast_count,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e := congrArg (fun n : Nat => n.testBit i.val) dom
  simp only [Nat.testBit_and] at e ⊢
  by_cases h : (mask q).testBit i.val = true
  · have hm : m.testBit i.val = true := by simpa [h] using e
    simp [h,hm,get]
  · simp [h]
theorem physicalPrices (k : Nat) (T : Finset V) (bank : V → List Nat) (a b M : Nat)
    (fee : V → Nat) (upper : ∀ h ∈ T,fee h ≤ M)
    (cover : ∀ h t, legal (h::t) → ∃ m ∈ bank h, mask (h::t) &&& m = mask (h::t))
    (bound : ∀ h ∈ T, ∀ m ∈ bank h, fast (m &&& a) + fast (m &&& b) ≤ fee h)
    (total : (∑ h ∈ T,fee h)+(k-T.card)*M < fast a + fast b) : Priced k T := by
  refine ⟨weight a b,fee,M,upper,?_,by rwa [allMass]⟩
  intro q hq head
  cases q with
  | nil => simp [S,caught]
  | cons h t =>
    obtain ⟨m,hm,dom⟩ := cover h t hq
    exact (comparison (h::t) m a b dom).trans (bound h head m hm)
end PEqualNP.Outside.L_meta_9246.Prices


namespace PHP54Orbit
set_option maxRecDepth 10000
def support : Array Nat := #[0x0,0x10000,0x30000,0x70000,0xf0000,0x11000,0x21000,0x31000,0x61000,0x71000,0xe1000,0xf1000,0x33000,0x53000,0x73000,0xc3000,0xd3000,0xf3000,0x77000,0xb7000,0xf7000,0xff000,0x11100,0x21100,0x31100,0x61100,0x71100,0xe1100,0xf1100,0x32100,0x42100,0x52100,0x72100,0xc2100,0xd2100,0xf2100,0x33100,0x53100,0x63100,0x73100,0xc3100,0xd3100,0xe3100,0xf3100,0x66100,0x76100,0xa6100,0xb6100,0xe6100,0xf6100,0x77100,0xb7100,0xe7100,0xf7100,0xee100,0xfe100,0xff100,0x33300,0x53300,0x73300,0xc3300,0xd3300,0xf3300,0x65300,0x75300,0x95300,0xa5300,0xb5300,0xe5300,0xf5300,0x77300,0xb7300,0xc7300,0xd7300,0xf7300,0xfc300,0xdd300,0xed300,0xfd300,0xff300,0x77700,0xb7700,0xf7700,0xdb700,0xfb700,0x11110,0x21110,0x31110,0x61110,0x71110,0xe1110,0xf1110,0x22110,0x32110,0x42110,0x52110,0x62110,0x72110,0xc2110,0xd2110,0xe2110,0xf2110,0x33110,0x53110,0x63110,0x73110,0xc3110,0xd3110,0xe3110,0xf3110,0x66110,0x76110,0xa6110,0xb6110,0xe6110,0xf6110,0x77110,0xb7110,0xe7110,0xf7110,0xee110,0xfe110,0xff110,0x33210,0x43210,0x53210,0x73210,0xc3210,0xd3210,0xf3210,0x74210,0x84210,0x94210,0xb4210,0xf4210,0x55210,0x65210,0x75210,0x95210,0xa5210,0xb5210,0xc5210,0xd5210,0xe5210,0xf5210,0x77210,0xb7210,0xc7210,0xd7210,0xf7210,0xcc210,0xdc210,0xfc210,0xdd210,0xed210,0xfd210,0xff210,0x33310,0x53310,0x63310,0x73310,0xc3310,0xd3310,0xe3310,0xf3310,0x65310,0x75310,0x95310,0xa5310,0xb5310,0xe5310,0xf5310,0x66310,0x76310,0xa6310,0xb6310,0xc6310,0xd6310,0xe6310,0xf6310,0x77310,0xb7310,0xc7310,0xd7310,0xe7310,0xf7310,0xcc310,0xdc310,0xec310,0xfc310,0xdd310,0xed310,0xfd310,0xee310,0xfe310,0x66610,0x76610,0xa6610,0xb6610,0xe6610,0xf6610,0x77610,0xa7610,0xb7610,0xe7610,0xf7610,0xca610,0xda610,0xea610,0xfa610,0xbb610,0xdb610,0xeb610,0xfb610,0xee610,0xfe610,0x77710,0xb7710,0xe7710,0xdb710,0xeb710,0xee710,0xeee10,0x33330,0x53330,0x73330,0xc3330,0xd3330,0xf3330,0x55330,0x65330,0x75330,0x95330,0xa5330,0xb5330,0xc5330,0xd5330,0xe5330,0xf5330,0x77330,0xb7330,0xc7330,0xd7330,0xcc330,0xdc330,0xfc330,0xdd330,0xed330,0x76530,0x96530,0xb6530,0xf6530,0x77530,0x97530,0xa7530,0xb7530,0xe7530,0xe9530,0xf9530,0xca530,0xda530,0xfa530,0xbb530,0xdb530,0xeb530,0xee530,0xc7730,0xcb730,0xdc730,0x11111,0x21111,0x31111,0x61111,0x71111,0xe1111,0xf1111,0x22111,0x32111,0x42111,0x52111,0x62111,0x72111,0xc2111,0xd2111,0xe2111,0xf2111,0x33111,0x53111,0x63111,0x73111,0xc3111,0xd3111,0xe3111,0xf3111,0x66111,0x76111,0xa6111,0xb6111,0xe6111,0xf6111,0x77111,0xb7111,0xe7111,0xf7111,0xee111,0xfe111,0x32211,0x42211,0x52211,0x72211,0xc2211,0xd2211,0xf2211,0x33211,0x43211,0x53211,0x63211,0x73211,0xc3211,0xd3211,0xe3211,0xf3211,0x64211,0x74211,0x84211,0x94211,0xa4211,0xb4211,0xe4211,0xf4211,0x55211,0x65211,0x75211,0x95211,0xa5211,0xb5211,0xc5211,0xd5211,0xe5211,0xf5211,0x66211,0x76211,0xa6211,0xb6211,0xc6211,0xd6211,0xe6211,0xf6211,0x77211,0xb7211,0xc7211,0xd7211,0xe7211,0xf7211,0xcc211,0xdc211,0xec211,0xfc211,0xdd211,0xed211,0xfd211,0xee211,0xfe211,0x33311,0x53311,0x63311,0x73311,0xc3311,0xd3311,0xe3311,0xf3311,0x65311,0x75311,0x95311,0xa5311,0xb5311,0xe5311,0xf5311,0x66311,0x76311,0xa6311,0xb6311,0xc6311,0xd6311,0xe6311,0xf6311,0x77311,0xb7311,0xc7311,0xd7311,0xe7311,0xcc311,0xdc311,0xec311,0xfc311,0xdd311,0xed311,0xee311,0x66611,0x76611,0xa6611,0xb6611,0xe6611,0xf6611,0x77611,0xa7611,0xb7611,0xe7611,0xca611,0xda611,0xea611,0xfa611,0xbb611,0xdb611,0xeb611,0xee611,0x33321,0x43321,0x53321,0x73321,0xc3321,0xd3321,0xf3321,0x54321,0x74321,0x84321,0x94321,0xb4321,0xc4321,0xd4321,0xf4321,0x55321,0x65321,0x75321,0x95321,0xa5321,0xb5321,0xc5321,0xd5321,0xe5321,0xf5321,0x77321,0xb7321,0xc7321,0xd7321,0xcc321,0xdc321,0xfc321,0xdd321,0xed321,0x77421,0x87421,0x97421,0xb7421,0xf7421,0xf8421,0x99421,0xa9421,0xb9421,0xe9421,0xf9421,0xbb421,0xdb421,0xfb421,0x55521,0x65521,0x75521,0x95521,0xa5521,0xb5521,0xc5521,0xd5521,0xe5521,0xf5521,0x76521,0x96521,0xb6521,0xc6521,0xd6521,0xf6521,0x77521,0x97521,0xa7521,0xb7521,0xc7521,0xd7521,0xe7521,0xc9521,0xd9521,0xe9521,0xf9521,0xca521,0xda521,0xfa521,0xbb521,0xcb521,0xdb521,0xeb521,0xcc521,0xdc521,0xec521,0xfc521,0xdd521,0xed521,0xee521,0xc7721,0xcb721,0xcc721,0xdc721,0xccc21,0xdcc21,0xfcc21,0xddc21,0xedc21,0x33331,0x53331,0x63331,0x73331,0xc3331,0xd3331,0xe3331,0x55331,0x65331,0x75331,0x95331,0xa5331,0xb5331,0xc5331,0xd5331,0xe5331,0x66331,0x76331,0xa6331,0xb6331,0xc6331,0xd6331,0xe6331,0xc7331,0xcc331,0xdc331,0xec331,0x66531,0x76531,0x96531,0xa6531,0xb6531,0xe6531,0x97531,0xa7531,0xe9531,0xaa531,0xba531,0xca531,0xda531,0xea531,0x66631,0x76631,0xa6631,0xb6631,0xc6631,0xd6631,0xe6631,0xa7631,0xc7631,0xca631,0xda631,0xea631,0xcb631,0xcc631,0xdc631,0xec631,0xcc731,0xccc31,0xdcc31,0xecc31,0x66661,0x76661,0xa6661,0xb6661,0xe6661,0xa7661,0xaa661,0xba661,0xca661,0xda661,0xea661,0xca761,0xeca61,0x33333,0x53333,0xc3333,0x55333,0x65333,0x95333,0xa5333,0xc5333,0xcc333,0x65533,0x95533,0xa5533,0x96533,0xc6533,0xc9533,0xca533,0xcc533,0xa9653,0x73333,0x75333,0x75533,0x76533,0x77331,0x77531,0x77631,0x77661,0x77711,0x77721,0x77730,0x97533,0x97653,0xa7533,0xa7761,0xb5333,0xb5533,0xb6533,0xb7331,0xb7531,0xb7631,0xb7661,0xb7711,0xb7721,0xb7730,0xb9653,0xba761,0xbb531,0xbb631,0xbb661,0xc7333,0xc7533,0xc7731,0xca753,0xcb533,0xcb731,0xcc733,0xd3333,0xd5333,0xd6533,0xd7331,0xd7631,0xd7721,0xd7730,0xd9533,0xda533,0xda761,0xdb531,0xdb631,0xdb661,0xdb711,0xdb721,0xdb730,0xdc333,0xdc533,0xdc731,0xdd331,0xdd631,0xdd721,0xdd730,0xdda61,0xddc31,0xddd21,0xddd30,0xe5333,0xe5533,0xe7331,0xe7531,0xe7631,0xe7661,0xe7711,0xe9533,0xe9653,0xea761,0xeb531,0xeb631,0xeb661,0xeb711,0xec533,0xec731,0xed331,0xed631,0xed721,0xed730,0xeda61,0xedc31,0xedd21,0xedd30,0xee331,0xee531,0xee631,0xee661,0xee711,0xeea61,0xeec31,0xeee11,0xf3331,0xf5331,0xf6331,0xf6531,0xf6631,0xf6661,0xf7311,0xf7321,0xf7330,0xf7521,0xf7530,0xf7611,0xf7710,0xf9531,0xfa531,0xfa631,0xfa661,0xfb521,0xfb530,0xfb611,0xfb710,0xfc331,0xfc631,0xfc721,0xfc730,0xfca61,0xfcc31,0xfd311,0xfd321,0xfd330,0xfd521,0xfdc21,0xfe311,0xfe521,0xfe530,0xfe611,0xfe710,0xfee10,0xff111,0xff211,0xff310,0xff421,0xff610,0xff700,0x77333,0x77533,0x77653,0x77731,0x77761,0x77770,0x97753,0xa7753,0xb7333,0xb7533,0xb7653,0xb7731,0xb7761,0xb7770,0xb9753,0xba753,0xbb533,0xbb653,0xbb761,0xbb770,0xbbb61,0xc7733,0xcb733,0xd7333,0xd7533,0xd7731,0xda753,0xdb533,0xdb653,0xdb731,0xdb761,0xdb770,0xdbb61,0xdc733,0xdd333,0xdd533,0xdd731,0xdda53,0xddc33,0xddd31,0xe7533,0xe7731,0xe7761,0xe9753,0xea753,0xeb533,0xeb731,0xeb761,0xebb61,0xed333,0xed533,0xed731,0xeda53,0xedb61,0xedb70,0xedc33,0xedd31,0xee533,0xee731,0xee761,0xee953,0xeeb61,0xeed31,0xeee31,0xeee61,0xf3333,0xf5333,0xf5533,0xf6533,0xf7331,0xf7531,0xf7631,0xf7661,0xf7711,0xf7721,0xf7730,0xf9533,0xf9653,0xfa533,0xfa761,0xfb531,0xfb631,0xfb661,0xfb711,0xfb721,0xfb730,0xfc333,0xfc533,0xfc731,0xfca53,0xfcc33,0xfd331,0xfd631,0xfd721,0xfd730,0xfda61,0xfdc31,0xfdd21,0xfdd30,0xfe331,0xfe531,0xfe631,0xfe661,0xfe711,0xfea61,0xfec31,0xfed21,0xfed30,0xfee11,0xff311,0xff321,0xff330,0xff521,0xff530,0xff611,0xff710,0xffc21,0xffc30,0xffe10,0xfff00]
def rlist : Array Nat := #[0x4688,0x3888,0x44c8,0x28c8,0x3508,0x2708,0x4650,0x3850,0x42d0,0x18d0,0x3310,0x1710,0x4458,0x2858,0x4298,0x1898,0x2318,0x1518,0x3460,0x2660,0x32a0,0x16a0,0x22e0,0x14e0,0x4681,0x3881,0x44c1,0x28c1,0x3501,0x2701,0x4611,0x3811,0x40d1,0x8d1,0x3111,0x711,0x4419,0x2819,0x4099,0x899,0x2119,0x519,0x3421,0x2621,0x30a1,0x6a1,0x20e1,0x4e1,0x4642,0x3842,0x42c2,0x18c2,0x3302,0x1702,0x460a,0x380a,0x40ca,0x8ca,0x310a,0x70a,0x421a,0x181a,0x405a,0x85a,0x111a,0x31a,0x3222,0x1622,0x3062,0x662,0x10e2,0x2e2,0x4443,0x2843,0x4283,0x1883,0x2303,0x1503,0x440b,0x280b,0x408b,0x88b,0x210b,0x50b,0x4213,0x1813,0x4053,0x853,0x1113,0x313,0x2223,0x1423,0x2063,0x463,0x10a3,0x2a3,0x3444,0x2644,0x3284,0x1684,0x22c4,0x14c4,0x340c,0x260c,0x308c,0x68c,0x20cc,0x4cc,0x3214,0x1614,0x3054,0x654,0x10d4,0x2d4,0x221c,0x141c,0x205c,0x45c,0x109c,0x29c]
def clist : Array Nat := #[0xe4,0xb4,0xd8,0x9c,0x78,0x6c,0xe1,0xb1,0xd2,0x93,0x72,0x63,0xc9,0x8d,0xc6,0x87,0x4e,0x4b,0x39,0x2d,0x36,0x27,0x1e,0x1b]
def moves : Array Nat := #[0x21c0011e000116800100000121c8011e080116880100080121d8011e18011698010018012208011e480116c80100480122c8011f0801178801010801,0xb40020780020000020000010b48060788060008060000050b58060798060018060010050b880607c8060048060040050c4806088806010806010005,0x3c00300000300000200000221c0081e000816800700000721d0081e10081690070010072200081e400816c00700400722c0081f0008178007010007,0x400000300000300000321c00a1e000916800900000921d00a1e100916900900100922000a1e400916c00900400922c00a1f0009178009010009,0x400000400000400000421c00b1e000b16800b00000b21d00b1e100b16900b00100b22000b1e400b16c00b00400b22c00b1f000b17800b01000b,0xb40070780070000070000050b48070788070008070000050b58170798170018170000160b881707c8170048170030160c481708881701081700f016,0x3c0080000080000060000071a480816880816880700000603d81e00181e16881700001704081e00481e16b81700301704c81e01081e17781700f017,0x3c00900000900000700000703c80d00080d00000c0000070b501f07901f00101d0000180b801f07c01f00401d0030180c401f08801f01001d00f018,0xa0000080000080000090b400f1e000d16800d0000080b50211e001f16801f0000190b80211e301f16b01f0030190c40211ef01f17701f00f019,0xb0000090000090000090b401007800e00000e0000090b502207902000102000001a0b802207c02000402000301a0c402208802001002000f01a,0xa00000a00000a00000b21c0101e001016801000000a21c0221e002216802200001b21f0221e302216b02200301b22b0221ef02217702200f01b,0xb00000b00000b00000b0b401107801100001100000b0b502307902300102300001c0b802307c02300402300301c0c402308802301002300f01c,0x3c00e00000e00000c00000c03c80e00080e00000c00000c21c02c1e002c16802400002421f02c1e302c16b02400302422b02c1ef02c17702400f024,0x1000000d00000e00000d07881007880e00000d00000d21c02e1e082616802600002521f02e1e382616b02600302522b02e1ef82617702600f025,0x1100000e00000e00000e00081300001200000e00000e21c0301e002d16802700002721f0301e302d16b02700302722b0301ef02d17702700f027,0xf00000f1680100000103fc8103c081000000f00000f3fc8283c08281680280000283ff8283c382816b02800302840b8283cf82817702800f028,0x100000100000110000100b401307801300001000001021c02f1e002f16802a00002921f02f1e302f16b02a00302922b02f1ef02f17702a00f029,0x1100001100001100001103c01400001400001100001121c0311e003116802b00002b21f0311e303116b02b00302b22b0311ef03117702b00f02b,0x1400001200001200001200081400001200001200001221c0361e003216803200003221f0361e303216b03200303222b0361ef03217703200f032,0x1300001400001300001303c81400001300001300001321c8341e003416803300003321f8341e303416b03300303322b8341ef03417703300f033,0x1400001400001400001400001500001400001400001421c0371e003516803500003521f0371e303516b03500303522b0371ef03517703500f035,0x1500001500001500001500001500001500001500001521c0381e003816803800003821f0381e303816b03800303822b0381ef03817703800f038,0xb40180780180000180000160b48180788180008180000160b58180798180018180000160b885607c8560048560000550c485608885601085600c055,0x3c01900001900001700001803c81f00081f00081d00001703d81f00181f00181d00001704085e00485e00405c00005604c85e01085e01005c00c056,0x3c01a00001a00001800001803c82500082500002400001803d8250018250010240000180b805f07c05f00405d0000570c405f08805f01005d00c057,0x1b00001900001900001a0b40280780260000260000190b50280790260010260000190b806207c0600040600000580c406208806001006000c058,0x1c00001a00001a00001a0b402907802700002700001a0b502907902700102700001a0b806307c0610040610000590c406308806101006100c059,0x1b00001b00001b00001c0b402a07802a00002a00001b0b502a07902a00102a00001b0b806407c06400406400005a0c406408806401006400c05a,0x1c00001c00001c00001c0b402b07802b00002b00001c0b502b07902b00102b00001c0b806507c06500406500005b0c406508806501006500c05b,0x3c02000002000001d00001d03c82600082600001d0000241a582616982616902400001d04087c00487c16905d00005d04c87c01087c17505d00c05d,0x2100001e16901f00001f0788211e201f00001e07881f2d182134a81f2d181f00001e0048831e205e16905e00005e0108831ee05e17505e00c05e,0x2200001f00002000001f07882807882600001f00002516982e16902c16902600001f04008407b87c16906000005f04c08408787c17506000c05f,0x2300002000002000002003c02f00002d0000200000271a502f16902d16902700002004008500408216906100006104c08501008217506100c061,0x210000211690220000220b402e07802e00002100002830d02e2d102e16902800002121c0841e00841690620000622280841ec08417506200c062,0x220000220000230000220b402f07802f0000220000291a503016903016902a0000220b708507b0851690640000630c308508708517506400c063,0x2300002300002300002303c03100003100002300002b1a503116903116902b00002304008600408616906500006504c08601008617506500c065,0x3c02700002700002400002403c82700082700002400002403d83a00183a0000390000240b708707b08700307b0000660c308708708700f07b00c066,0x2900002500002700002507882907882700002500002500184107883a00003a0000250b708a07b87d00307d0000670c308a08787d00f07d00c067,0x2a00002600002600002700082f00082d00002600002603d04200103f16803a0000260b708d07b08816807d0000680c308d08708817407d00c068,0x2b00002700002700002700083300003200002700002703d04300104000003b0000270b708e07b08900307e0000690c308e08708900f07e00c069,0x2800002800002a00002912c82f0f082f0000280000280b404207804200003c0000280b708b07b08b00307f00006a0c308b08708b00f07f00c06a,0x2900002900002b0000290b40330780330000290000290b404307804300003d0000290b708c07b08c00308000006b0c308c08708c00f08000c06b,0x2a00002a00002a00002b03c03400003400002a00002a03d04400104416803d00002a0b708f07b08f16808000006c0c308f08708f17408000c06c,0x2b00002b00002b00002b03c03500003500002b00002b03d04500104500003e00002b0b709007b09000308100006d0c309008709000f08100c06d,0x3000002c00002c00002d00083000002c00002c00082d2d183c34983a2d183a00002c0b70961e008716808700006e0c30961ec08717408700c06e,0x3100002d00002d00002d00083400002d00002d0000322d18481e004016804000002d0b70971e008916808900006f0c30971ec08917408900c06f,0x2e00003000002e00002f03c83000002e00002e03c82f38604234904216804100002e21c88d1e008d16808a00007022888d1ec08d17408a00c070,0x2f00003100002f00002f03c83400002f00002f0000330b48481e004416804300002f0b78931e008f16808c0000710c38931ec08f17408c00c071,0x300000300000300000310000360000300000300000344398483490432d104300003021c0971e008e16808e0000722280971ec08e17408e00c072,0x310000310000310000310000370000310000310000350b404b1e00451680450000310b70981e00901680900000730c30981ec09017409000c073,0x350000320000320000320008350000320000320000320b404c0780460000460000320b709907b0910030910000740c309908709100f09100c074,0x3300003500003300003303c8350000330000330000330b48490780490000470000330b789407b0940030920000750c389408709400f09200c075,0x340000340000340000350008370000340000340000340b404d1e00491680490000340b709a1e00941680940000760c309a1ec09417409400c076,0x350000350000350000350000380000350000350000350b404e07804a00004a0000350b709b07b0950030950000770c309b08709500f09500c077,0x3600003600003600003700003600003600003600083721c04c1e004c16804c00003621c0991e00991680990000782280991ec09917409900c078,0x3700003700003700003700003700003700003700003821c04e1e004e16804e00003721c09b1e009b16809b00007922809b1ec09b17409b00c079,0x380000380000380000380000380000380000380000380b404f07804f00004f0000380b709c07b09c00309c00007a0c309c08709c00f09c00c07a,0x3c03b00003b00003900003903c83b00083b00003900003903d83b00183b00003900003921c0c31e00c316809d00009d2280c31ec0c317409d00c09d,0x3d00003a00003b00003a00084300084000003a00003a00184300184000003a00003a21c0c51e20ac16809f00009e2280c51ee0ac17409f00c09e,0x3e00003b00003b00003b00084700004600003b00003b00184700104600003b00003b21c0c71e00c41680a00000a02280c71ec0c41740a000c0a0,0x3c00003c16803d00003d03c04800004800003c00003c03d04800104800003c00003c3fe0ba3c20ba1680a10000a140a0ba3ce0ba1740a100c0a1,0x3d00003d00003e00003d03c04900004900003d00003d03d04900104900003d00003d21c0c61e00c61680a30000a22280c61ec0c61740a300c0a2,0x3e00003e00003e00003e03c04a00004a00003e00003e03d04a00104a00003e00003e21c0c81e00c81680a40000a42280c81ec0c81740a400c0a4,0x4400003f00003f00004016884400003f16884000003f1e18441e184000003f00003f21c0ce1e18a51688a50000a52280ce1ed8a51748a500c0a5,0x4500004000004000004000084900004000004600004007984907904600004000004021c0d01e10ad1680ad0000a62280d01ed0ad1740ad00c0a6,0x410790430000430000410b604300004103c84300004112e8430f184300004100004121e0ae1e10ae1680ae0000a722a0ae1ed0ae1740ae00c0a7,0x420000440000420000431a48440000421a484300004230e0480790480000420000423860b01e10b01a48a80000a83920b01ed0b01b08a800c0a8,0x4300004500004300004303c84900004300004700004307904c07904900004300004321c8ca1e10b21680af0000a92288ca1ed0b21740af00c0a9,0x4400004400004400004500004d00004416804900004407904d1e104900004400004421c0cf1e10b11680b10000aa2280cf1ed0b11740b100c0aa,0x4500004500004500004500004e00004500004a00004507904e07904a00004500004521c0d11e10b31680b30000ab2280d11ed0b31740b300c0ab,0x4a00004600004600004600084a00004600004600004600185100005000004600004621c0d61e00c91680b40000b42280d61ec0c91740b400c0b4,0x4700004a00004700004703c84a00004700004700004703c85100005100004700004721c8cc1e00cc1680b50000b52288cc1ec0cc1740b500c0b5,0x4800004816804900004900084b0000480000480000483c284d3c204c0000480000483fe0bc3c20bb1680b60000b640a0bc3ce0bb1740b600c0b6,0x4900004900004a00004900084e00004900004900004900105307805100004900004921c8d41e00cb1680b80000b72288d41ec0cb1740b800c0b7,0x4a00004a00004a00004a00004f00004a00004a00004a00105400005200004a00004a21c0d71e00cd1680b90000b92280d71ec0cd1740b900c0b9,0x4b00004b00004b00004b00004b00004b16804e00004e3fd04e3c104e00004b00004b3fd0bd3c10bd1680bd0000bd4090bd3cd0bd1740bd00c0bd,0x4c00004c00004e00004c00004c00004c00084e00004c12d8510f185100004c00004c21c0d21e00d21680c10000be2280d21ec0d21740c100c0be,0x4d00004d00004d00004e00004d00004d16884e00004d21c0531e005300004d00004d21c0d31e00d31688bf0000bf2280d31ec0d31748bf00c0bf,0x4e00004e00004e00004e00004e00004e00004f00004e0b405407805400004e00004e21c0d51e00d51680c20000c02280d51ec0d51740c200c0c0,0x4f00004f00004f00004f00004f00004f00004f00004f03c2e90002e900004f00004f21c2e81e02e81682e60002e62282e81ec2e81742e600c2e6,0x5200005000005000005000085200005000005000005000185200005000005000005021c0de1e00d81680d80000d82280de1ec0d81740d800c0d8,0x5100005200005100005100085400005100005100005100185400005100005100005121e0dd1e00da1680d90000d922a0dd1ec0da1740d900c0d9,0x520000520000520000520002e90000520000520000520012e900005200005200005221c2e31e02ca1682ca0002ca2282e31ec2ca1742ca00c2ca,0x530000530000540000530000530788540000530000530b585400005300005300005321d8dc1e08dc1680dc0000db2298dc1ec8dc1740dc00c0db,0x540000540000540000540000540002e900005400005403d2e900005400005400005421d2e21e02e21682d20002d22292e21ec2e21742d200c2d2,0xb40570780570000570000550b48570788570008570000550b58570798570018570000550b885707c8570048570000550c490e08890e01090e00010d,0x3c05800005800005600005703c85f00085f00085d00005603d85f00185f00185d00005604085f00485f00485d00005604c91601091601011400010e,0x3c05900005900005700005703c86700086700006600005703d8670018670010660000570408670048670040660000570c411708811701011500010f,0x5a0000580000580000590b406a0780680000680000580b506a0790680010680000580b806a07c0680040680000580c411a088118010118000110,0x5b0000590000590000590b406b0780690000690000590b506b0790690010690000590b806b07c0690040690000590c411b088119010119000111,0x5a00005a00005a00005b0b406c07806c00006c00005a0b506c07906c00106c00005a0b806c07c06c00406c00005a0c411c08811c01011c000112,0x5b00005b00005b00005b0b406d07806d00006d00005b0b506d07906d00106d00005b0b806d07c06d00406d00005b0c411d08811d01011d000113,0x3c06000006000005c00005d03c86000086000005c00085d1ac06017006017005d00005c1ac86017086017085d00005c04c933010933170114000114,0x3c06100006100005d00005d03c86800086800005d00006603d87d00187d00107b00005d04087d00487d00407b00005d04c93a01093a00f132000115,0x6200005e00006000005f07886207886000005e07885f00188407a07c00107c00005e00488407d07c00407c00005e01094408793300f133000116,0x6300005f00006100005f07886a07886800005f00006700188a00108700107d00005f00488a00408700407d00005f04c14508793a00f134000117,0x6400006000006000006100087000006e00006000006803d08b00108816e07d00006004008b00408816f07d00006004c14601014216e134000118,0x6500006100006100006103c07100006f00006100006903d08c00108900107e00006104008c00408900407e00006104c14701014300f135000119,0x620000620000640000630b407007807000006200006a03d08d00108d00107f00006204008d00408d00407f0000620c314608714600f13600011a,0x630000630000650000630b407107807100006300006b03d08e00108e00108000006304008e00408e0040800000630c314708714700f13700011b,0x6400006400006400006503c07200007200006400006c03d08f00108f16e08000006404008f00408f16f08000006404c14801014816e13700011c,0x6500006500006500006503c07300007300006500006d03d09000109000108100006504009000409000408100006504c14901014900f13800011d,0x3c06900006900006600006603c86900086900006600006603d89e00189e00009d00006604089e00489e00309d0000660c314a08714a00f13900011e,0x6b00006700006900006707886b0788690000670000670018a707889e00009e0000670048a707b89e00309e0000670c314d08793b00f13b00011f,0x6c00006800006800006900087100086f00006800006803d0a80010a500009f0000680400a80040a500309f0000680c315008714b00f13c000120,0x6d00006900006900006900087500007400006900006903d0a90010a60000a00000690400a90040a60030a00000690c315108714c00f13d000121,0x6a00006a00006c00006b12c8710f087100006a00006a0b40a80780a80000a100006a0b70a807b0a80030a100006a0c314e08714e00f13e000122,0x6b00006b00006d00006b0b407507807500006b00006b0b40a90780a90000a200006b0b70a907b0a90030a200006b0c314f08714f00f13f000123,0x6c00006c00006c00006d03c07600007600006c00006c03d0aa0010aa0000a300006c0400aa0040aa0030a300006c0c315208715200f140000124,0x6d00006d00006d00006d03c07700007700006d00006d03d0ab0010ab0000a400006d0400ab0040ab0030a400006d0c315308715300f141000125,0x7200006e00006e00006f00087200006e00006e00086f0b40ba0780ac0000ac00006e0b70ba07b0ac0030ac00006e0c316208715400f154000126,0x7300006f00006f00006f00087600006f00006f0000740b40bb0780ad0000ad00006f0b70bb07b0ad0030ad00006f0c316308715500f155000127,0x7000007200007000007103c87200007000007003c8710b48b00780b00000ae0000700b78b007b0b00030ae0000700c395808715800f156000128,0x7100007300007100007103c8760000710000710000750b48b60780b10000af0000710b78b607b0b10030af0000710c395e08715900f157000129,0x720000720000720000730000780000720000720000760b40bc0780b20000b20000720b70bc07b0b20030b20000720c316408715a00f15a00012a,0x730000730000730000730000790000730000730000770b40bd0780b30000b30000730b70bd07b0b30030b30000730c316508715b00f15b00012b,0x770000740000740000740008770000740000740000740b40be0780b40000b40000740b70be07b0b40030b40000740c316608715c00f15c00012c,0x7500007700007500007503c8770000750000750000750b48b70780b70000b50000750b78b707b0b70030b50000750c395f08715f00f15d00012d,0x760000760000760000770008790000760000760000760b40bf0780b80000b80000760b70bf07b0b80030b80000760c316708716000f16000012e,0x7700007700007700007700007a0000770000770000770b40c00780b90000b90000770b70c007b0b90030b90000770c316808716100f16100012f,0x780000780000780000790000780000780000780008790b40c10780c10000c10000780b70c107b0c10030c10000780c316908716900f169000130,0x7900007900007900007900007900007900007900007a0b40c20780c20000c20000790b70c207b0c20030c20000790c316a08716a00f16a000131,0x7a00007a00007a00007a00007a00007a00007a00007a0b42e60782e60002e600007a0b72e607b2e60032e600007a0c32e50872e500f2e50002e4,0x3c07e00007e00007b00007b03c87e00087e00007b00007b03d89f00189f00007b00009d1a889f16c89f16b09d00007b04c9a10109a116b139000139,0x7f00007c16b07d00007d00088500088200007c00007c07a88d07a88800007c07a0872d588d2d58882d508700007c0109a91e914216b13a00013a,0x8000007d00007e00007d00088c00088900007d00007d0018a80018a500007d00009e16c8ae16c0ac16b09f00007d04c1aa0101a716b13c00013b,0x8100007e00007e00007e00089200009100007e00007e03d0af0010ad00007e0000a01a80af16c0ad16b0a000007e04c1ab0101a816b13d00013d,0x7f00007f16b08000008003c09300009300007f00007f03d0b00010b000007f0000a11a80b016c0b016b0a100007f04c1ac0101ac16b13e00013e,0x8000008000008100008003c09400009400008000008003d0b10010b10000800000a21a80b216c0b216b0a300008004c1ad0101ad16b14000013f,0x8100008100008100008103c09500009500008100008103d0b30010b30000810000a41a80b316c0b316b0a400008104c1ae0101ae16b141000141,0x8600008200008200008200089300008216b0890000890798931e60890000820790892d489334f0892d40890000820109c31e614316b143000143,0x831e608416b0840000842250840000831a788403c88429d88425e8840000830f18844f68844b788443c8840000832251441e614416b144000144,0x8407908500008500008403c88d00008403c88b00008a0f188d0f188b00008407908a2d409634f08d2d408d0000840c21a91e614616b146000145,0x8500008600008500008503c89300008516b08c00008c0790971e608f00008507908e2d409734f08f2d408e00008504b9c31e614816b147000147,0x8600008600008600008600009800008616b0900000900790981e60900000860790902d409834f0902d40900000860101c71e614916b149000149,0x8e00008700008900008700088e0000870008890000870798a107989f00008707989e16c8c516b0c316b0ac00008704b1c80859a116b15400014a,0x8f00008800008800008916b88f00008816b8890000880798b00790ac0000880000a52d58b02d50ac16b8a500008804b1c91e11a716b94b00014b,0x900000890000890000890008940000890000910000890798b60790ad0000890000a616c8ca16b0c416b0ad00008904b1ca0851a816b15500014c,0x8a00008e00008c00008a03c88e00008a03c88c00008a12e8a80f18a800008a0000a71a78c516b0c516b0ae00008a0c21aa0851aa16b15600014d,0x8b00008f00008b00008c1a788f00008b1a788c00008b0790ba0790b000008b0000a83110b03110ba1a78a800008b3261ac0851ac1a794e00014e,0x8c00009000008c00008c03c89400008c00009200008c0790bb0790b100008c0000a91a78ca16b0c616b0af00008c04b9c40851ad16b15700014f,0x8d00008d00008f00008e00089700008d00009300008d0f18b00790ae00008d0790a816c0ce2d30c516b0b000008d0c01c91e11aa16b158000150,0x8e00008e00009000008e00009900008e00009400008e0f18b60790af00008e0790a916c0d016b0c716b0b200008e0c01ca0851ab16b15a000151,0x8f00008f00008f00009000009a00008f16b09400008f0790bc0790b200008f0000aa16c0cf2d30c616b0b100008f04b1cb1e11ad16b159000152,0x9000009000009000009000009b0000900000950000900790bd0790b30000900000ab16c0d116b0c816b0b300009004b1cc0851ae16b15b000153,0x9500009100009100009100089500009100009100009103c0d20000c90000910000b41a70d216b0c916b0b400009104b1cd00f1c216b15c00015c,0x9200009500009200009203c89500009200009200009203c8cb0000cb0000920000b51a78cb16b0cb16b0b500009204b9c500f1c516b15d00015d,0x9300009316b0940000940008980000930000930000930b48cf0780ca0000930000b630f8cf2d30ca16b0b600009321c9cb1e01c416b15e00015e,0x9400009400009500009400089b00009400009400009403c0d30780cb0000940000b71a70d416b0cc16b0b800009404b1ce0841c516b16000015f,0x9500009500009500009500009c00009500009500009503c0d50000cd0000950000b91a70d516b0cd16b0b900009504b1cf00f1c616b161000161,0x9600009616b09700009700009600009616b89700089712d8c50f18c50000960000ba4788c543c8c516b0ba00009621c1c81e01c816b162000162,0x9700009700009800009700009700009700089a00009912d8ca0f18ca0000970000bb30f0d02d30d016b0bc00009721c1ca1e01ca16b164000163,0x9800009800009800009800009800009816b09b00009b0b40d10780d10000980000bd30f0d12d30d116b0bd00009821c1cc1e01cc16b165000165,0x9900009900009b00009900009900009900089b0000990b40d20780d20000990000be1a70d616b0d616b0c10000990c01cd0841cd16b169000166,0x9a00009a00009a00009b00009a00009a16b89b00009a0b40d40780d400009a0000bf30f8d42d38d416b8bf00009a21c1ce1e01ce16b967000167,0x9b00009b00009b00009b00009b00009b00009c00009b0b40d50780d500009b0000c01a70d716b0d716b0c200009b0c01cf0841cf16b16a000168,0x9c00009c00009c00009c00009c00009c00009c00009c03c2e80002e800009c0002e61a72e816b2e816b2e600009c04b2e700f2e716b2e50002e5,0x3c0a00000a000009d00009d03c8a00008a000009d00009d03d8a00018a000009d00009d0408e00048e00000df00009d0c01d00841d000c1a000016b,0xa200009e0000a000009e0008a90008a600009e00009e0018a90018a600009e00009e0048e80040e50000e000009e0c01d30861af00c1a200016c,0xa300009f00009f0000a00008af0008ad00009f00009f0018af0018ad00009f00009f0400e90040e61680e000009f0c01d60841d11681a200016d,0xa40000a00000a00000a00008b50000b40000a00000a00018b50010b40000a00000a00400ea0040e70000e10000a00c01d70841d200c1a300016e,0xa10000a10000a30000a203c0b60000b60000a10000a103d0b60010b60000a10000a10400eb0040eb0000e20000a10c01d40841d400c1a400016f,0xa20000a20000a40000a203c0b70000b70000a20000a203d0b70010b70000a20000a20400ec0040ec0000e30000a20c01d50841d500c1a5000170,0xa30000a30000a30000a403c0b80000b80000a30000a303d0b80010b80000a30000a30400ed0040ed1680e30000a30c01d80841d81681a5000171,0xa40000a40000a40000a403c0b90000b90000a40000a403d0b90010b90000a40000a40400ee0040ee0000e40000a40c01d90841d900c1a6000172,0xaa0000a50000a50000a60008b10000a50008ad0000a50798b10798ad0000a50000a50048f90790e60000e60000a50c01e70851b000c1b0000173,0xab0000a60000a60000a60008b70000a60000b40000a60798b70790b40000a60000a60048fd0790e70000e70000a60c01e80851b100c1b1000174,0xa70790a90000a90000a70b60a90000a703c8a90000a712e8a90f18a90000a70000a70b60e80790e80000e80000a70c21b20851b200c1b2000175,0xa80000aa0000a80000a903c8b10000a803c8af0000a80798bb0790b60000a80000a803f8f90790eb0000e90000a80c09db0851b500c1b3000176,0xa90000ab0000a90000a903c8b70000a90000b50000a90790be0790b70000a90000a903f8fd0790ec0000ea0000a90c09e10851b600c1b4000177,0xaa0000aa0000aa0000ab0000bf0000aa0000b80000aa0790bf0790b80000aa0000aa0041010790ed0000ed0000aa0c01e90851b700c1b7000178,0xab0000ab0000ab0000ab0000c00000ab0000b90000ab0790c00790b90000ab0000ab0041020790ee0000ee0000ab0c01ea0851b800c1b8000179,0xb20000ac0000ac0000ad0008b20000ac0000ac0008ad0018c60018c40000ac0000ac2d88eb2d88e61680e50000ac0c01f21e19d11681af00017a,0xb30000ad0000ad0000ad0008b80000ad0000ad0000b40018cb0010c90000ad0000ad16c8fe0030f81680e70000ad0c01f30841da1681b100017b,0xae0000b20000ae0000af03c8b20000ae0000ae03c8af03e0ca0010ca0000ae0000ae1a90f916c0f91680e80000ae0c09dd0841dd1681b200017c,0xaf0000b30000af0000af03c8b80000af0000af0000b50010d20010cb0000af0000af03f8fe0030fa1680ea0000af0c09e40841de1681b400017d,0xb00000b00000b20000b10008bc0000b00000b00000b60798cf0790ca0000b00000b003f1031e10f91680eb0000b00c09eb1e11db1681b500017e,0xb10000b10000b30000b10008bf0000b10000b10000b70010d30790cb0000b10000b103f1040780fa1680ed0000b10c09ef0841dc1681b700017f,0xb20000b20000b20000b30000c10000b20000b20000b80010d40010cc0000b20000b216c1042d70fa1680ec0000b20c01f41e11de1681b6000180,0xb30000b30000b30000b30000c20000b30000b30000b90010d50010cd0000b30000b303f1050030fb1680ee0000b30c01f50841df1681b8000181,0xb90000b40000b40000b40008b90000b40000b40000b40018d90000d80000b40000b403f1060030fc0000ef0000b40c01f60841e000c1b9000182,0xb50000b90000b50000b503c8b90000b50000b50000b503c8d90000d90000b50000b503f8ff0030ff0000f00000b50c09e50841e500c1ba000183,0xb60000b60000b80000b70008bd0000b60000b60000b60f28d30f20d20000b60000b60b49040780fe0000f10000b60c09ec0841e200c1bb000184,0xb70000b70000b90000b70008c00000b70000b70000b70010db0780d90000b70000b703f1070780ff0000f20000b70c09f00841e300c1bc000185,0xb80000b80000b80000b90008c20000b80000b80000b80010dc0000da0000b80000b803f1080031001680f20000b80c01f70841e61681bc000186,0xb90000b90000b90000b90002e60000b90000b90000b90012d20002ca0000b90000b903f2d00032c80002c60000b90c02dc0842c700c2c50002c4,0xba0000ba0000bc0000bb0000ba0000ba0008bc0008bb12d8c60f18c60000ba0000ba4040eb3c80eb0000f30000ba2959d42599d400c1bd000187,0xbb0000bb0000bd0000bb0000bb0000bb0008bf0000be12d8cb0f18cb0000bb0000bb2958fe2598fe0000f40000bb2959e22599e200c1be000188,0xbc0000bc0000bc0000bd0000bc0000bc0000c10000bf12d0d40f10d40000bc0000bc2951042591041680f40000bc2951ec2591ec1681be000189,0xbd0000bd0000bd0000bd0000bd0000bd0000c20000c012d0d50f10d50000bd0000bd0b41050781050000f50000bd0c01ed0841ed00c1bf00018a,0xbe0000be0000c00000be0000be0000be0008c00000be12d8d90f18d90000be0000be0b41060781060000f60000be0c01ee0841ee00c1c000018b,0xbf0000bf0000bf0000c00000bf0000bf0008c20000bf0b40dc0780dc0000bf0000bf0b41080781080000f70000bf0c01f10841f100c1c100018c,0xc00000c00000c00000c00000c00000c00002e60000c00b42d20782d20000c00000c00b42d00782d00002db0000c00c02cf0842cf00c2da0002d9,0xc10000c10000c10000c20000c10000c10000c10008c203c0dd0000dd0000c10000c103f1090031091680f60000c10c01f80841f81681c000018d,0xc20000c20000c20000c20000c20000c20000c20002e603c2e20002e20000c20000c203f2e00032e01682db0000c20c02df0842df1682da0002de,0xc70000c30000c30000c40008c70000c30000c30008c40018c70000c30000c30018c42d48e234c8e02d48e00000c30c01fd1e01d01681d000018e,0xc80000c40000c40000c40008cc0000c40000c40000c90018cc0000c40000c40010c92d48f134c0e72d40e70000c40c01fe1e01d21681d200018f,0xc50000c70000c50000c60008d00000c50000c50000ca0018d00000c50000c50010ca43c8eb34c0e92d40e80000c521e1f21e01d61681d3000190,0xc60000c80000c60000c60008d40000c60000c60000cb0018d40000c60000c60010cb2d40f434c0ed2d40ec0000c60c21fb1e01d81681d5000191,0xc70000c70000c70000c80000d60000c70000c70000cc0010d60000c70000c70010cc43c8f134c0ea2d40ea0000c721c1fe1e01d71681d7000192,0xc80000c80000c80000c80000d70000c80000c80000cd0010d70000c80000c80010cd2d40f534c0ee2d40ee0000c80c01ff1e01d91681d9000193,0xcd0000c90000c90000c90008cd0000c90000c90000c90018da0000c90000c90000d82d490a1e00fc1680fc0000c90c02001e01e01681e0000194,0xca0000cc0000ca0000cb0008d10000ca0000ca0000ca03e8d40000ca0000ca03e0d247e10434b0fe1680fd0000ca21e1f41e01e41681e1000195,0xcb0000cd0000cb0000cb0008d50000cb0000cb0000cb0018dc0000cb0000cb0000d90b610c1e01001680ff0000cb0c21fc1e01e61681e3000196,0xcc0000cc0000cc0000cd0008d70000cc0000cc0000cc0010dd0000cc0000cc0000da2d490b34b0ff2d30ff0000cc0c02011e01e51681e5000197,0xcd0000cd0000cd0000cd0002e80000cd0000cd0000cd0012e20000cd0000cd0002ca2d42d61e02c81682c80000cd0c02dd1e02c71682c70002c9,0xce0000ce0000d00000cf0000ce0788d00000ce0788cf0b58d00000ce0000ce0b58cf4f48f94b58f943c8f90000ce21d9e71e09e71681e7000198,0xcf0000cf0000d10000cf0000cf0788d40000cf0000d30b58d40000cf0000cf03d0d338a10434b1041681010000cf21d9ef1e09ef1681e9000199,0xd00000d00000d00000d10000d00000d60000d00000d403d0d60000d00000d003d0d447b8fe43c8fe43c8fd0000d021d1f31e01f31681e800019a,0xd10000d10000d10000d10000d10000d70000d10000d503d0d70000d10000d103d0d538a10534b1051681020000d121d1f51e01f51681ea00019b,0xd20000d50000d20000d20000d20008d50000d20000d203d8da0000d20000d203d8d90b590a1e01091681060000d20c19f91e01f81681ee00019c,0xd30000d30000d50000d30000d30788d50000d30000d30b58dc0000d30000d30000db0b590b1e09081681080000d30c19fa1e09f11681f100019d,0xd40000d40000d40000d50000d40008d70000d40000d403d0dd0000d40000d40000dc21d10c34b9081681070000d421d1fc1e09f71681f000019e,0xd50000d50000d50000d50000d50002e80000d50000d503d2e20000d50000d50002d20b52d61e02e01682d00000d50c12d51e02df1682cf0002d1,0xd60000d60000d60000d70000d60000d60000d60008d70000de0000d60000d60000dd43c90a34b1062d31060000d621c2001e01f61681f600019f,0xd70000d70000d70000d70000d70000d70000d70002e80002e30000d70000d70002e243c2d634b2d02d32d00000d721c2dd1e02dc1682dc0002e1,0x2ca0000d80000d80000d8000aca0000d80000d80000d8001aca0000d80000d80000d80b429d0782680002680000d80c029c08426700c267000266,0xd90002ca0000d90000d9000ad20000d90000d90000d9001ad20000d90000d90000d90b62990782890002760000d90c229808428800c275000274,0xda0000da0000da0002ca000ae20000da0000da0000da001ae20000da0000da0000da0b42b51e02891682890000da0c02b41e02881682880002a4,0xdb0000db0002d20000db0000db078ad20000db0000db0b5ad20000db0000db0000db0b5a92078a920002920000db0c1a91084a9100c291000290,0xdc0000dc0000dc0002d20000dc000ae20000dc0000dc03dae20000dc0000dc0000dc0b52b10782b11682920000dc0c12b00842b01682910002ab,0xdd0000dd0000dd0002e20000dd0000dd0000dd000ae2001ae30000dd0000dd0000dd21dab51e02991682990000dd21dab41e02981682980002ba,0xde0000de0000de0002e30000de0000de0000de000ae30000de0000de0000de001ae321c29d1e029d16829d0000de21c29c1e029c16829c0002bd,0x3c0e10000e10000df0000df03c8e10008e10000df0000df03d8e10018e10000df0000df0408e10048e10000df0000df21c23f1e023f168202000202,0xe30000e00000e10000e00008ea0008e70000e00000e00018ea0018e70000e00000e00048ea0048e70000e00000e021c2411e922b168204000203,0xe40000e10000e10000e10008f00000ef0000e10000e10018f00010ef0000e10000e10048f00040ef0000e10000e121c2431e0240168205000205,0xe20000e21680e30000e303c0f10000f10000e20000e203d0f10010f10000e20000e20400f10040f10000e20000e240523c3c923c168206000206,0xe30000e30000e40000e303c0f20000f20000e30000e303d0f20010f20000e30000e30400f20040f20000e30000e321c2421e0242168208000207,0xe40000e40000e40000e403c2c60002c60000e40000e403d2c60012c60000e40000e40402c60042c60000e40000e421c2c31e02c31682be0002be,0xec0000e50000e70000e50008ec0000e50008e70000e50800ec0800e70000e50000e50808ec0808e70000e50000e521c2451e8212168212000209,0xed0000e60000e60000e71688ed0000e61688e70000e60018fa0018f80000e60000e60048fa0048f80000e60000e621c2471e821d168a0a00020a,0xee0000e70000e70000e70008f20000e70000ef0000e70018ff0010fc0000e70000e70048ff0040fc0000e70000e721c2491e622c16821300020b,0xe80000ec0000ea0000e803c8ec0000e803c8ea0000e803e0fd0010fd0000e80000e80410fd0040fd0000e80000e822522d1e622d16821400020c,0xe90000ed0000e90000ea1a48ed0000e91a48ea0000e91a60fe0010fe0000e90000e91a90fe0040fe0000e90000e938d22f1e622f1a4a0d00020d,0xea0000ee0000ea0000ea03c8f20000ea0000f00000ea0011060010ff0000ea0000ea0041060040ff0000ea0000ea21ca441e623116821500020e,0xeb0000eb0000ed0000ec0008f40000eb0000f10000eb07e90407e0fe0000eb0000eb07f90407f0fe0000eb0000eb40723826022616821600020f,0xec0000ec0000ee0000ec0000f60000ec0000f20000ec00110707e0ff0000ec0000ec00410707f0ff0000ec0000ec21c2461e622e168218000210,0xed0000ed0000ed0000ee0000f70000ed1680f20000ed0011080011000000ed0000ed0041080041000000ed0000ed21c2481e6230168217000211,0xee0000ee0000ee0000ee0002db0000ee0002c60000ee0012d00012c80000ee0000ee0042d00042c80000ee0000ee21c2ce1e62c21682c00002bf,0x2c60000ef0000ef0000ef000ac60000ef0000ef0000ef001a760002680000ef0000ef004a760032680000ef0000ef21c2b91e0265168262000262,0xf00002c60000f00000f003cac60000f00000f00000f003ca760002760000f00000f003fa760032760000f00000f021caa31e02a3168270000270,0xf10000f11680f20000f20008f50000f10000f10000f100110b00010a0000f10000f100410b00310a0000f10000f140523e3c923d168219000219,0xf20000f20002c60000f2000adb0000f20000f20000f20012920002890000f20000f20042920032890000f20000f221caaa1e02731682a0000286,0xf30000f31680f40000f40000f30000f31688f40008f44040f43c80f40000f30000f34048f43c88f40000f30000f340421a3c821a16821a00021a,0xf40000f40000f50000f40000f40000f40008f70000f603c10c00010c0000f40000f403f10c00310c0000f40000f440423b3c823b16821c00021b,0xf50000f50000f50000f50000f50000f51682db0002db03c2d60002d60000f50000f503f2d60032d60000f50000f54022d83c62d81682d30002d3,0xf60000f60002db0000f60000f60000f6000adb0000f603c2990002990000f60000f603f2990032990000f60000f621c27b1e027b1682b6000296,0xf70000f70000f70002db0000f70000f7168adb0000f703c2b10002b10000f70000f703f2b10032b10000f70000f721c28f1e028f168aae0002ae,0xfb0000f80000f80000f80009000000f80000f80000fc1699000000f81690fc0000f81e49001e40fc0000f80000f821c24b1e421e16921e00021e,0xf907b0fa0000fa0000f90009010000f90000f90000fd03e9040000f91690fe0000f90f59041e40fe0000f90000f92252341e422016922000021f,0xfa0000fb0000fa0000fa0009080000fa0000fa0000ff1699080000fa1690ff0000fa1e41091e41000000fa0000fa21e24a1e4222169221000221,0xfb0000fb0000fb0000fb0002e00000fb0000fb0002c81692e00000fb1692c80000fb1e42e01e42c80000fb0000fb21c2d71e42c11692c10002c1,0x2c80000fc0000fc0000fc000ac80000fc0000fc0000fc001a890000fc0002680000fc07ca8907b2680000fc0000fc21c2bb1e3264168264000263,0xfd07b0ff0000ff0000fd0009020000fd0000fd0000fd03e9070000fd03e1060000fd0f59070f51060000fd0000fd2252361e3232168232000223,0xfe0001000000fe0000ff0009050000fe0000fe0000fe1a69080000fe1a61060000fe07c90c07b10a0000fe0000fe38d23a1e32331a6227000224,0xff0002c80000ff0000ff000ad00000ff0000ff0000ff001a920000ff0002760000ff07c29907b2890000ff0000ff21e2a71e32a2168272000271,0x1000001000001000002c8000ae00001000001000001000012b100010016828900010007c2b11e328900010000010021cab21e32871682870002a1,0x10100010100010100010200010107b1080001080001010ba10800010103d1080001011331080f41080001010001012222351e3235168235000225,0x10200010200010200010200010207b2d00002d00001020ba2d000010203d2d00001021332d00f42d00001020001022222cd1e32cd1682cd0002cb,0x1030001031a510400010400010325d10400010307b9044f410400010331290400010356f9043ca9040001030001034f422825d2281a5228000228,0x10400010400010500010400010407b9080001040001071a51090001041a51080001040f590c07b90b00010400010438a2391e3a371a522a000229,0x1050001050001050001050001050002e00001050002d01a52e00001051a52d00001053122d607b2d600010500010538a2d41e32d41a52cc0002cc,0x1060002d0000106000106000106000ad000010600010603da8900010603da7600010607b29d07b29900010600010621da6c1e32b816827a000279,0x1070001070002d000010700010707bad000010700010703d2990001070002920001070f529907ba9200010700010721d2781e3aa91682a900028d,0x1080001080001080002d0000108000ae000010800010803d2b100010816829200010807b2b507b2b100010800010821d28c1e3aaf16828e0002a8,0x1090001090001090002e0000109000109000109000ae0169ab50001091682990001091e4ab51e329900010900010921c29a1e32971682970002b7,0x10a00010a168289000289000ad600010a00010a00010a001ad600010a00010a00010a3caab53c929d00010a00010a4052bc3c929b16827e00027e,0x10b00010b16829200029200010b000ad600010b00010b03dad600010b00010b00010b405ab53c92b500010b00010b405ab33c92b3168281000281,0x10c00010c0002d600010c00010c00010c000ab10002993c82d600010c00010c00010c3c8ab13c829900010c00010c4042ad3c82951682ad000295,0xb410f07810f00010f00010d0b490f07890f00090f00010d0b590f07990f00190f00010d0b890f07c90f00490f00010d0c490f08890f01090f00010d,0x3c11000011000010e00010f03c91700091700091500010e03d91700191700191500010e04091700491700491500010e04c91701091701091500010e,0x3c11100011100010f00010f03c91f00091f00011e00010f03d91f00191f00111e00010f04091f00491f00411e00010f04c91f01091f01011e00010f,0x1120001100001100001110b41220781200001200001100b51220791200011200001100b812207c1200041200001100c4122088120010120000110,0x1130001110001110001110b41230781210001210001110b51230791210011210001110b812307c1210041210001110c4123088121010121000111,0x1120001120001120001130b41240781240001240001120b51240791240011240001120b812407c1240041240001120c4124088124010124000112,0x1130001130001130001130b41250781250001250001130b51250791250011250001130b812507c1250041250001130c4125088125010125000113,0x3c11800011800011400011503c91800091800011400091503d93400193400193200011404093400493400493200011404c934010934010932000114,0x3c11900011900011500011503c92000092000011500011e03d93b00193b00113900011504093b00493b00413900011504c93b01093b010139000115,0x11a00011600011800011707891a07891800011607891700194507a13a00113a00011600494507d13a00413a00011601094508913a01013a000116,0x11b00011700011900011707892207892000011700011f00194d00114a00113b00011700494d00414a00413b00011701094d01014a01013b000117,0x11c00011800011800011900092800012600011800012003d14e00114b00113c00011804014e00414b00413c00011804c14e01014b01013c000118,0x11d00011900011900011903c12900012700011900012103d14f00114c00113d00011904014f00414c00413d00011904c14f01014c01013d000119,0x11a00011a00011c00011b0b412807812800011a00012203d15000115000113e00011a04015000415000413e00011a04c15001015001013e00011a,0x11b00011b00011d00011b0b412907812900011b00012303d15100115100113f00011b04015100415100413f00011b04c15101015101013f00011b,0x11c00011c00011c00011d03c12a00012a00011c00012403d15200115200114000011c04015200415200414000011c04c15201015201014000011c,0x11d00011d00011d00011d03c12b00012b00011d00012503d15300115300114100011d04015300415300414100011d04c15301015301014100011d,0x3c12100012100011e00011e03c92100092100011e00011e03d96c00196c00016b00011e04096c00496c00316b00011e04c96c01096c00f16b00011e,0x12300011f00012100011f07892307892100011f00011f00197507896c00016c00011f00497507b96c00316c00011f01097508796c00f16c00011f,0x12400012000012000012100092900092700012000012003d17600117300016d00012004017600417300316d00012004c17601017300f16d000120,0x12500012100012100012100092d00012c00012100012103d17700117400016e00012104017700417400316e00012104c17701017400f16e000121,0x12200012200012400012312c9290f09290001220001220b417607817600016f0001220b717607b17600316f0001220c317608717600f16f000122,0x1230001230001250001230b412d07812d0001230001230b41770781770001700001230b717707b1770031700001230c317708717700f170000123,0x12400012400012400012503c12e00012e00012400012403d17800117800017100012404017800417800317100012404c17801017800f171000124,0x12500012500012500012503c12f00012f00012500012503d17900117900017200012504017900417900317200012504c17901017900f172000125,0x12a00012600012600012700092a0001260001260009270b418707817a00017a0001260b718707b17a00317a0001260c318708717a00f17a000126,0x12b00012700012700012700092e00012700012700012c0b418807817b00017b0001270b718807b17b00317b0001270c318808717b00f17b000127,0x12800012a00012800012903c92a00012800012803c9290b497e07817e00017c0001280b797e07b17e00317c0001280c397e08717e00f17c000128,0x12900012b00012900012903c92e00012900012900012d0b498407817f00017d0001290b798407b17f00317d0001290c398408717f00f17d000129,0x12a00012a00012a00012b00013000012a00012a00012e0b418907818000018000012a0b718907b18000318000012a0c318908718000f18000012a,0x12b00012b00012b00012b00013100012b00012b00012f0b418a07818100018100012b0b718a07b18100318100012b0c318a08718100f18100012b,0x12f00012c00012c00012c00092f00012c00012c00012c0b418b07818200018200012c0b718b07b18200318200012c0c318b08718200f18200012c,0x12d00012f00012d00012d03c92f00012d00012d00012d0b498507818500018300012d0b798507b18500318300012d0c398508718500f18300012d,0x12e00012e00012e00012f00093100012e00012e00012e0b418c07818600018600012e0b718c07b18600318600012e0c318c08718600f18600012e,0x12f00012f00012f00012f0002e400012f00012f00012f0b42d90782c40002c400012f0b72d907b2c40032c400012f0c32d90872c400f2c400012f,0x1300001300001300001310001300001300001300009310b418d07818d00018d0001300b718d07b18d00318d0001300c318d08718d00f18d000130,0x1310001310001310001310001310001310001310002e40b42de0782de0002de0001310b72de07b2de0032de0001310c32de0872de00f2de000131,0x3c13500013500013200013203c93c00093c00013200013903d93c00193c0001320011391c293c18693c1861390001321c393c18793c187139000132,0x13600013318613400013400094600094200013300013a00194600194200013300113a18694618694218613a00013318794618794218713a000133,0x13700013400013500013400094e00094b00013400013b00194e00194b00013400113b18695618615418613c00013418795618715418713c000134,0x13800013500013500013503c15700015500013500013d03d15700115500013500113d1c215718615518613d0001351c315718715518713d000135,0x13600013618613700013703c15800015800013600013e03d15800115800013600113e1c215818615818613e0001361c315818715818713e000136,0x13700013700013800013703c15900015900013700013f03d15900115900013700113f1c215a18615a1861400001371c315a18715a187140000137,0x13800013800013800013803c15b00015b00013800014103d15b00115b0001380011411c215b18615b1861410001381c315b18715b187141000138,0x3c13d00013d00013900013903c93d00093d00013900013903d96d00196d00013900016b0409a20049a20031a000013904c9a20109a200f1a0000139,0x13e00013a00013c00013b00094700094300013a00013a07a95007a94b00013a07a14a0049aa0049a70031a100013a0109aa0109a700f1a100013a,0x13f00013b00013d00013b00094f00094c00013b00013b00197600197300013b00016c0049b20041af0031a200013b0109b20101af00f1a200013b,0x14000013c00013c00013d00095700095500013c00013c00197c00117a00013c00016d0401b30041b01801a200013c04c1b30101b01831a200013c,0x14100013d00013d00013d00095d00015c00013d00013d03d17d00117b00013d00016e0401b40041b10031a300013d04c1b40101b100f1a300013d,0x13e00013e00014000013f03c15e00015e00013e00013e03d17e00117e00013e00016f0401b50041b50031a400013e04c1b50101b500f1a400013e,0x13f00013f00014100013f03c15f00015f00013f00013f03d17f00117f00013f0001700401b60041b60031a500013f04c1b60101b600f1a500013f,0x14000014000014000014103c16000016000014000014003d1800011800001400001710401b70041b71801a500014004c1b70101b71831a5000140,0x14100014100014100014103c16100016100014100014103d1810011810001410001720401b80041b80031a600014104c1b80101b800f1a6000141,0x14800014200014200014300095800014200015400014b07995807915400014207914b2f01ac2041a71801a70001422f09ac2071a71831a7000142,0x14900014300014300014300095e00014300015500014c07995e07915500014307914c0049c407e1a80031a80001430109c408a1a800f1a8000143,0x1440791460001460001450b614600014403c94603c94512e9460f19460001440f19450bd1a907e1a90031a90001440c91a908a1a900f1a9000144,0x14507914700014700014503c95000014503c94e00014d0f19500f194e00014507914d0041c807e1aa0031aa0001450101c808a1aa00f1aa000145,0x14600014800014600014703c95800014600015600014e0791620791580001460791500041c907e1ac1801aa0001460101c908a1ac1831aa000146,0x14700014900014700014703c95e00014700015700014f0791630791590001470791510041ca07e1ad0031ab0001470101ca08a1ad00f1ab000147,0x14800014800014800014900016400014800015a00015207916407915a0001480791520041cb2041ad1801ad0001480101cb2071ad1831ad000148,0x14900014900014900014900016500014900015b00015307916507915b0001490791530041cc07e1ae0031ae0001490101cc08a1ae00f1ae000149,0x15100014a00014c00014a00095100014a00094c00014a07996f07996d00014a07996c0049d30031d00031af00014a0109d300f1d000f1af00014a,0x15200014b00014b00014c00095900014b00095500014b07997e07917a00014b0001730049db0031d10031b000014b0109db00f1d100f1b000014b,0x15300014c00014c00014c00095f00014c00015c00014c07998407917b00014c0001740049e10031d20031b100014c0109e100f1d200f1b100014c,0x14d00015100014f00014d03c95100014d03c94f00014d12e9760f197600014d00017503f9d30031d30031b200014d04b9d300f1d300f1b200014d,0x14e00015200014e00014f03c95900014e03c95700014e07918707917e00014e00017603f9db0031d40031b300014e04b9db00f1d400f1b300014e,0x14f00015300014f00014f03c95f00014f00015d00014f07918807917f00014f00017703f9e10031d50031b400014f04b9e100f1d500f1b400014f,0x15000015000015200015100096300015000015e0001500f197e07917c0001500791760041e70031d60031b50001500101e700f1d600f1b5000150,0x15100015100015300015100016600015100015f0001510f198407917d0001510791770041e80031d70031b60001510101e800f1d700f1b6000151,0x1520001520001520001530001670001520001600001520791890791800001520001780041e90031d80031b70001520101e900f1d800f1b7000152,0x15300015300015300015300016800015300016100015307918a0791810001530001790041ea0031d90031b80001530101ea00f1d900f1b8000153,0x15a00015400015400015500095a00015400015400095500199000018e00015400017a1819d41819d11801af0001541849d41849d11831af000154,0x15b00015500015500015500096000015500015500015c00199500018f00015500017b1819e20031da1801b10001551849e200f1da1831b1000155,0x15600015a00015600015703c95a00015600015603c95703c99000019000015600017c1be1db1811db1801b20001561c11db1841db1831b2000156,0x15700015b00015700015703c96000015700015700015d03c99500019100015700017d03f9e20031dc1801b400015704b9e200f1dc1831b4000157,0x15800015800015a00015900096400015800015800015e00119807819000015800017e03f1eb0031dd1801b500015804b1eb00f1dd1831b5000158,0x15900015900015b00015900096700015900015900015f00119907819100015900017f03f1ec0031de1801b700015904b1ec00f1de1831b7000159,0x15a00015a00015a00015b00016900015a00015a00016000119a00019200015a0001801811ec1811de1801b600015a1841ec1841de1831b600015a,0x15b00015b00015b00015b00016a00015b00015b00016100119b00019300015b00018103f1ed0031df1801b800015b04b1ed00f1df1831b800015b,0x16100015c00015c00015c00096100015c00015c00015c03c19c00019400015c00018203f1ee0031e00031b900015c04b1ee00f1e000f1b900015c,0x15d00016100015d00015d03c96100015d00015d00015d03c99600019600015d00018303f9e30031e30031ba00015d04b9e300f1e300f1ba00015d,0x15e00015e00016000015f00096500015e00015e00015e0b499907819500015e00018403f1ef0031e40031bb00015e04b1ef00f1e400f1bb00015e,0x15f00015f00016100015f00096800015f00015f00015f03c19d07819600015f00018503f1f00031e50031bc00015f04b1f000f1e500f1bc00015f,0x16000016000016000016100096a00016000016000016003c19e00019700016000018603f1f10031e61801bc00016004b1f100f1e61831bc000160,0x1610001610001610001610002e500016100016100016103c2d10002c90001610002c403f2cf0032c70032c500016104b2cf00f2c700f2c5000161,0x16200016200016400016300016200016200096400096312d9900f199000016200018703f1f20031f20031bd00016204b1f200f1f200f1bd000162,0x16300016300016500016300016300016300096700016612d9950f199500016300018803f1f30031f30031be00016304b1f300f1f300f1be000163,0x1640001640001640001650001640001640001690001670b419a07819a00016400018903f1f40031f41801be00016404b1f400f1f41831be000164,0x16500016500016500016500016500016500016a0001680b419b07819b00016500018a03f1f50031f50031bf00016504b1f500f1f500f1bf000165,0x1660001660001680001660001660001660009680001660b419c07819c00016600018b03f1f60031f60031c000016604b1f600f1f600f1c0000166,0x16700016700016700016800016700016700096a0001670b419e07819e00016700018c03f1f70031f70031c100016704b1f700f1f700f1c1000167,0x1680001680001680001680001680001680002e50001680b42d10782d10001680002d903f2dc0032dc0032da00016804b2dc00f2dc00f2da000168,0x16900016900016900016a00016900016900016900096a03c19f00019f00016900018d03f1f80031f81801c000016904b1f800f1f81831c0000169,0x16a00016a00016a00016a00016a00016a00016a0002e503c2e10002e100016a0002de03f2df0032df1802da00016a04b2df00f2df1832da00016a,0x3c16e00016e00016b00016b03c96e00096e00016b00016b03d96e00196e00016b00016b040a03004a0300020200016b04ca03010a0300c20200016b,0x17000016c00016e00016c00097700097400016c00016c00197700197400016c00016c004a0c00420900020300016c010a0c01020900c20300016c,0x17100016d00016d00016e00097d00097b00016d00016d00197d00197b00016d00016d04020d00420a00020400016d04c20d01020a00c20400016d,0x17200016e00016e00016e00098300018200016e00016e00198300118200016e00016e04020e00420b00020500016e04c20e01020b00c20500016e,0x16f00016f00017100017003c18400018400016f00016f03d18400118400016f00016f04020f00420f00020600016f04c20f01020f00c20600016f,0x17000017000017200017003c18500018500017000017003d18500118500017000017004021000421000020700017004c21001021000c207000170,0x17100017100017100017203c18600018600017100017103d18600118600017100017104021100421100020800017104c21101021100c208000171,0x17200017200017200017203c2c40002c400017200017203d2c40012c40001720001720402bf0042bf0002be00017204c2bf0102bf00c2be000172,0x17800017300017300017400097f00017300097b00017307997f07997b000173000173004a1f07920a00020a000173010a1f08520a00c20a000173,0x179000174000174000174000985000174000182000174079985079182000174000174004a2307920b00020b000174010a2308520b00c20b000174,0x1750791770001770001750b617700017503c97700017512e9770f19770001750001750b620c07920c00020c0001750c220c08520c00c20c000175,0x17600017800017600017703c97f00017603c97d00017607998807918400017600017603fa1f07920f00020d00017604ba1f08520f00c20d000176,0x17700017900017700017703c98500017700018300017707918b07918500017700017703fa2307921000020e00017704ba2308521000c20e000177,0x17800017800017800017900018c00017800018600017807918c07918600017800017800422507921100021100017801022508521100c211000178,0x1790001790001790001790002d90001790002c40001790792d90792c40001790001790042cb0792bf0002bf0001790102cb0852bf00c2bf000179,0x18000017a00017a00017b00098000017a00017a00097b00199100198f00017a00017a03f22600321d00021200017a04b22600f21d00c21200017a,0x18100017b00017b00017b00098600017b00017b00018200199600119400017b00017b03f22700321e00021300017b04b22700f21e00c21300017b,0x17c00018000017c00017d03c98000017c00017c03c97d03e19500119500017c00017c03fa2000322000021400017c04ba2000f22000c21400017c,0x17d00018100017d00017d03c98600017d00017d00018300119c00119600017d00017d03fa2400322100021500017d04ba2400f22100c21500017d,0x17e00017e00018000017f00098900017e00017e00018407999907919500017e00017e03f22807822000021600017e04b22808422000c21600017e,0x17f00017f00018100017f00098c00017f00017f00018500119d07919600017f00017f03f22907822100021700017f04b22908422100c21700017f,0x18000018000018000018100018d00018000018000018600119e00119700018000018003f22a00322200021800018004b22a00f22200c218000180,0x1810001810001810001810002de0001810001810002c40012d10012c900018100018103f2cc0032c10002c000018104b2cc00f2c100c2c0000181,0x2c4000182000182000182000ac4000182000182000182001a7400026600018200018203f27900326300026200018204b27900f26300c262000182,0x1830002c400018300018303cac400018300018300018303ca7400027400018300018303fa7100327100027000018304ba7100f27100c270000183,0x18400018400018600018500098a0001840001840001840f299d0f219c0001840001840b4a290782240002190001840c0a2908422400c219000184,0x1850001850002c4000185000ad900018500018500018500129007827400018500018503f28d07827100028600018504b28d08427100c286000185,0x1860001860001860002c4000ade0001860001860001860012ab0002a400018600018603f2a80032a10002a000018604b2a800f2a100c2a0000186,0x18700018700018900018800018700018700098900098812d9910f19910001870001870b422607822600021a0001870c022608422600c21a000187,0x18800018800018a00018800018800018800098c00018b12d9960f19960001880001880b422707822700021b0001880c022708422700c21b000188,0x18900018900018900018a00018900018900018d00018c12d19e0f119e0001890001890b422a07822a00021c0001890c022a08422a00c21c000189,0x18a00018a00018a00018a00018a00018a0002de0002d912d2d10f12d100018a00018a0b42cc0782cc0002d300018a0c02cc0842cc00c2d300018a,0x18b00018b0002d900018b00018b00018b000ad900018b12da740f1a7400018b00018b0b427907827900029600018b0c027908427900c29600018b,0x18c00018c00018c0002d900018c00018c000ade00018c0b42ab0782ab00018c00018c0b42a80782a80002ae00018c0c02a80842a800c2ae00018c,0x18d00018d00018d0002de00018d00018d00018d000ade03c2ba0002ba00018d00018d03f2b70032b70002b600018d04b2b700f2b700c2b600018d,0x19200018e00018e00018f00099200018e00018e00098f00199200018e00018e00198f0b423c07822b00022b00018e0c023c08422b00c22b00018e,0x19300018f00018f00018f00099700018f00018f00019400199700018f00018f0011940b423d07822c00022c00018f0c023d08422c00c22c00018f,0x19000019200019000019100099a00019000019000019500199a0001900001900011950b623807822f00022d0001900c223808422f00c22d000190,0x19100019300019100019100099e00019100019100019600199e0001910001910011960b623b07823000022e0001910c223b08423000c22e000191,0x19200019200019200019300019f00019200019200019700119f0001920001920011970b423e0782310002310001920c023e08423100c231000192,0x1930001930001930001930002e10001930001930002c90012e10001930001930012c90b42d80782c20002c20001930c02d80842c200c2c2000193,0x2c9000194000194000194000ac9000194000194000194001aa40001940001940002660b429b0782640002640001940c029b08426400c264000194,0x19500019700019500019600099b00019500019500019503e99e00019500019503e19c0b62390782330002320001950c223908423300c232000195,0x1960002c9000196000196000ad1000196000196000196001aab0001960001960002740b62950782870002720001960c229508428700c272000196,0x1970001970001970002c9000ae10001970001970001970012ba0001970001970002a40b42b30782a20002a20001970c02b30842a200c2a2000197,0x19800019800019a00019900019807899a0001980789990b599a0001980001980b59990b5a34078a340002340001980c1a34084a3400c234000198,0x19900019900019b00019900019907899e00019900019d0b599e00019900019903d19d0b5a37078a370002350001990c1a37084a3700c235000199,0x19a00019a00019a00019b00019a00019f00019a00019e03d19f00019a00019a03d19e0b523a07823a00023600019a0c123a08423a00c23600019a,0x19b00019b00019b00019b00019b0002e100019b0002d103d2e100019b00019b03d2d10b52d40782d40002cd00019b0c12d40842d400c2cd00019b,0x19c0002d100019c00019c00019c000ad100019c00019c03daa400019c00019c03da740b5a7e07829700027a00019c0c1a7e08429700c27a00019c,0x19d00019d0002d100019d00019d078ad100019d00019d0b5aab00019d00019d0002900b5a81078a8e00028e00019d0c1a81084a8e00c28e00019d,0x19e00019e00019e0002d100019e000ae100019e00019e03d2ba00019e00019e0002ab0b52ad0782af0002a900019e0c12ad0842af00c2a900019e,0x19f00019f00019f0002e100019f00019f00019f000ae10002bd00019f00019f0002ba0b42bc0782b80002b800019f0c02bc0842b800c2b800019f,0x3c1a30001a30001a00001a003c9a30009a30001a00001a003d9a30019a30001a00001a0040a04004a040001a00002021b4a04178a041742020001a0,0x1a40001a11741a20001a20009ab0009a80001a10001a10019ab0019a80001a10001a10829d60829d10001a10811d02e69d62e69d12e51d00001a1,0x1a50001a20001a30001a20009b40009b10001a20001a20019b40019b10001a20001a2004a0d004a0a0001a2000203178a141782121742040001a2,0x1a60001a30001a30001a30009ba0001b90001a30001a30019ba0011b90001a30001a30402150042130001a30002051b42151782131742050001a3,0x1a40001a41741a50001a503c1bb0001bb0001a40001a403d1bb0011bb0001a40001a40402160042160001a40002061b42161782161742060001a4,0x1a50001a50001a60001a503c1bc0001bc0001a50001a503d1bc0011bc0001a50001a50402170042170001a50002071b42181782181742080001a5,0x1a60001a60001a60001a603c2c50002c50001a60001a603d2c50012c50001a60001a60402c00042c00001a60002be1b42c01782c01742be0001a6,0x1ad0001a70001a80001a70009b50001a70009b00001af0801ad0801a80001a70001a70809b50809b00001a70801af2e39dd36f9d12e21d10001a7,0x1ae0001a80001a80001a80009bb0001a81741b10001b10019c50011c20001a80001a807f9e407f1da0001a807e1d22e39e42e31da2e21d20001a8,0x1a90001ac1741aa0001aa03c9ac0001a91b09aa03c9aa03e1c30011c30001a90001a91379c90f89c90001a90f81c848b9c944c9c944c1c80001a9,0x1aa0001ad0001ab0001aa03c9b50001aa03c9b30001b20019ca0011c40001aa0001aa07f9e707f1db0001aa07e1d32e31f22e31dd2e21d60001aa,0x1ab0001ae0001ab0001ab03c9bb0001ab1741b40001b40011cd0011c50001ab0001ab07f1f307f1de0001ab07e1d72e31f32e31de2e21d70001ab,0x1ac0001ac1741ad0001ad0001bd0001ac1741b50001b52049cb2041c40001ac0001ac07f9eb2041db0001ac07e1d42e39eb36f1db2e21d40001ac,0x1ad0001ad0001ae0001ad0001be0001ad1741b70001b60011ce07e1c50001ad0001ad07f9ef07f1dc0001ad07e1d52e31f436f1de2e21d80001ad,0x1ae0001ae0001ae0001ae0001bf0001ae1741b80001b80011cf0011c60001ae0001ae07f1f507f1df0001ae07e1d92e31f52e31df2e21d90001ae,0x1b60001af0001b10001af0009b60001af0009b10001af0019d50019d20001af0001af080a0f080a0a0001af000209178a2d17722b1742120001af,0x1b70001b00001b00001b11749b70001b01749b10001b00019dc0019da0001b00001b0004a2000421d0001b000020a179a2017921d174a0a0001b0,0x1b80001b10001b10001b10009bc0001b10001b90001b10019e30011e00001b10001b1004a2400421e0001b100020b178a3217722c1742130001b1,0x1b20001b60001b40001b203c9b60001b203c9b40001b203e1e10011e10001b20001b204121f00421f0001b200020c1b3a2d17722d1742140001b2,0x1b30001b70001b30001b41b09b70001b31b09b40001b31b21e20011e20001b30001b30042260042200001b300020d1b52201b52261b0a0d0001b3,0x1b40001b80001b40001b403c9bc0001b40001ba0001b40011ee0011e30001b40001b40042270042210001b400020e1b3a3217722e1742150001b4,0x1b50001b50001b70001b60009be0001b50001bb0001b50011ef0011e40001b50001b500422807f2200001b500020f17823417722f1742160001b5,0x1b60001b60001b80001b60001c00001b60001bc0001b60011f00011e50001b60001b600422907f2210001b60002101782361772311742180001b6,0x1b70001b70001b70001b80001c10001b71741bc0001b70011f10011e60001b70001b700422a0042220001b70002111782351772301742170001b7,0x1b80001b80001b80001b80002da0001b80002c50001b80012cf0012c70001b80001b80042cc0042c10001b80002bf1782cd1772c21742c00001b8,0x2c50001b90001b90001b9000ac50001b90001b90001b9001a750002670001b90001b903f27a0032640001b90002621b327a1772641742620001b9,0x1ba0002c50001ba0001ba03cac50001ba0001ba0001ba03ca750002750001ba0001ba03fa720032720001ba0002701b3a721772721742700001ba,0x1bb0001bb1741bc0001bc0009bf0001bb0001bb0001bb0011fa0001f90001bb0001bb03f2370032330001bb0002191b32371772331742190001bb,0x1bc0001bc0002c50001bc000ada0001bc0001bc0001bc0012910002880001bc0001bc03f28e0032870001bc0002861b32a91772a21742a00001bc,0x1bd0001bd1741be0001be0001bd0001bd1749be0009be03c1fb0001fb0001bd0001bd03f2380032380001bd00021a1b323817723817421a0001bd,0x1be0001be0001bf0001be0001be0001be0009c10001c003c1fc0001fc0001be0001be03f2390032390001be00021b1b323a17723a17421c0001be,0x1bf0001bf0001bf0001bf0001bf0001bf1742da0002da03c2d50002d50001bf0001bf03f2d40032d40001bf0002d31b32d41772d41742d30001bf,0x1c00001c00002da0001c00001c00001c0000ada0001c003c2980002980001c00001c003f2970032970001c00002961b32b81772b81742b60001c0,0x1c10001c10001c10002da0001c10001c1174ada0001c103c2b00002b00001c10001c103f2af0032af0001c10002ae1b3aaf177aaf174aae0001c1,0x1c60001c20001c20001c20009c60001c20001c20001c20019f90001c21741e00001e007c9f91f81e00001c207b1e02e09f93631e02df1e00001c2,0x1c31f81c41741c40001c40009c70001c30001c30001c324c1cb0001c31b21ca03e1ca2c51cb2721ca0001c30f51ca5201cb4cd1ca4491ca0001c3,0x1c407b1c50001c50001c40009cc0001c40001c40001c403e9ef0001c41741e20001e10f59ef1f81e20001c407b1e12e01fb3631e42df1e40001c4,0x1c50001c60001c50001c50009cf0001c50001c50001c50019fa0001c51741e30001e307c1fc1f81e60001c507b1e52e01fc3631e62df1e50001c5,0x1c60001c60001c60001c60002e70001c60001c60001c60012d50001c61742c70002c707c2d51f82c70001c607b2c72e02d53632c72df2c70001c6,0x1c70001c70001c70001c70001c71f81cc1741cc0001cc2401cc0001c71b11cc03d1cc2b91cc2711cc0001c70f41cc5141cc4cc1cc4481cc0001c7,0x1c807b1ca0001ca0001c80001c807b9ca0009ca0001c803d9d60001c803d9d403d9d30f49d60f49d40001c80f49d32df1fd3631f22df1f20001c8,0x1c90001cb0001c90001ca0001c91749cb1749ca0001c903d9dd0001c91b29db03d9db0f41f20f41eb0001c907b1e74491f23639eb2df9e70001c9,0x1ca0001cc0001ca0001ca0001ca0009ce0001cd0001ca03d9e40001ca03d9e203d9e10f41f30f41ec0001ca07b1e82df1fe3631f42df1f30001ca,0x1cb0001cb0001cb0001cc0001cb1f81ce1741ce0001cb03d1f40001cb1741ec0001e90f41f41f81ec0001cb07b1e94491fb3639ef2df9ef0001cb,0x1cc0001cc0001cc0001cc0001cc07b1cf0001cf0001cc03d1f50001cc03d1ed0001ea0f41f50f41ed0001cc07b1ea2df1ff3631f52df1f50001cc,0x1cd0001cf0001cd0001cd0001cd0009cf0001cd0001cd03d9f90001cd1741ee0001ee07b2001f81f80001cd07b1f62df2003631f82df1f60001cd,0x1ce0001ce0001cf0001ce0001ce07b9cf0001ce0001ce03d1fc0001ce1741f10001f00f51fc1f89f10001ce07b9f02df2013639f72df1f70001ce,0x1cf0001cf0001cf0001cf0001cf0002e70001cf0001cf03d2d50001cf1742cf0002cf07b2dd1f82df0001cf07b2dc2df2dd3632df2df2dc0001cf,0x1d70001d00001d20001d00009d70001d00009d20001d00019d70001d00019d20001d007ca0607ca040001d007ca03178a4117423f17422b0001d0,0x1d80001d10001d10001d20009de0001d10009da0001d10019de0001d10019da0001d107ca1607c2120001d107c20a2e6a2f2e522b17621d0001d1,0x1d90001d20001d20001d20009e50001d20001e00001d20019e50001d20011e00001d207ca1907c2130001d207c20b178a4417424017422c0001d2,0x1d30001d70001d50001d30009e80001d30001e10001d30019e80001d30011e10001d30f4a0f0f4a0d0001d307c20c17824517424117422d0001d3,0x1d40001d80001d40001d50009ec0001d40001e20001d40019ec0001d40011e20001d407c21a07c2160001d407c20f32123832123c1b22260001d4,0x1d50001d90001d50001d50009f00001d50001e30001d50019f00001d50011e30001d507c21b07c2170001d507c21017824617424217422e0001d5,0x1d60001d60001d80001d70009f30001d60001e40001d60019f30001d60011e40001d60f4a1607c2140001d607c20d1782472dc24117422f0001d6,0x1d70001d70001d90001d70001f60001d70001e50001d70011f60001d70011e50001d70f4a1907c2150001d707c20e1782491742431742310001d7,0x1d80001d80001d80001d90001f70001d80001e60001d80011f70001d80011e60001d807c21c07c2180001d807c2111782482dc2421742300001d8,0x1d90001d90001d90001d90002dc0001d90002c70001d90012dc0001d90012c70001d907c2d307c2c00001d907c2bf1782ce1742c31742c20001d9,0x1df0001da0001da0001da0009e60001da0001da0001e01759e60001da1751e00001da07ca3307b22c0001da00021e2e3a332e222c17521e0001da,0x1db0001de0001dc0001db0009e90001db0001db0001e103e9ec0001db1751e20001db0f5a280f52260001db00021f2e32382e222f1752200001db,0x1dc0001df0001dc0001dc0009f10001dc0001dc0001e31759f10001dc1751e30001dc07c23907b2300001dc0002212e32392e22301752210001dc,0x1dd0001dd1751de0001de0009f40001dd0001dd0001e41759f40001dd1751e40001dd07ca3407b22d0001dd07b2202e3a342e222d2e22200001dd,0x1de0001de0001df0001de0009f70001de0001de0001e51751f80001de1751e60001de07ca3707b22e0001de07b2212e323a2e22311752220001de,0x1df0001df0001df0001df0002df0001df0001df0002c71752df0001df1752c70001df07c2d407b2c20001df0002c12e32d42e22c21752c10001df,0x2c70001e00001e00001e0000ac70001e00001e00001e0001a880001e00002670001e007ca7e07b2640001e0000263178a6c1742651742640001e0,0x1e10001e50001e30001e10009ea0001e10001e10001e103e9f00001e103e1ee0001e11362290f52270001e10002231b22461742441742320001e1,0x1e20001e60001e20001e30009ed0001e20001e20001e21b29f10001e21b21ee0001e207c23b07b2330001e200022432123932123d1b22270001e2,0x1e30002c70001e30001e3000acf0001e30001e30001e3001a910001e30002750001e307c29507b2870001e30002711782781742731742720001e3,0x1e40001e40001e60001e50009f50001e40001e40001e40019fc0001e40001f90001e40f5a3707b2320001e407b22417824a2dc2441742330001e4,0x1e50001e50002c70001e5000adc0001e50001e50001e50012980001e50002880001e507ca8107b2720001e507b2711782a71742a31742a20001e5,0x1e60001e60001e60002c7000adf0001e60001e60001e60012b00001e61742880001e607c2ad07b2a20001e60002a117828c2dc2731742870001e6,0x1e70001e70001e90001e80001e70009f30001ef0001e703d9f30001e703d1ef0001e7133a200f4a200001e70f4a1f1b12471742471742340001e7,0x1e80001e80001ea0001e80001e80001f60001f00001e803d1f60001e803d1f00001e8133a240f4a240001e80f4a231b12491742491742360001e8,0x1e90001e90001e90001ea0001e90001f70001f10001e903d1f70001e903d1f10001e913322a0f422a0001e90002251b12481742481742350001e9,0x1ea0001ea0001ea0001ea0001ea0002dc0002cf0001ea03d2dc0001ea03d2cf0001ea1332cc0f42cc0001ea0002cb1b12ce1742ce1742cd0001ea,0x1eb0001eb1b11ec0001ec0001eb0009f40001eb0001ef1b19f40001eb1b11ef0001eb0f523807ba340001eb00022831ea344882381b12280001eb,0x1ec0001ec0001ed0001ec0001ec0009f70001ec0001f01b11f80001ec1b11f10001ec0f523b07ba370001ec00022931e23a31e23e1b122a0001ec,0x1ed0001ed0001ed0001ed0001ed0002df0001ed0002cf1b12df0001ed1b12cf0001ed07b2d807b2d40001ed0002cc31e2d431e2d81b12cc0001ed,0x1ee0002cf0001ee0001ee0001ee000acf0001ee0001ee03da880001ee03da750001ee07b29b07b2970001ee0002791b1a6c17427b17427a0001ee,0x1ef0001ef0001f10001f00001ef0009f50001ef0001ef03d9fc0001ef0001fa0001ef0f523907ba350001ef07ba291b124a2dca481742370001ef,0x1f00001f00002cf0001f00001f0000adc0001f00001f003d2980001f00002910001f00f529507ba8e0001f000028d1b12a71742aa1742a90001f0,0x1f10001f10001f10002cf0001f1000adf0001f10001f103d2b00001f11742910001f107b2b307b2af0001f10002a81b128c17428f17428e0001f1,0x1f20001f20001f40001f30001f20001f20009f40009f30019fe0001f20001fb0001f20f4a2f0f4a2d0001f207b22644ca472dc2451742380001f2,0x1f30001f30001f50001f30001f30001f30009f70001f60012000001f30001fc0001f30f4a330f4a320001f307b22717724b2dc24917423a0001f3,0x1f40001f40001f40001f50001f40001f40001f80001f70012010001f41741fc0001f40f423a07b2360001f407b22a44ca4a2dc2461742390001f4,0x1f50001f50001f50001f50001f50001f50002df0002dc0012dd0001f50002d50001f50f42d407b2cd0001f507b2cc1772d72dc2ce1742d40001f5,0x1f60001f60002dc0001f60001f60001f6000adc0001f600029c0001f60002980001f60f4a7e07b27a0001f607b2791772bb1742b91742b80001f6,0x1f70001f70001f70002dc0001f70001f7000adf0001f70002b40001f70002b00001f70f42ad07b2a90001f707b2a8177ab22dcaaa174aaf0001f7,0x1f80001f80001f80002df0001f80001f80001f8000adf175ab40001f81742980001f807b2bc07b2b80001f80002b717729a2dc27b1742970001f8,0x1f90001f9174288000288000ad50001f90001f90001f9001ad50001f90001f90001f90b629a07826c0001f900027e31a29a2dc26c17427e0001f9,0x1fa0001fa1742910002910001fa000ad50001fa0001fa03dad50001fa0001fa0001fa0b5a8c078a8c0001fa000281319a8c2dca8c1742810001fa,0x1fb0001fb1741fc0001fc0001fb0001fb1749fc0009fc0019ff0001fb0001fb0001fb1342480f82460001fb00023b48824844c24617423b0001fb,0x1fc0001fc0002d50001fc0001fc0001fc000ab0000298001add0001fc0001fc0001fc13428c0782780001fc0002953192b22dc2a71742ad0001fc,0x1fd0001fd1741fe0001fe0001fd0001fd1749fe0009fe0001fd0001fd1759fe0019fe130a410f4a410001fd00023c484a41448a4117423c0001fd,0x1fe0001fe0001ff0001fe0001fe0001fe000a010002000001fe0001fe001a01001200130a440f4a440001fe00023d48424944824917423e0001fe,0x1ff0001ff0001ff0001ff0001ff0001ff1742dd0002dd0001ff0001ff1752dd0012dd1302ce0f42ce0001ff0002d84842ce4482ce1742d80001ff,0x2000002000002dd000200000200000200000add000200000200000200001ab400029c130a6c0f4a6c00020000029b3182bb2dc2bb1742bc000200,0x2010002010002010002dd000201000201174add000201000201000201174ab40002b41302a70f42a70002010002b34852a74492a7174ab3000201,0x3c20500020500020200020203ca05000a0500020200020203da05001a05000202000202040a05004a0500020200020204ca4d010a4d00024c000202,0x207000203000205000203000a0e000a0b000203000203001a0e001a0b000203000203004a0e004a0b000203000203010a5101024f00024d000203,0x208000204000204000205000a15000a13000204000204001a15001a13000204000204004a15004a1300020400020404c25201025016824d000204,0x2be000205000205000205000a70000262000205000205001a70001262000205000205004a7000426200020500020504c26d01025f00025e000205,0x20600020600020800020703c21900021900020600020603d21900121900020600020604021900421900020600020604c25301025300024e000206,0x2070002070002be00020703c28600028600020700020703d28600128600020700020704028600428600020700020704c284010284000283000207,0x2080002080002080002be03c2a00002a000020800020803d2a00012a00002080002080402a00042a000020800020804c29e01029e168283000208,0x21000020900020b000209000a10000209000a0b00020908021008020b000209000209080a10080a0b000209000209010a5608024f00024f000209,0x21100020a00020a00020b000a1700020a000a1300020a001a21001a1e00020a00020a004a21004a1e00020a00020a010a5800f25500025000020a,0x2bf00020b00020b00020b000a8600020b00026200020b001a7100126300020b00020b004a7100426300020b00020b010a6900f26000025f00020b,0x20c00021000020e00020c03ca1000020c03ca0e00020c03e22300122300020c00020c04122300422300020c00020c04ba5600f25600025100020c,0x20d00021100020d00020e03ca1700020d03ca1500020d001a2700122400020d00020d004a2700422400020d00020d04ba5800f25700025200020d,0x20e0002bf00020e00020e03ca8600020e00027000020e00127900127100020e00020e00427900427100020e00020e04ba6900f26e00026d00020e,0x20f00020f000211000210000a1b00020f00021900020f07ea2907e22400020f00020f07fa2907f22400020f00020f01025a07e25700025300020f,0x2100002100002bf00021000029600021000028600021000128d07e27100021000021000428d07f27100021000021001028a07e26e000284000210,0x2110002110002110002bf0002ae0002110002a00002110012a80012a10002110002110042a80042a10002110002110102a500f29f00029e000211,0x218000212000212000213000a18000212000212000a13001a2e001a2c000212000212004a2e004a2c000212000212178a57178a5516824f000212,0x2c0000213000213000213000aa0000213000213000262001a72001264000213000213004a72004264000213000213178a6b00f26116825f000213,0x21400021800021400021503ca1800021400021403ca1503e2320012320002140002140412320042320002140002141b5258178258168251000214,0x2150002c000021500021503caa000021500021500027000127a00127200021500021500427a00427200021500021504ba6b00f26f16826d000215,0x216000216000218000217000a1c00021600021600021900123700123300021600021600423700423300021600021604b25b00f259168253000216,0x2170002170002c0000217000aae00021700021700028600128e00128700021700021700428e00428700021700021704b28b00f28516829e000217,0x2180002180002180002c00002b60002180002180002a00012a90012a20002180002180042a90042a200021800021817828b178285168284000218,0x2190002190002a0000286000ad300021900021900021900128100027e00021900021900428100327e00021900021904b28000f27d00027c000219,0x21a00021a00021c00021b00021a00021a000a1c000a1b03c23b00023b00021a00021a03f23b00323b00021a00021a04b25c00f25c00025400021a,0x21b00021b0002d300021b00021b00021b000aae00029603c29500029500021b00021b03f29500329500021b00021b04b29400f29400029300021b,0x21c00021c00021c0002d300021c00021c0002b60002ae03c2ad0002ad00021c00021c03f2ad0032ad00021c00021c04b2ac00f2ac16829300021c,0x22200021d00021d00021e000a2200021d00021d000a1e001a3000021d001a2c00021d07ca3007ca2c00021d00021d2fea591e4a55169a5500021d,0x2c100021e00021e00021e000aa100021e00021e000263001a8700021e00126400021e07ca8707c26400021e00021e010a6a07b26100026100021e,0x21f07b22100022100021f000a2500021f00021f00022303ea2900021f03ea2700021f0f5a290f5a2700021f00021f0bd25a07b25800025800021f,0x220000222000220000221000a2a000220000220000224001a3500022000123200022007ca3907c23300022000022001025d07b259169258000220,0x2210002c1000221000221000aa8000221000221000271001a8e00022100127200022107c29707c28700022100022101027707b28500026f000221,0x2220002220002220002c10002b70002220002220002a10012af0002220012a200022207c2af07c2a20002220002220102a61e4285169285000222,0x22307b271000271000223000acb00022300022300022303ea8d00022303e2790002230f5a8d0f52790002230002230bd28a07b269000269000223,0x2240002a1000224000271000acc00022400022400022403ea8e00022403e27a00022407ca9507b27e00022400022404a27707b27d00026b000224,0x2250002250002250002cb00022507b2a80002a80002250ba2a800022503d2a80002251332a80f42a80002250002250ba2a507b2a50002a5000225,0x22600022a000226000227000226000a2a000226000a2703da3000022603da2e00022607ca3d07b23b00022600022633a25907b25c1a5a57000226,0x2270002cc000227000227000227000aa800022700027903da8700022703da7200022707c29b07b295000227000227049a6a07b2941a5a6b000227,0x22800022800022a00022900022807ba2a00022807ba2903da3900022803d2370002280f5a390f52370002280002280b525d07ba5b00025b000228,0x2290002290002cc00022900022907baa800022900028d03d29700022903d28e0002290f5a9507ba810002290002290b527707ba8000028b000229,0x22a00022a00022a0002cc00022a0002b700022a0002a803d2af00022a03d2a900022a07c2b307b2ad00022a00022a0492a607b2ac1a528b00022a,0x23100022b00022b00022c000a3100022b00022b000a2c001a3100022b00022b001a2c004a42004a4000022b00022b2f0a532f0a502f024f00022b,0x2c200022c00022c00022c000aa200022c00022c000264001aa200022c00022c001264004a7300426500022c00022c2efa7d2ef26116826000022c,0x22d00023100022d00022e000a3600022d00022d000232001a3600022d00022d001232004a4600424400022d00022d2efa5a2ef25816825600022d,0x22e0002c200022e00022e000aa900022e00022e000272001aa900022e00022e00127200427b00427300022e00022e2ef2942ef28516826e00022e,0x22f00022f000231000230000a3a00022f00022f000233001a3a00022f00022f00123307ca4807c24400022f00022f2efa5b3662582ee25700022f,0x2300002300002c2000230000aaf000230000230000287001aaf00023000023000128700428f07c2730002300002302ef2ac36628516829f000230,0x2310002310002310002c20002b80002310002310002a20012b80002310002310012a20042aa0042a30002310002312efa802ef26f2ee26e000231,0x2320002a2000232000272000acd00023200023200023203eaa900023200023203e27a004a7800326c0002320002321b927717726a168269000232,0x2330002330002a2000287000ad4000233000233000233001aad00023300023300027e07ca8c07b26c00023300023317827f1e326a16827d000233,0x234000234000236000235000234000a3a00023400023703da3a00023400023403d23704224a00324a00023400023433325d2eb25d16825a000234,0x2350002350002cd000235000235000aaf00023500028e03daaf00023500023503d28e04228c00328c0002350002351b62a61772a61682a5000235,0x2360002360002360002cd0002360002b80002360002a903d2b800023600023603d2a90422a70032a70002360002363332772eb27716828a000236,0x2370002370002a900028e000237000ad400023700023703daad00023700023700028107d29a07ba8c00023700023704927f1e3aa6168280000237,0x23800023800023a000239000238000238000a3a000a39001a3e00023800023800023b0f8a480f8a46000238000238429a5b3eda5a16825c000238,0x2390002390002d4000239000239000239000aaf000297001ab30002390002390002950f8a8c07b27800023900023929c27f1e32771682ac000239,0x23a00023a00023a0002d400023a00023a0002b80002af0012bc00023a00023a0002ad07c2b207b2a700023a00023a4d0a7f36027716829400023a,0x23b00023b0002ad00029500023b00023b000aad000a95001ad800023b00023b00023b0f8a8f0f827b00023b00023b4292ac3ed29400028200023b,0x23c00023c00023e00023d00023c00023c000a3e000a3d00023c00023c001a3e001a3d130a420f4a4200023c00023c41c2533e02533e025400023c,0x23d00023d0002d800023d00023d00023d000ab300029b00023d00023d001ab300129b130a730f4a7300023d00023d41aa7d3dea7d3e028200023d,0x23e00023e00023e0002d800023e00023e0002bc0002b300023e00023e0012bc0012b31302aa0f42aa00023e00023e41aa803dea8054828200023e,0x24300023f00023f000240000a4300023f00023f000a40001a4300023f00023f001a40004a4300023f00023f004a402e0a4e358a4d2e0a4d00023f,0x2c3000240000240000240000aa3000240000240000265001aa3000240000240001265004aa30002400002400042652e0a7c35825f2e025f000240,0x241000243000241000242000a49000241000241000244001a49000241000241001244004a49000241000241004244448a533582522e0251000241,0x2420002c3000242000242000aaa000242000242000273001aaa000242000242001273004aaa0002420002420042732e029335829e2e0284000242,0x2430002430002430002c30002b90002430002430002a30012b90002430002430012a30042b90002430002430042a3448a7c35826d2e026d000243,0x2440002a3000244000273000ace000244000244000244001aa700024400024400026c004aa700024400024400326c449a8035726b2df269000244,0x245000249000245000246000245000a49000245000a46044249000245000245044246044a49000245000245044a464a2a57448a57448a56000245,0x2460002ce000246000246000246000aaa00024600027b0442a7000246000246000278044aa700024600024600327844829444828b2df28a000246,0x247000247000249000248000247078a49000247078a48001a4b00024700024700024a004a4b00024700024700324a448a594c1a58448a58000247,0x2480002480002ce000248000248078aaa00024800028f001ab200024800024800028c004ab200024800024800328c4482ac35728b2df2a5000248,0x2490002490002490002ce0002490002b90002490002aa0012bb0002490002490002a70042bb0002490002490032a7448a7d448a6b448a69000249,0x24a00024a0002a700028c00024a078aa700024a078a8c001ad700024a00024a00024a0bcab200024a00024a0bc29a51a2a64c727744c27700024a,0x24b00024b00024b0002d700024b00024b0002bb0002b200024b0792bb00024b0792b20b82bb00024b00024b0b82b250ba6a4c3a6a448a6a00024b,0x3c25e00025e00024c00024c03ca5e000a5e00024c00024c03da5e001a5e00024c00024c040a5e004a5e00024c00024c04ca5e010a5e00024c00024c,0x28300024d00025e00024d000a6d000a5f00024d00024d001a6d001a5f00024d00024d004a6d004a5f00024d00024d010a6d010a5f00024d00024d,0x24e00024e16828300028303c27c00027c00024e00024e03d27c00127c00024e00024e04027c00427c00024e00024e04c27c01027c00024e00024e,0x28400024f00025f00024f000a8400024f000a5f00024f001a6e001a6000024f00024f004a6e004a6000024f00024f010a6e010a6000024f00024f,0x29e00025000025000025f168a9e000250168a5f000250001a6f001a61000250000250004a6f004a61000250000250010a6f010a61000250000250,0x25100028400026d00025103ca8400025103ca6d00025103e26900126900025100025104126900426900025100025104d269010269000251000251,0x25200029e00025200026d1a4a9e0002521a4a6d0002521a626b00126b0002520002521a926b00426b0002520002521b526b01026b000252000252,0x25300025300029e000284000a9300025300027c00025300128000127d00025300025300428000427d00025300025301028001027d000253000253,0x254000254168293000293000254000254168a93000a9303c28200028200025400025403f28200328200025400025404b28200f282000254000254,0x29f000255000255000260000a85000255000a61000255001a85000255001a61000255096a85096a61000255000255097a85097a61000255000255,0x25609626e00026e000256000a8a000256000269000256001a8a000256001269000256096a8a096269000256000256097a8a097269000256000256,0x25700029f00025700026e000a8b00025700026b000257001a8b00025700126b000257096a9409627d000257000257097a9409727d000257000257,0x25800028500026f000258000aa500025800025800026903ea8b00025816926b000258004a7700426a000258000258010a7701026a000258000258,0x259000259169285000285000aac00025900025900027d169aac00025916927d0002591feaa61fe26a0002590002591ffaa61ff26a000259000259,0x25a00025a0002a500028a00025a000a9400028000025a03da9400025a03d28000025a15827711027700025a00025a158a77110a7700025a00025a,0x25b00025b1a528b00028b00025b000aac00025b0002801a5aac00025b1a528000025b1aa27f00327f00025b00025b1b627f00f27f00025b00025b,0x25c00025c0002ac00029400025c00025c000aac000a943ef28200025c00028200025c3ef2ac3ef29400025c00025c3efaac3efa9400025c00025c,0x25d0002a600025d00027700025d16baa616ba7700025d0442a600025d00025d0442771afaa600025d1afa7700025d24927f1ef27f00025d00025d,0x32b00025e00025e00025e000af20002ea00025e00025e001af20012ea00025e00025e004af20042ea00025e00025e010af20102ea00025e00025e,0x32c00025f00025f00025f000b0100025f0002ea00025f001af30012eb00025f00025f004af30042eb00025f00025f010af30102eb00025f00025f,0x32d000260000260000260000b020002600002eb000260001b020002600012eb000260096b020962eb000260000260097b020972eb000260000260,0x32e000261000261000261000b120002610002610002eb169b120002611692eb000261004af40042ec000261000261010af40102ec000261000261,0x32f000262000262000262000b2f000262000262000262001af50002ed000262000262004af50032ed00026200026204b2fa00f2eb0002ea000262,0x330000263000263000263000b30000263000263000263001b030002630002ed00026307cb0307b2ed000263000263010af007b2eb0002eb000263,0x331000264000264000264000b31000264000264000264001b130002640002640002ed004af60032ee000264000264178af100c2ec1682eb000264,0x332000265000265000265000b32000265000265000265001b140002650002650002ee004b140002650002650032ee2e0aff3572eb2df2eb000265,0x333000266000266000266000b33000266000266000266001b330002660002660002660b43110782ed0002ed0002660c03110842ed00c2ed000266,0x334000267000267000267000b34000267000267000267001b3400026700026700026703c2fe0002ee0002670002ed1b02fe1742ee1742ed000267,0x335000268000268000268000b35000268000268000268001b35000268000268000268004af70002ef00026800026821c32a1e02ee1682ed0002ed,0x2690003020002f3000269000b3600026900026900026903eb0500026903e2fa000269004af80032f0000269000269010af800f2f0000269000269,0x26a0842f40002f400026a000b3700026a00026a00026a001b1500026a00026a0002f016cb1600026a16b2f100026a1f0b161ef2f100026a00026a,0x26b00031200026b0002f3000b3800026b00026b00026b1a6b1700026b1a62fa00026b004af90032f100026b00026b010af900f2f100026b00026b,0x26c00031400026c0002f6000b3900026c00026c00026c001b3900026c00026c00026c046b1a00026c00026c0452fe4a730f3542f11682f000026c,0x26d00032c00026d00026d03cb0100026d0002f200026d0012fa0012f300026d00026d0042fa0042f300026d00026d0102fa0102f300026d00026d,0x26e00032d00026e00026e000b0500026e0002f300026e001b0500026e0012f300026e09630d09630200026e00026e09730d09730200026e00026e,0x26f00032e00026f00026f000b1700026f00026f0002f3169b1700026f1692f300026f0042fb0042f400026f00026f0102fb0102f400026f00026f,0x27000032f00027000027003cb2f00027000027000027003caf50002f500027000027003faf50032f500027000027004baf300f2f30002f2000270,0x271000330000271000271000b3a000271000271000271001b070002710002f500027107c30e07b3030002710002710102f807b3020002f3000271,0x272000331000272000272000b3b000272000272000272001b180002720002720002f50042fc0032f600027200027204a2f900c2f41682f3000272,0x273000332000273000273000b3c000273000273000273001b190002730002730002f6004b190002730002730032f62e030b3573122df302000273,0x274000333000274000274000b3d000274000274000274001b3d0002740002740002740b630e0783030002f50002740c230e08430300c2f5000274,0x275000334000275000275000b3e000275000275000275001b3e00027500027500027503e2fc0002f60002750002f51b22fc1742f61742f5000275,0x276000335000276000276000b3f000276000276000276001b3f0002760002760002760042fd0002f700027600027621e3251e03141682f50002f5,0x277000337000277000277000277000b060002fb0002770443150002770002770002f8044b04000277044af900027710330f1ef316000277000277,0x278000339000278000278000278000b190002780002fc044339000278000278000278044b190002780002780442fc3aa3163543161682f8000278,0x27900033a000279000279000279000b3a00027900027903db0300027903daf500027907b31107b30e000279000279049af007b30d0002fa000279,0x27a00033b00027a00027a00027a000b3b00027a00027a03db1300027a00027a03daf50032fe0032fc00027a00027a049af100c2fb1682fa00027a,0x27b00033c00027b00027b00027b000b3c00027b00027b001b1a00027b00027b0002fc004b1a00027b00027b0032fc2df3103573232df30d00027b,0x27c00027c168301000301000b4000027c00027c00027c0013000002ff00027c00027c0043000032ff00027c00027c01030000f2ff00027c00027c,0x27d00027d000312000302000b4100027d00027d00027d001b0b00027d0002ff00027d091b040902f100027d00027d094b040932f100027d00027d,0x27e00027e000313000303000b4200027e00027e00027e001b4200027e00027e00027e0fab0a0f92fe00027e00027e0b630f0782f10002ff00027e,0x27f00027f00031600030400027f084b1600027f084b04001b4300027f00027f00027f332b1e00027f33230f00027f3f5b1e3f530f00027f00027f,0x280000280000317000305000280000b4100028000028003db0b00028000030000028009230f090b0400028000028009530f093b04000280000280,0x281000281000318000307000281000b4200028100028103db42000281000281000281135b0a0f930a0002810002810b5b04078b04000300000281,0x28200028216830b00030b000282000282168b0b000b0b001b440002820002820002823edb213ed3100002820002823eeb213ee310000282000282,0x28300028300032b00028303c30100030100028300028303d30100130100028300028304030100430100028300028304c301010301000283000283,0x28400028400032c00028400030c000284000301000284001305001302000284000284004305004302000284000284010305010302000284000284,0x28500028500032e000285000b1c0002850002850003021693230002851693120002850043060912f40002850002850103060942f4000285000285,0x28600028600032f000286000b4500028600028600028600130700030300028600028600430700330300028600028604b30500f302000301000286,0x287000287000331000287000b46000287000287000287001b1d00028700028700030300430807b2f60002870002871783160782f4168312000287,0x288000288000334000288000b47000288000288000288001b4700028800028800028803c30a0782f60002880003031b031a174314174313000288,0x289000289000335000289000b48000289000289000289001b480002890002890002890043090782f700028900028921e3271e02f6168313000303,0x28a00028a00033600028a00028a00030d00030500028a03d30d00028a03d30500028a0d82f80902f800028a00028a0db2f80932f800028a00028a,0x28b00028b00033800028b00028b000b1c00028b0003051a532300028b1a531700028b1aa31600330400028b00028b1b631600f30400028b00028b,0x28c00028c00033900028c00028c078b1900028c000308001b4900028c00028c00028c043b1f00028c00028c04230a3a8b1e35430416831500028c,0x28d00028d00033a00028d00028d07bb3a00028d00028d03d30e00028d00030700028d0f530e07bb0700028d00028d0b52f807bb0500030500028d,0x28e00028e00033b00028e00028e000b4600028e00028e03db1d00028e00028e00030700330a00330800028e00028e04930400c30616831700028e,0x28f00028f00033c00028f00028f078b3c00028f00028f001b1f00028f00028f000308004b1f00028f00028f0033082df321357b1c2df31c00028f,0x29000029000033d000290000290078b3d0002900002900b5b3d0002900002900002900b5b07078b070003070002900c1b07084b0700c307000290,0x29100029100033e000291000291000b4700029100029103db4700029100029100029103d3080003080002910003071b1319174319174318000291,0x29200029200033f000292000292000b4800029200029203db4800029200029200029203d30900030900029200029221db191e0b19168318000307,0x293000293000340000293000293000293000b1b00030c03c30b00030b00029300029303f30b00330b00029300029304b30b00f30b000293000293,0x294000294000341000294000294000294000b1c00030d00131000029400030b0002942783160902f9000294000294278b160932f9000294000294,0x295000295000342000295000295000295000b1d00030e001b4a0002950002950002950f8b080f82fc00029500029529c3160782f900030b000295,0x296000296000345000296000296000296000b4500029603c30e00030e00029600029603f30e00330e00029600029604b30d00f30d00030c000296,0x297000297000346000297000297000297000b46000297001b2200029700029700030e07cb0a07b2fc00029700029704830f0782fb168323000297,0x298000298000347000298000298000298000b47000298001b4b0002980002980002980b5b0a0782fc00029800030e1b0327174325174324000298,0x299000299000348000299000299000299000b48000299001b4c0002990002990002990f8b090782fd00029900029921db1a1e02fc16832400030e,0x29a00029a00034900029a00029a00029a000b4900029a00029a079b1a00029a079b0a0b8b1a00029a00029a0b8b0a39c30f35430f16832600029a,0x29b00029b00034a00029b00029b00029b000b4a00029b00029b00029b001b22000311130af60f4af600029b00029b298af125caf100031000029b,0x29c00029c00034b00029c00029c00029c000b4b00029c00029c00029c001b4b00029c0b42fe0782fe00029c0003111b032a17432a17432900029c,0x29d00029d00034c00029d00029d00029d000b4c00029d00029d00029d001b4c00029d130af70f4af700029d00029d21c2fe1e02fe168329000311,0x29e00029e00029e00032c00031b00029e16830100029e00131700131200029e00029e00431700431200029e00029e01031701031200029e00029e,0x29f00029f00029f00032d00031c00029f00031200029f00131c00029f00131200029f09631c09631200029f00029f09731c09731200029f00029f,0x2a00002a00002a000032f000b4d0002a00002a00002a00013180003130002a00002a00043180033130002a00002a004b31700f3121683010002a0,0x2a10002a10002a1000330000b4e0002a10002a10002a100131d0002a10003130002a107c31d07b3130002a10002a101031507b3120003120002a1,0x2a20002a20002a2000331000b4f0002a20002a20002a20013240002a20002a20003130043190033140002a20002a21783042eb2f41683020002a2,0x2a30002a30002a3000332000b500002a30002a30002a30013250002a30002a30003140043250002a30002a30033142e0b003572f32df2f30002a3,0x2a40002a40002a4000333000b510002a40002a40002a4001b510002a40002a40002a40b43220783130003130002a40c032208431300c3130002a4,0x2a50002a50002a50003360002a500031c0003170002a503d31c0002a503d3170002a50423150033150002a50002a504e31500f3150002a50002a5,0x2a60002a60002a60003370002a61ef30616b3060002a60013260002a60002a600031504331e0002a616b3040002a610331e1ef3040002a60002a6,0x2a70002a70002a70003390002a70003250002a7000319001b520002a70002a70002a70433270002a70002a704231a49d3043542f92dc2f80002a7,0x2a80002a80002a800033a0002a8000b4e0002a80002a803d31d0002a80003180002a807b32207b31d0002a80002a804931507b31c0003170002a8,0x2a90002a90002a900033b0002a9000b4f0002a90002a903d3240002a90002a900031800331a0033190002a90002a90493161773061683050002a9,0x2aa0002aa0002aa00033c0002aa000b500002aa0002aa0013270002aa0002aa0003190043270002aa0002aa00331944930b357b172dfb050002aa,0x2ab0002ab0002ab00033d0002ab000b510002ab0002ab03db510002ab0002ab0002ab0b531d07831d0003180002ab0c131d08431d00c3180002ab,0x2ac0002ac0002ac0003410002ac0002ac00032300031c0013210002ac16830b0002ac09131e0903160002ac0002ac09431e0933160002ac0002ac,0x2ad0002ad0002ad0003420002ad0002ad00032400031d001b530002ad0002ad0002ad0f731f0f631a0002ad0002ad0b531e07831616830b0002ad,0x2ae0002ae0002ae0003450002ae0002ae000b4d0002ae03c31d00031d0002ae0002ae03f31d00331d0002ae0002ae04b31c00f31c00031b0002ae,0x2af0002af0002af0003460002af0002af000b4f0002af0013280002af0002af00031d00331f07b3190002af0002af04831e1e3306168b1c0002af,0x2b00002b00002b00003470002b00002b0174b470002b0001b540002b00002b00002b003c31f0783190002b000031d1b0b1f2dcb19174b1d0002b0,0x2b10002b10002b10003480002b10002b1168b480002b1001b550002b10002b10002b10033201e03090002b10002b121db1f1e0308168b1d00031d,0x2b20002b20002b20003490002b20002b2000b520002b20002b20793270002b200031f0b83270002b20002b203f31f4913164493164493150002b2,0x2b30002b30002b300034a0002b30002b3000b530002b30002b30002b30013280003221303190f43190002b30002b329830425c3040003210002b3,0x2b40002b40002b400034b0002b40002b4000b540002b40002b40002b4001b540002b40b431a07831a0002b400032231a3272de3271763280002b4,0x2b50002b50002b500034c0002b50002b5000b550002b50002b50002b5001b550002b529830925c3090002b50002b521c30a1e030a16a328000322,0x2b60002b60002b600034d0002b60002b60002b6000b4d03c3240003240002b60002b603f3240033240002b60002b604b32300f32316830c0002b6,0x2b70002b70002b700034e0002b70002b70002b7000b4e0003280002b70003240002b707b32807b3240002b70002b700f32607b3230003230002b7,0x2b80002b80002b800034f0002b80002b80002b8000b4f0003290002b80002b80003240033270033250002b80002b817730f2eb2fb16830d0002b8,0x2b90002b90002b90003500002b90002b90002b9000b5000032a0002b90002b900032500332a0002b90002b9003325448aff3572fa2df2fa0002b9,0x2ba0002ba0002ba0003510002ba0002ba0002ba000b51001b560002ba0002ba0002ba0b43280783240003240002ba0c032808432400c3240002ba,0x2bb0002bb0002bb0003520002bb0002bb0002bb000b520002bb00032a0002bb00032703f32a0002bb0002bb03f327490af1448af1448af00002bb,0x2bc0002bc0002bc0003530002bc0002bc0002bc000b530002bc0002bc00032900032812f3270f33270002bc0002bc29730f25b30f1683100002bc,0x2bd0002bd0002bd0003560002bd0002bd0002bd000b560002bd0002bd0002bd001b560b43290783290003290002bd0c032908432900c3290002bd,0x2be0002be0002be0002be03c32f00032f0002be0002be03d32f00132f0002be0002be04032f00432f0002be0002be04c32c01032c00032b0002be,0x2bf0002bf0002bf0002bf0003450002bf00032f0002bf00133a0013300002bf0002bf00433a0043300002bf0002bf01033600f32d00032c0002bf,0x2c00002c00002c00002c000034d0002c00002c000032f00133b0013310002c00002c000433b0043310002c00002c004b33800f32e16832c0002c0,0x2c10002c10002c10002c100034e0002c10002c10003300013460002c10013310002c107c34607c3310002c10002c101033707b32e00032e0002c1,0x2c20002c20002c20002c200034f0002c20002c200033100134f0002c20002c200133100433c0043320002c20002c22ef3412ef32e16832d0002c2,0x2c30002c30002c30002c30003500002c30002c30003320013500002c30002c30013320043500002c30002c30043322e034035832c2e032c0002c3,0x2c40002c40002c40002c40003570002c40002c40002c400133d0003330002c40002c403f33a00333000032f0002c404b33a00f33000c32f0002c4,0x2c50002c50002c50002c50003580002c50002c50002c500133e0003340002c50002c503f33b0033310002c500032f1b333b17733117432f0002c5,0x2c60002c60002c60002c60003590002c60002c60002c600133f0003350002c60002c600433f0033350002c60002c621c3501e033216832f00032f,0x2c70002c70002c70002c700035a0002c70002c70002c70013470002c70003340002c707c34207b3310002c70003301783391743321743310002c7,0x2c80002c80002c80002c800035b0002c80002c80002c80013480002c80003350002c807c34807b3350002c80002c821c3521e3331168331000330,0x2c90002c90002c90002c900035c0002c90002c90002c90013510002c90002c90003330b434a0783310003310002c90c034a08433100c3310002c9,0x2ca0002ca0002ca0002ca00035d0002ca0002ca0002ca00135d0002ca0002ca0002ca0b434c0783350003350002ca0c034b08433400c334000333,0x2cb0002cb0002cb0002cb0002cb07b33a00033a0002cb0ba33a0002cb03d33a0002cb13333a0f433a0002cb0002cb0ba33607b3360003360002cb,0x2cc0002cc0002cc0002cc0002cc00034e0002cc00033a03d3460002cc03d33b0002cc07c34a07b3420002cc0002cc04933707b3410003380002cc,0x2cd0002cd0002cd0002cd0002cd00034f0002cd00033b03d34f0002cd0002cd03d33b0423390033390002cd0002cd1b63371773371683360002cd,0x2ce0002ce0002ce0002ce0002ce0003500002ce00033c0013520002ce0002ce0003390043520002ce0002ce0033394483413573382df3360002ce,0x2cf0002cf0002cf0002cf0002cf00035a0002cf0002cf03d3470002cf00033e0002cf07b34a07b3460002cf00033a1b133917433c17433b0002cf,0x2d00002d00002d00002d00002d000035b0002d00002d003d3480002d000033f0002d007b34c07b3480002d00002d021d3391e334f16833b00033a,0x2d10002d10002d10002d10002d100035c0002d10002d103d3510002d10002d100033d0b534207834600033b0002d10c134208434600c33b0002d1,0x2d20002d20002d20002d20002d200035d0002d20002d203d35d0002d20002d20002d20b534807834800033f0002d20c134708434700c33e00033d,0x2d30002d30002d30002d30002d30002d300034d00034503c3420003420002d30002d303f3420033420002d30002d304b34100f3410003400002d3,0x2d40002d40002d40002d40002d40002d400034f0003460013530002d40002d400034207c34907b3390002d40002d40483431e33371683410002d4,0x2d50002d50002d50002d50002d50002d517434700034700135e0002d50002d50002d50b53490783390002d50003423193492dc3391743420002d5,0x2d60002d60002d60002d60002d60002d616834800034800135f0002d60002d60002d63c73553c634c0002d60002d64023533c634a168342000342,0x2d70002d70002d70002d70002d70002d70003520003490002d70793520002d70793490b83520002d70002d70b834950b3374c33374483370002d7,0x2d80002d80002d80002d80002d80002d800035300034a0002d80002d800135300134a13033c0f433c0002d80002d841a3413de3410003440002d8,0x2d90002d90002d90002d90002d90002d90003570002d90b433d07833d0002d90002d90b433a07833a0003450002d90c033a08433a00c3450002d9,0x2da0002da0002da0002da0002da0002da0003580002da03c3470003470002da0002da03f3460033460002da0003451b334f17734f17434d0002da,0x2db0002db0002db0002db0002db0002db0003590002db03c3480003480002db0002db03f3480033480002db0002db21c33c1e033c16834d000345,0x2dc0002dc0002dc0002dc0002dc0002dc00035a0002dc00034b0002dc0003470002dc0f434207b33b0002dc07b33a17735217435017434f0002dc,0x2dd0002dd0002dd0002dd0002dd0002dd00035e0002dd0002dd0002dd00135400034b1303390f43390002dd00034a3183522dc3521743530002dd,0x2de0002de0002de0002de0002de0002de0002de00035703c3510003510002de0002de03f34e00334e00034d0002de04b34e00f34e00c34d0002de,0x2df0002df0002df0002df0002df0002df0002df00035a0003540002df1743470002df07b35307b34f0002df00034e1773492dc33c1743460002df,0x2e00002e00002e00002e00002e00002e00002e000035b0003550002e01683480002e007b3551e33480002e00002e021c3491e334616834600034e,0x2e10002e10002e10002e10002e10002e10002e100035c0003560002e10002e10003510b435307834f00034f0002e10c035308434f00c34f0002e1,0x2e20002e20002e20002e20002e20002e20002e200035d0013600002e20002e20002e20b43551e03481683480002e20c03541e0347168347000351,0x2e30002e30002e30002e30002e30002e30002e30003600002e30002e30002e300136021c34c1e034c16834c0002e321c34b1e034b16834b000356,0x2e40002e40002e40002e40002e40002e40002e40002e40b43570783570003570002e40b735707b3570033570002e40c335708735700f3570002e4,0x2e50002e50002e50002e50002e50002e50002e50002e503c35c00035c0002e500035703f35a00335a0033580002e504b35a00f35a00f3580002e5,0x2e60002e60002e60002e60002e60002e60002e60002e603c35d00035d0002e60002e603f35b00335b0003590002e60c035a08435a00c358000357,0x2e70002e70002e70002e70002e70002e70002e70002e700035e0002e717435a00035a07b35e1f835a0002e707b35a2df35e36335a2df35a0002e7,0x2e80002e80002e80002e80002e80002e80002e80002e80003600002e80002e800035d0b435f1e035b16835b0002e80c035e1e035a16835a00035c,0x2e90002e90002e90002e90002e90002e90002e90002e90003610002e90002e90002e921c3601e035d16835d00035d2283601ec35d17435d00c35d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def rd (n r : Nat) := ((rlist[r]!) >>> (3*n)) % 8
def cd (n c : Nat) := ((clist[c]!) >>> (2*n)) % 4
def source (h r c : Nat) := 4*rd (h/4) r + cd (h%4) c
def reflect (m r c : Nat) := (List.range 20).foldl (fun z h => if m.testBit (source h r c) then z ||| (1 <<< h) else z) 0
def mov (i h : Nat) := ((moves[i]!) >>> (24*h)) % (2^24)
def dest (v : Nat) := v % 2048
def rid (v : Nat) := (v / 2048) % 120
def cid (v : Nat) := v / (2048*120)
abbrev Pos := Fin 5 × Fin 4
def Ident (s t : Finset Pos) (r : Equiv.Perm (Fin 5)) (c : Equiv.Perm (Fin 4)) :=
  ∀ p h, (p,h) ∈ s ↔ (r p,c h) ∈ t
theorem identCard {s t : Finset Pos} {r : Equiv.Perm (Fin 5)} {c : Equiv.Perm (Fin 4)}
    (h : Ident s t r c) : s.card=t.card := by
  classical
  let e : Pos ≃ Pos := r.prodCongr c
  have eq : s.map e.toEmbedding = t := by
    ext v
    rcases v with ⟨p,l⟩
    constructor
    · intro m
      obtain ⟨⟨u,v⟩,uv,hv⟩ := Finset.mem_map.mp m
      change (r u,c v)=(p,l) at hv
      exact hv ▸ (h u v).mp uv
    · intro m
      have hit : (r (r.symm p),c (c.symm l)) ∈ t := by simpa using m
      exact Finset.mem_map.mpr ⟨(r.symm p,c.symm l),(h _ _).mpr hit,by simp [e]⟩
  rw [←eq,Finset.card_map]

theorem inductiveCoverage {I : Type} (bank : I → Finset Pos) (initial : I)
    (start : bank initial=∅) (k : Nat)
    (next : ∀ i, (bank i).card<k → ∀ u, ∃ j r c, Ident (bank j) (insert u (bank i)) r c)
    (s : Finset Pos) (small : s.card≤k) : ∃ i r c, Ident (bank i) s r c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨initial,Equiv.refl _,Equiv.refl _,by simp [Ident,start]⟩
  | @insert x t hx ih =>
    have v := Finset.card_insert_of_notMem hx
    have fewer : t.card < k := by omega
    obtain ⟨i,r,c,h⟩ := ih (by omega)
    let u : Pos := (r.symm x.1,c.symm x.2)
    obtain ⟨j,r',c',g⟩ := next i (by rw [identCard h]; exact fewer) u
    refine ⟨j,r'.trans r,c'.trans c,?_⟩
    intro p l
    rw [g p l]
    simp only [Finset.mem_insert,Equiv.trans_apply]
    have home : (r (r' p),c (c' l))=x ↔ (r' p,c' l)=u := by
      rcases x with ⟨a,b⟩
      simp [u,Prod.ext_iff,Equiv.eq_symm_apply]
    rw [home,h]

def invR : Array Nat := #[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23,24,25,26,28,27,29,48,49,72,96,73,97,50,52,74,98,76,100,51,53,75,99,77,101,30,31,36,42,37,43,54,55,78,102,79,103,60,66,84,108,90,114,61,67,85,109,91,115,32,34,38,44,40,46,56,58,80,104,82,106,62,68,86,110,92,116,64,70,88,112,94,118,33,35,39,45,41,47,57,59,81,105,83,107,63,69,87,111,93,117,65,71,89,113,95,119]
def fR (r : Fin 120) (p : Fin 5) : Fin 5 := ⟨(rd p.val r.val)%5,Nat.mod_lt _ (by decide)⟩
def oppositeR (r : Fin 120) : Fin 120 := ⟨(invR[r.val]!)%120,Nat.mod_lt _ (by decide)⟩
theorem checksR : ∀ (r : Fin 120) (p : Fin 5), fR (oppositeR r) (fR r p)=p ∧ fR r (fR (oppositeR r) p)=p := by decide +kernel
def permR (r : Fin 120) : Equiv.Perm (Fin 5) :=
  ⟨fR r, fR (oppositeR r),fun p => (checksR r p).1,fun p => (checksR r p).2⟩

def invC : Array Nat := #[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23]
def fC (r : Fin 24) (p : Fin 4) : Fin 4 := ⟨(cd p.val r.val)%4,Nat.mod_lt _ (by decide)⟩
def oppositeC (r : Fin 24) : Fin 24 := ⟨(invC[r.val]!)%24,Nat.mod_lt _ (by decide)⟩
theorem checksC : ∀ (r : Fin 24) (p : Fin 4), fC (oppositeC r) (fC r p)=p ∧ fC r (fC (oppositeC r) p)=p := by decide +kernel
def permC (r : Fin 24) : Equiv.Perm (Fin 4) :=
  ⟨fC r, fC (oppositeC r),fun p => (checksC r p).1,fun p => (checksC r p).2⟩

abbrev Idx := Fin 866
def code (p : Pos) := 4*p.1.val+p.2.val
def has (i : Nat) (x : Pos) := (support[i]!).testBit (code x)
def sites (i : Idx) : Finset Pos := Finset.univ.filter fun x => has i.val x
def word (i : Nat) (h : Pos) := mov i (code h)
def target (n : Nat) : Idx := ⟨(dest n)%866,Nat.mod_lt _ (by decide)⟩
def re (n : Nat) : Fin 120 := ⟨(rid n)%120,Nat.mod_lt _ (by decide)⟩
def ce (n : Nat) : Fin 24 := ⟨(cid n)%24,Nat.mod_lt _ (by decide)⟩
def goodCell (i : Nat) (h : Pos) := let n := word i h
  (List.finRange 5).all fun x => (List.finRange 4).all fun y =>
    let z := (fR (re n) x,fC (ce n) y)
    has (target n).val (x,y) == (decide (z=h) || has i z)
theorem insertWitness (i : Idx) (h : Pos) (good : goodCell i.val h = true) :
    ∃ j r c, Ident (sites j) (insert h (sites i)) r c := by
  let n := word i.val h
  refine ⟨target n,permR (re n),permC (ce n),?_⟩
  intro x y
  have q : has (target n).val (x,y) = (decide ((fR (re n) x,fC (ce n) y)=h) || has i.val (fR (re n) x,fC (ce n) y)) := by
    simp [goodCell,n] at good ⊢
    exact good x y
  change (x,y) ∈ sites (target n) ↔ (fR (re n) x,fC (ce n) y) ∈ insert h (sites i)
  simp [sites,q]
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem blk0 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (0*8+u.val)) h = true := by decide +kernel
theorem blk1 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (1*8+u.val)) h = true := by decide +kernel
theorem blk2 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (2*8+u.val)) h = true := by decide +kernel
theorem blk3 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (3*8+u.val)) h = true := by decide +kernel
theorem blk4 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (4*8+u.val)) h = true := by decide +kernel
theorem blk5 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (5*8+u.val)) h = true := by decide +kernel
theorem blk6 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (6*8+u.val)) h = true := by decide +kernel
theorem blk7 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (7*8+u.val)) h = true := by decide +kernel
theorem blk8 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (8*8+u.val)) h = true := by decide +kernel
theorem blk9 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (9*8+u.val)) h = true := by decide +kernel
theorem blk10 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (10*8+u.val)) h = true := by decide +kernel
theorem blk11 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (11*8+u.val)) h = true := by decide +kernel
theorem blk12 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (12*8+u.val)) h = true := by decide +kernel
theorem blk13 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (13*8+u.val)) h = true := by decide +kernel
theorem blk14 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (14*8+u.val)) h = true := by decide +kernel
theorem blk15 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (15*8+u.val)) h = true := by decide +kernel
theorem blk16 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (16*8+u.val)) h = true := by decide +kernel
theorem blk17 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (17*8+u.val)) h = true := by decide +kernel
theorem blk18 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (18*8+u.val)) h = true := by decide +kernel
theorem blk19 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (19*8+u.val)) h = true := by decide +kernel
theorem blk20 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (20*8+u.val)) h = true := by decide +kernel
theorem blk21 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (21*8+u.val)) h = true := by decide +kernel
theorem blk22 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (22*8+u.val)) h = true := by decide +kernel
theorem blk23 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (23*8+u.val)) h = true := by decide +kernel
theorem blk24 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (24*8+u.val)) h = true := by decide +kernel
theorem blk25 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (25*8+u.val)) h = true := by decide +kernel
theorem blk26 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (26*8+u.val)) h = true := by decide +kernel
theorem blk27 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (27*8+u.val)) h = true := by decide +kernel
theorem blk28 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (28*8+u.val)) h = true := by decide +kernel
theorem blk29 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (29*8+u.val)) h = true := by decide +kernel
theorem blk30 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (30*8+u.val)) h = true := by decide +kernel
theorem blk31 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (31*8+u.val)) h = true := by decide +kernel
theorem blk32 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (32*8+u.val)) h = true := by decide +kernel
theorem blk33 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (33*8+u.val)) h = true := by decide +kernel
theorem blk34 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (34*8+u.val)) h = true := by decide +kernel
theorem blk35 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (35*8+u.val)) h = true := by decide +kernel
theorem blk36 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (36*8+u.val)) h = true := by decide +kernel
theorem blk37 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (37*8+u.val)) h = true := by decide +kernel
theorem blk38 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (38*8+u.val)) h = true := by decide +kernel
theorem blk39 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (39*8+u.val)) h = true := by decide +kernel
theorem blk40 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (40*8+u.val)) h = true := by decide +kernel
theorem blk41 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (41*8+u.val)) h = true := by decide +kernel
theorem blk42 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (42*8+u.val)) h = true := by decide +kernel
theorem blk43 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (43*8+u.val)) h = true := by decide +kernel
theorem blk44 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (44*8+u.val)) h = true := by decide +kernel
theorem blk45 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (45*8+u.val)) h = true := by decide +kernel
theorem blk46 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (46*8+u.val)) h = true := by decide +kernel
theorem blk47 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (47*8+u.val)) h = true := by decide +kernel
theorem blk48 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (48*8+u.val)) h = true := by decide +kernel
theorem blk49 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (49*8+u.val)) h = true := by decide +kernel
theorem blk50 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (50*8+u.val)) h = true := by decide +kernel
theorem blk51 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (51*8+u.val)) h = true := by decide +kernel
theorem blk52 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (52*8+u.val)) h = true := by decide +kernel
theorem blk53 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (53*8+u.val)) h = true := by decide +kernel
theorem blk54 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (54*8+u.val)) h = true := by decide +kernel
theorem blk55 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (55*8+u.val)) h = true := by decide +kernel
theorem blk56 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (56*8+u.val)) h = true := by decide +kernel
theorem blk57 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (57*8+u.val)) h = true := by decide +kernel
theorem blk58 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (58*8+u.val)) h = true := by decide +kernel
theorem blk59 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (59*8+u.val)) h = true := by decide +kernel
theorem blk60 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (60*8+u.val)) h = true := by decide +kernel
theorem blk61 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (61*8+u.val)) h = true := by decide +kernel
theorem blk62 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (62*8+u.val)) h = true := by decide +kernel
theorem blk63 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (63*8+u.val)) h = true := by decide +kernel
theorem blk64 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (64*8+u.val)) h = true := by decide +kernel
theorem blk65 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (65*8+u.val)) h = true := by decide +kernel
theorem blk66 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (66*8+u.val)) h = true := by decide +kernel
theorem blk67 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (67*8+u.val)) h = true := by decide +kernel
theorem blk68 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (68*8+u.val)) h = true := by decide +kernel
theorem blk69 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (69*8+u.val)) h = true := by decide +kernel
theorem blk70 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (70*8+u.val)) h = true := by decide +kernel
theorem blk71 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (71*8+u.val)) h = true := by decide +kernel
theorem blk72 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (72*8+u.val)) h = true := by decide +kernel
theorem blk73 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (73*8+u.val)) h = true := by decide +kernel
theorem blk74 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (74*8+u.val)) h = true := by decide +kernel
theorem blk75 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (75*8+u.val)) h = true := by decide +kernel
theorem blk76 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (76*8+u.val)) h = true := by decide +kernel
theorem blk77 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (77*8+u.val)) h = true := by decide +kernel
theorem blk78 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (78*8+u.val)) h = true := by decide +kernel
theorem blk79 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (79*8+u.val)) h = true := by decide +kernel
theorem blk80 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (80*8+u.val)) h = true := by decide +kernel
theorem blk81 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (81*8+u.val)) h = true := by decide +kernel
theorem blk82 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (82*8+u.val)) h = true := by decide +kernel
theorem blk83 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (83*8+u.val)) h = true := by decide +kernel
theorem blk84 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (84*8+u.val)) h = true := by decide +kernel
theorem blk85 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (85*8+u.val)) h = true := by decide +kernel
theorem blk86 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (86*8+u.val)) h = true := by decide +kernel
theorem blk87 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (87*8+u.val)) h = true := by decide +kernel
theorem blk88 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (88*8+u.val)) h = true := by decide +kernel
theorem blk89 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (89*8+u.val)) h = true := by decide +kernel
theorem blk90 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (90*8+u.val)) h = true := by decide +kernel
theorem blk91 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (91*8+u.val)) h = true := by decide +kernel
theorem blk92 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (92*8+u.val)) h = true := by decide +kernel
theorem blk93 : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (93*8+u.val)) h = true := by decide +kernel
theorem allPages (q : Fin 94) : ∀ (u : Fin 8) (h : Pos), goodCell (min 745 (q.val*8+u.val)) h = true := by
  fin_cases q
  · exact blk0
  · exact blk1
  · exact blk2
  · exact blk3
  · exact blk4
  · exact blk5
  · exact blk6
  · exact blk7
  · exact blk8
  · exact blk9
  · exact blk10
  · exact blk11
  · exact blk12
  · exact blk13
  · exact blk14
  · exact blk15
  · exact blk16
  · exact blk17
  · exact blk18
  · exact blk19
  · exact blk20
  · exact blk21
  · exact blk22
  · exact blk23
  · exact blk24
  · exact blk25
  · exact blk26
  · exact blk27
  · exact blk28
  · exact blk29
  · exact blk30
  · exact blk31
  · exact blk32
  · exact blk33
  · exact blk34
  · exact blk35
  · exact blk36
  · exact blk37
  · exact blk38
  · exact blk39
  · exact blk40
  · exact blk41
  · exact blk42
  · exact blk43
  · exact blk44
  · exact blk45
  · exact blk46
  · exact blk47
  · exact blk48
  · exact blk49
  · exact blk50
  · exact blk51
  · exact blk52
  · exact blk53
  · exact blk54
  · exact blk55
  · exact blk56
  · exact blk57
  · exact blk58
  · exact blk59
  · exact blk60
  · exact blk61
  · exact blk62
  · exact blk63
  · exact blk64
  · exact blk65
  · exact blk66
  · exact blk67
  · exact blk68
  · exact blk69
  · exact blk70
  · exact blk71
  · exact blk72
  · exact blk73
  · exact blk74
  · exact blk75
  · exact blk76
  · exact blk77
  · exact blk78
  · exact blk79
  · exact blk80
  · exact blk81
  · exact blk82
  · exact blk83
  · exact blk84
  · exact blk85
  · exact blk86
  · exact blk87
  · exact blk88
  · exact blk89
  · exact blk90
  · exact blk91
  · exact blk92
  · exact blk93

theorem allGood (i : Idx) (small : i.val<746) (h : Pos) : goodCell i.val h=true := by
  let q : Fin 94 := ⟨i.val/8,by omega⟩
  let u : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  have v := allPages q u h
  have e : min 745 (q.val*8+u.val)=i.val := by dsimp [q,u]; omega
  rwa [e] at v
theorem cutoff : ∀ i : Idx, i.val<746 ∨ (sites i).card=12 := by decide +kernel
theorem complete (s : Finset Pos) (small : s.card≤12) :
    ∃ i r c, Ident (sites i) s r c := by
  apply inductiveCoverage sites 0 (by decide +kernel) 12 _ s small
  intro i h u
  have size := cutoff i
  exact insertWitness i u (allGood i (by omega) u)
end PHP54Orbit
namespace PEqualNP.Outside.L_meta_9246.TenFloor
open Indexed NineBoard NineAssembly SupportTickets Prices TenTariff.BitWeight PHP54Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 20000
structure Bill where
  support : Nat
  first : Nat
  second : Nat
  prices : Nat
deriving Inhabited
def capacity (b : Bill) (h : Nat) := (b.prices >>> (6*h)) % 64
def bills : Array Bill := #[
⟨0x10000,0xffff7dff7effbefffdf7ffdfdfefdfff7eff7f7ffdf7ffefbfefdff7dfff,0x0,0x9000000000000000000000000⟩,
⟨0x30000,0xfffe79fe7cff3cfff9e7ff9f9fcf9ffe7cfe7e7ff9e7ffcf3fcf9fe79fff,0x0,0x249000000000000000000000000⟩,
⟨0x70000,0xfffc71fc78fe38fff1c7ff1f1f8f1ffc78fc7c7ff1c7ff8e3f8f1fc71fff,0x0,0x9249000000000000000000000000⟩,
⟨0xf0000,0xfff861f870fc30ffe187fe1e1f0e1ff870f8787fe187ff0c3f0e1f861fff,0x0,0x249249000000000000000000000000⟩,
⟨0x11000,0xffff7cff7ebf9ebffdf3ffdfdbe7dbff7ebf7f6ffd76ffe7afe7dbf5dbff,0x0,0x9000009000000000000000000⟩,
⟨0x21000,0xfffe7afe7dbf5dbff9ebff9fbbd7bbfe7dbe7eeffb6effd76fd7bbedbbff,0x0,0x240000009000000000000000000⟩,
⟨0x31000,0xfffe78fe7cbf1cbff9e3ff9f9bc79bfe7cbe7e6ff966ffc72fc79be59bff,0x0,0x249000009000000000000000000⟩,
⟨0x61000,0xfffc72fc79be59bff1cbff1f3b973bfc79bc7ceff34eff966f973bcd3bff,0x0,0x9240000009000000000000000000⟩,
⟨0x71000,0xfffc70fc78be18bff1c3ff1f1b871bfc78bc7c6ff146ff862f871bc51bff,0x0,0x9249000009000000000000000000⟩,
⟨0xe1000,0xfff862f871bc51bfe18bfe1e3b163bf871b878efe30eff146f163b8c3bff,0x0,0x249240000005000000000000000000⟩,
⟨0xf1000,0xfff860f870bc10bfe183fe1e1b061bf870b8786fe106ff042f061b841bff,0x0,0x249249000005000000000000000000⟩,
⟨0x33000,0xfff678f67c3f1c3fd9e3fd9f93c793f67c367e4ff864ffc70fc793e193ff,0x0,0x249000249000000000000000000⟩,
⟨0x53000,0xfff570f57a3e1a3fd5c3fd5f538753f57a357d4ff454ff868f8753d153ff,0x0,0x9009000249000000000000000000⟩,
⟨0x73000,0xfff470f4783e183fd1c3fd1f138713f478347c4ff044ff860f8713c113ff,0x0,0x9249000249000000000000000000⟩,
⟨0xc3000,0xfff162f1733c533fc58bfc5e731673f1733179cfe61cff14cf16739873ff,0x0,0x249000000249000000000000000000⟩,
⟨0xd3000,0xfff160f1723c123fc583fc5e530653f17231794fe414ff048f06539053ff,0x0,0x249009000149000000000000000000⟩,
⟨0xf3000,0xfff060f0703c103fc183fc1e130613f07030784fe004ff040f06138013ff,0x0,0x249249000145000000000000000000⟩,
⟨0x77000,0xffe450e4783a183f9143f91f028703e478247c0ff040fe860e8703c103ff,0x0,0x9249009249000000000000000000⟩,
⟨0xb7000,0xffe248e27039103f8923f89e824683e270227a0fe020fe440e46838083ff,0x0,0x140249005249000000000000000000⟩,
⟨0xf7000,0xffe040e07038103f8103f81e020603e07020780fe000fe040e06038003ff,0x0,0x149249005145000000000000000000⟩,
⟨0xff000,0xffc000c06030003f0003f01e000603c06000780fc000fc000c06030003ff,0x0,0x145145145145000000000000000000⟩,
⟨0x11100,0xffff7cff7ebf9e8ffdf3ffdfdbe7d8ff7ebf7f6ffd76cfe7a3e7d8f5db3f,0x0,0x9000009000009000000000000⟩,
⟨0x21100,0xfffe78fe7cbf5d8ff9e3ff9f9bd7b8fe7cbe7e6ffb6ecfd763d7b8edbb3f,0x0,0x240000009000009000000000000⟩,
⟨0x31100,0xfffe78fe7cbf1c8ff9e3ff9f9bc798fe7cbe7e6ff966cfc723c798e59b3f,0x0,0x249000009000009000000000000⟩,
⟨0x61100,0xfffc70fc78be598ff1c3ff1f1b9738fc78bc7c6ff34ecf96639738cd3b3f,0x0,0x9240000009000009000000000000⟩,
⟨0x71100,0xfffc70fc78be188ff1c3ff1f1b8718fc78bc7c6ff146cf86238718c51b3f,0x0,0x9249000009000009000000000000⟩,
⟨0xe1100,0xfff860f870bc518fe183fe1e1b1638f870b8786fe30ecf146316388c3b3f,0x0,0x249240000005000005000000000000⟩,
⟨0xf1100,0xfff860f870bc108fe183fe1e1b0618f870b8786fe106cf04230618841b3f,0x0,0x249249000005000005000000000000⟩,
⟨0x32100,0xfff678f67c3f3c4fd9e3fd9f93cf94f67c367e4ff8e5cfcf13cf94e3973f,0x0,0x249000240000009000000000000⟩,
⟨0x42100,0xfff5f0f5fa3e7b4fd7c3fd7f539f74f5fa35fd4ff6ddcf9ed39f74db773f,0x0,0x9000000240000009000000000000⟩,
⟨0x52100,0xfff570f57a3e3a4fd5c3fd5f538f54f57a357d4ff4d5cf8e938f54d3573f,0x0,0x9009000240000009000000000000⟩,
⟨0x72100,0xfff470f4783e384fd1c3fd1f138f14f478347c4ff0c5cf8e138f14c3173f,0x0,0x9249000240000009000000000000⟩,
⟨0xc2100,0xfff1e0f1f23c734fc783fc7e531e74f1f231f94fe69dcf1cd31e749a773f,0x0,0x2490000001c0000007000000000000⟩,
⟨0xd2100,0xfff160f1723c324fc583fc5e530e54f17231794fe495cf0c930e5492573f,0x0,0x249009000140000007000000000000⟩,
⟨0xf2100,0xfff060f0703c304fc183fc1e130e14f07030784fe085cf0c130e1482173f,0x0,0x249249000140000005000000000000⟩,
⟨0x33100,0xfff678f67c3f1c0fd9e3fd9f93c790f67c367e4ff864cfc703c790e1933f,0x0,0x249000249000009000000000000⟩,
⟨0x53100,0xfff570f57a3e1a0fd5c3fd5f538750f57a357d4ff454cf86838750d1533f,0x0,0x9009000249000009000000000000⟩,
⟨0x63100,0xfff470f4783e590fd1c3fd1f139730f478347c4ff24ccf96439730c9333f,0x0,0x9240000249000009000000000000⟩,
⟨0x73100,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf86038710c1133f,0x0,0x9249000249000009000000000000⟩,
⟨0xc3100,0xfff160f1723c530fc583fc5e531670f17231794fe61ccf14c3167098733f,0x0,0x2490000001c9000007000000000000⟩,
⟨0xd3100,0xfff160f1723c120fc583fc5e530650f17231794fe414cf0483065090533f,0x0,0x249009000149000007000000000000⟩,
⟨0xe3100,0xfff060f0703c510fc183fc1e131630f07030784fe20ccf1443163088333f,0x0,0x2492400001c5000005000000000000⟩,
⟨0xf3100,0xfff060f0703c100fc183fc1e130610f07030784fe004cf0403061080133f,0x0,0x249249000145000005000000000000⟩,
⟨0x66100,0xffe4d0e4f83a794f9343f93f029f24e4f824fc0ff2c9ce9e529f24cb273f,0x0,0x9240009240000007000000000000⟩,
⟨0x76100,0xffe450e4783a384f9143f91f028f04e478247c0ff0c1ce8e128f04c3073f,0x0,0x9249009240000007000000000000⟩,
⟨0xa6100,0xffe2c8e2f039714f8b23f8be825ea4e2f022fa0fe2a9ce5c525ea48aa73f,0x0,0x1c0240007240000007000000000000⟩,
⟨0xb6100,0xffe248e27039304f8923f89e824e84e270227a0fe0a1ce4c124e8482873f,0x0,0x1c0249005240000007000000000000⟩,
⟨0xe6100,0xffe0c0e0f038714f8303f83e021e24e0f020f80fe289ce1c521e248a273f,0x0,0x1c92400071c0000005000000000000⟩,
⟨0xf6100,0xffe040e07038304f8103f81e020e04e07020780fe081ce0c120e0482073f,0x0,0x1c9249005140000005000000000000⟩,
⟨0x77100,0xffe450e4783a180f9143f91f028700e478247c0ff040ce86028700c1033f,0x0,0x9249009249000007000000000000⟩,
⟨0xb7100,0xffe248e27039100f8923f89e824680e270227a0fe020ce4402468080833f,0x0,0x140249005249000007000000000000⟩,
⟨0xe7100,0xffe040e07038510f8103f81e021620e07020780fe208ce1442162088233f,0x0,0x1492400071c5000005000000000000⟩,
⟨0xf7100,0xffe040e07038100f8103f81e020600e07020780fe000ce0402060080033f,0x0,0x149249005145000005000000000000⟩,
⟨0xee100,0xffc080c0e030614f0203f03e001e24c0e000f80fc289cc18501e240a273f,0x0,0x1c71c01c71c0000002000000000000⟩,
⟨0xfe100,0xffc000c06030204f0003f01e000e04c06000780fc081cc08100e0402073f,0x0,0x1c71c5145140000002000000000000⟩,
⟨0xff100,0xffc000c06030000f0003f01e000600c06000780fc000cc0000060000033f,0x0,0x145145145145000002000000000000⟩,
⟨0x33300,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664ff8640fc703c790e1903f,0x0,0x249000249000249000000000000⟩,
⟨0x53300,0xfff470f51a3e180fd1c3fd59538710f51a35654ff4540f86038710d1503f,0x0,0x7009000249000249000000000000⟩,
⟨0x73300,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f86038710c1103f,0x0,0x7249000249000249000000000000⟩,
⟨0xc3300,0xfff060f1123c510fc183fc58531630f11231614fe61c0f1443163098703f,0x0,0x1c70000001c70001c7000000000000⟩,
⟨0xd3300,0xfff060f1123c100fc183fc58530610f11231614fe4140f0403061090503f,0x0,0x1c7009000147000147000000000000⟩,
⟨0xf3300,0xfff060f0103c100fc183fc18130610f01030604fe0040f0403061080103f,0x0,0x1c7249000145000145000000000000⟩,
⟨0x65300,0xffe450ec18ba590f9143fb190a9720ec18ac642ff34a0e96429720cd283f,0x0,0x9240009009000249000000000000⟩,
⟨0x75300,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e86028700c5083f,0x0,0x92490070090001c9000000000000⟩,
⟨0x95300,0xffe24ceb12b9900f8933fad8ca6680eb12ab632fe5320e6402668094c83f,0x0,0x1c00090070090001c9000000000000⟩,
⟨0xa5300,0xffe248ea10b9510f8923fa988a56a0ea10aa622fe32a0e544256a08ca83f,0x0,0x1c02400070090001c7000000000000⟩,
⟨0xb5300,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e4402468084883f,0x0,0x1c02490050090001c7000000000000⟩,
⟨0xe5300,0xffe040e810b8510f8103fa180a1620e810a8602fe30a0e144216208c283f,0x0,0x1c92400070050001c5000000000000⟩,
⟨0xf5300,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e0402060084083f,0x0,0x1c9249005005000145000000000000⟩,
⟨0x77300,0xffe450e4183a180f9143f919028700e41824640ff0400e86028700c1003f,0x0,0x72490072490001c7000000000000⟩,
⟨0xb7300,0xffe248e21039100f8923f898824680e21022620fe0200e4402468080803f,0x0,0x1402490052490001c7000000000000⟩,
⟨0xc7300,0xffe040e11238510f8103f858421620e11221610fe6180e1442162098603f,0x0,0x1470000071c70001c7000000000000⟩,
⟨0xd7300,0xffe040e11238100f8103f858420600e11221610fe4100e0402060090403f,0x0,0x147009007147000147000000000000⟩,
⟨0xf7300,0xffe040e01038100f8103f818020600e01020600fe0000e0402060080003f,0x0,0x147249005145000145000000000000⟩,
⟨0xfc300,0xffc000c800b0204f0003f218080e04c80088602fc1830c08100e04060c3f,0x0,0x1c71c7145000000145000000000000⟩,
⟨0xdd300,0xffc004c902b0800f0013f258482600c90289612fc5120c2000260014483f,0x0,0x1c70071c7007000087000000000000⟩,
⟨0xed300,0xffc000c800b0410f0003f218081620c80088602fc30a0c104016200c283f,0x0,0x1c71401c7005000145000000000000⟩,
⟨0xfd300,0xffc000c800b0000f0003f218080600c80088602fc1020c0000060004083f,0x0,0x1c7147145005000085000000000000⟩,
⟨0xff300,0xffc000c00030000f0003f018000600c00000600fc0000c0000060000003f,0x0,0x145145145145000082000000000000⟩,
⟨0x77700,0xff2450e4183a180c9143f901028100e41824040ff0400e86028100c1003f,0x0,0x71c70071c70071c7000000000000⟩,
⟨0xb7700,0xff2248e01038100c8923f880824080e01022020fe0000e0402408080003f,0x0,0x801c70051c70051c7000000000000⟩,
⟨0xf7700,0xff2040e01038100c8103f800020000e01020000fe0000e0402000080003f,0x0,0x871c7005145005145000000000000⟩,
⟨0xdb700,0xff1020c10230000c4083f440510010c10211014fc4100c0001001010403f,0x0,0x145007140147005147000000000000⟩,
⟨0xfb700,0xfc000080002000240003f600010800000018000fde00080009080078003f,0x0,0x104207080105002084000000000000⟩,
⟨0x11110,0xffff7cff7ebf9e8ffdf3ffdfdbe7d8ff7ebf7f6ffd76cfe7a3e7d8f5db00,0x0,0x9000009000009000009000000⟩,
⟨0x21110,0xfffe78fe7cbf1c8ff9e3ff9f9bc798fe7cbe7e6ff966cfd763d7b8edbb00,0x0,0x200000009000009000009000000⟩,
⟨0x31110,0xfffe78fe7cbf1c8ff9e3ff9f9bc798fe7cbe7e6ff966cfc723c798e59b00,0x0,0x209000009000009000009000000⟩,
⟨0x61110,0xfffc70fc78be188ff1c3ff1f1b8718fc78bc7c6ff146cf96639738cd3b00,0x0,0x8200000009000009000009000000⟩,
⟨0x71110,0xfffc70fc78be188ff1c3ff1f1b8718fc78bc7c6ff146cf86238718c51b00,0x0,0x8209000009000009000009000000⟩,
⟨0xe1110,0xfff860f870bc108fe183fe1e1b0618f870b8786fe106cf146316388c3b00,0x0,0x208200000005000005000005000000⟩,
⟨0xf1110,0xfff860f870bc108fe183fe1e1b0618f870b8786fe106cf04230618841b00,0x0,0x208209000005000005000005000000⟩,
⟨0x22110,0xfff6f8f6fc3f1c0fdbe3fdbf93c790f6fc36fe4ff864cfdf53dfb4ebb700,0x0,0x240000240000009000009000000⟩,
⟨0x32110,0xfff678f67c3f1c0fd9e3fd9f93c790f67c367e4ff864cfcf13cf94e39700,0x0,0x249000200000009000009000000⟩,
⟨0x42110,0xfff5f0f5fa3e1a0fd7c3fd7f538750f5fa35fd4ff454cf9ed39f74db7700,0x0,0x8000000200000009000009000000⟩,
⟨0x52110,0xfff570f57a3e1a0fd5c3fd5f538750f57a357d4ff454cf8e938f54d35700,0x0,0x8009000200000009000009000000⟩,
⟨0x62110,0xfff4f0f4f83e180fd3c3fd3f138710f4f834fc4ff044cf9e539f34cb3700,0x0,0x8240000200000009000009000000⟩,
⟨0x72110,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf8e138f14c31700,0x0,0x8249000200000009000009000000⟩,
⟨0xc2110,0xfff1e0f1f23c120fc783fc7e530650f1f231f94fe414cf1cd31e749a7700,0x0,0x208000000180000007000007000000⟩,
⟨0xd2110,0xfff160f1723c120fc583fc5e530650f17231794fe414cf0c930e54925700,0x0,0x208009000140000007000007000000⟩,
⟨0xe2110,0xfff0e0f0f03c100fc383fc3e130610f0f030f84fe004cf1c531e348a3700,0x0,0x208240000180000005000005000000⟩,
⟨0xf2110,0xfff060f0703c100fc183fc1e130610f07030784fe004cf0c130e14821700,0x0,0x208249000140000005000005000000⟩,
⟨0x33110,0xfff678f67c3f1c0fd9e3fd9f93c790f67c367e4ff864cfc703c790e19300,0x0,0x209000209000009000009000000⟩,
⟨0x53110,0xfff570f57a3e1a0fd5c3fd5f538750f57a357d4ff454cf86838750d15300,0x0,0x8009000209000009000009000000⟩,
⟨0x63110,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf96439730c93300,0x0,0x8200000209000009000009000000⟩,
⟨0x73110,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf86038710c11300,0x0,0x8209000209000009000009000000⟩,
⟨0xc3110,0xfff160f1723c120fc583fc5e530650f17231794fe414cf14c31670987300,0x0,0x208000000189000007000007000000⟩,
⟨0xd3110,0xfff160f1723c120fc583fc5e530650f17231794fe414cf04830650905300,0x0,0x208009000149000007000007000000⟩,
⟨0xe3110,0xfff060f0703c100fc183fc1e130610f07030784fe004cf14431630883300,0x0,0x208200000185000005000005000000⟩,
⟨0xf3110,0xfff060f0703c100fc183fc1e130610f07030784fe004cf04030610801300,0x0,0x208209000145000005000005000000⟩,
⟨0x66110,0xffe4d0e4f83a180f9343f93f028700e4f824fc0ff040ce9e529f24cb2700,0x0,0x8200008200000007000007000000⟩,
⟨0x76110,0xffe450e4783a180f9143f91f028700e478247c0ff040ce8e128f04c30700,0x0,0x8209008200000007000007000000⟩,
⟨0xa6110,0xffe2c8e2f039100f8b23f8be824680e2f022fa0fe020ce5c525ea48aa700,0x0,0x180200006200000007000007000000⟩,
⟨0xb6110,0xffe248e27039100f8923f89e824680e270227a0fe020ce4c124e84828700,0x0,0x180209005200000007000007000000⟩,
⟨0xe6110,0xffe0c0e0f038100f8303f83e020600e0f020f80fe000ce1c521e248a2700,0x0,0x188200006180000005000005000000⟩,
⟨0xf6110,0xffe040e07038100f8103f81e020600e07020780fe000ce0c120e04820700,0x0,0x188209005140000005000005000000⟩,
⟨0x77110,0xffe450e4783a180f9143f91f028700e478247c0ff040ce86028700c10300,0x0,0x8209008209000007000007000000⟩,
⟨0xb7110,0xffe248e27039100f8923f89e824680e270227a0fe020ce44024680808300,0x0,0x140209005209000007000007000000⟩,
⟨0xe7110,0xffe040e07038100f8103f81e020600e07020780fe000ce14421620882300,0x0,0x148200006185000005000005000000⟩,
⟨0xf7110,0xffe040e07038100f8103f81e020600e07020780fe000ce04020600800300,0x0,0x148209005145000005000005000000⟩,
⟨0xee110,0xffc080c0e030000f0203f03e000600c0e000f80fc000cc18501e240a2700,0x0,0x186180186180000002000002000000⟩,
⟨0xfe110,0xffc000c06030000f0003f01e000600c06000780fc000cc08100e04020700,0x0,0x186185145140000002000002000000⟩,
⟨0xff110,0xffc000c06030000f0003f01e000600c06000780fc000cc00000600000300,0x0,0x145145145145000002000002000000⟩,
⟨0x33210,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664ff8640fc70fc793e190c0,0x0,0x249000249000200000008000000⟩,
⟨0x43210,0xfff472f51b3e180fd1cbfd59738710f51b3565cff4540f964f9733d970c0,0x0,0x8000000249000200000008000000⟩,
⟨0x53210,0xfff470f51a3e180fd1c3fd59538710f51a35654ff4540f860f8713d150c0,0x0,0x8009000249000200000008000000⟩,
⟨0x73210,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f860f8713c110c0,0x0,0x8249000249000200000008000000⟩,
⟨0xc3210,0xfff062f1133c100fc18bfc58730610f1133161cfe4140f144f16339870c0,0x0,0x2080000001c7000180000006000000⟩,
⟨0xd3210,0xfff060f1123c100fc183fc58530610f11231614fe4140f040f06139050c0,0x0,0x208009000147000140000006000000⟩,
⟨0xf3210,0xfff060f0103c100fc183fc18130610f01030604fe0040f040f06138010c0,0x0,0x208249000145000140000005000000⟩,
⟨0x74210,0xffe451ec18fa180f9147fb190e8700ec18ec643ff1420e8e1e8f07c70cc0,0x0,0x9249008000000200000008000000⟩,
⟨0x84210,0xffe2cfeb93f9900f8b3ffaf8ee6680eb93ebe3bfe5320e7c5e7ea79eecc0,0x0,0x1c00000070000001c0000007000000⟩,
⟨0x94210,0xffe24deb12f9900f8937fad8ce6680eb12eb633fe5320e6c1e6e8796ccc0,0x0,0x1c00090070000001c0000007000000⟩,
⟨0xb4210,0xffe249ea10f9100f8927fa988e4680ea10ea623fe1220e4c1e4e87868cc0,0x0,0x1c02490050000001c0000007000000⟩,
⟨0xf4210,0xffe041e810f8100f8107fa180e0600e810e8603fe1020e0c1e0e07860cc0,0x0,0x1c9249005000000140000005000000⟩,
⟨0x55210,0xffe454ed1aba980f9153fb594aa700ed1aad652ff5520ea60ea703d548c0,0x0,0x80090080090001c0000008000000⟩,
⟨0x65210,0xffe452ec19ba180f914bfb192a8700ec19ac64aff1420e964e9723cd28c0,0x0,0x8240008009000200000008000000⟩,
⟨0x75210,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e860e8703c508c0,0x0,0x82490080090001c0000008000000⟩,
⟨0x95210,0xffe24ceb12b9900f8933fad8ca6680eb12ab632fe5320e640e668394c8c0,0x0,0x1c0009007009000180000007000000⟩,
⟨0xa5210,0xffe24aea11b9100f892bfa98aa4680ea11aa62afe1220e544e56a38ca8c0,0x0,0x1c02400070090001c0000007000000⟩,
⟨0xb5210,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e440e46838488c0,0x0,0x1c0249005009000180000007000000⟩,
⟨0xc5210,0xffe046e913b8900f811bfa586a2600e913a961afe5120e344e36239c68c0,0x0,0x1c8000007007000180000007000000⟩,
⟨0xd5210,0xffe044e912b8900f8113fa584a2600e912a9612fe5120e240e26039448c0,0x0,0x1c8009007007000140000007000000⟩,
⟨0xe5210,0xffe042e811b8100f810bfa182a0600e811a860afe1020e144e16238c28c0,0x0,0x1c8240007005000180000005000000⟩,
⟨0xf5210,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e040e06038408c0,0x0,0x1c8249005005000140000005000000⟩,
⟨0x77210,0xffe450e4183a180f9143f919028700e41824640ff0400e860e8703c100c0,0x0,0x82490082490001c0000007000000⟩,
⟨0xb7210,0xffe248e21039100f8923f898824680e21022620fe0200e440e46838080c0,0x0,0x140249005249000180000006000000⟩,
⟨0xc7210,0xffe042e11338100f810bf858620600e11321618fe4100e144e16239860c0,0x0,0x1480000071c7000180000006000000⟩,
⟨0xd7210,0xffe040e11238100f8103f858420600e11221610fe4100e040e06039040c0,0x0,0x148009007147000140000006000000⟩,
⟨0xf7210,0xffe040e01038100f8103f818020600e01020600fe0000e040e06038000c0,0x0,0x148249005145000140000005000000⟩,
⟨0xcc210,0xffc087c983f0800f021ff2786c2600c983c9e1bfc5120c385c3e271e6cc0,0x0,0x1c70001c7000000140000005000000⟩,
⟨0xdc210,0xffc005c902f0800f0017f2584c2600c902c9613fc5120c281c2e07164cc0,0x0,0x1c70071c70000000c0000005000000⟩,
⟨0xfc210,0xffc001c800f0000f0007f2180c0600c800c8603fc1020c081c0e07060cc0,0x0,0x1c71c71450000000c0000003000000⟩,
⟨0xdd210,0xffc004c902b0800f0013f258482600c90289612fc5120c200c26031448c0,0x0,0x1c70071c7007000080000005000000⟩,
⟨0xed210,0xffc002c801b0000f000bf218280600c8018860afc1020c104c16230c28c0,0x0,0x1c71401c70050000c0000003000000⟩,
⟨0xfd210,0xffc000c800b0000f0003f218080600c80088602fc1020c000c06030408c0,0x0,0x1c7147145005000080000003000000⟩,
⟨0xff210,0xffc000c00030000f0003f018000600c00000600fc0000c000c06030000c0,0x0,0x145145145145000080000002000000⟩,
⟨0x33310,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664ff8640fc703c790e19000,0x0,0x209000209000209000008000000⟩,
⟨0x53310,0xfff470f51a3e180fd1c3fd59538710f51a35654ff4540f86038710d15000,0x0,0x7009000209000209000008000000⟩,
⟨0x63310,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f96439730c93000,0x0,0x7200000209000209000008000000⟩,
⟨0x73310,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f86038710c11000,0x0,0x7209000209000209000008000000⟩,
⟨0xc3310,0xfff060f1123c100fc183fc58530610f11231614fe4140f14431630987000,0x0,0x1c7000000187000187000006000000⟩,
⟨0xd3310,0xfff060f1123c100fc183fc58530610f11231614fe4140f04030610905000,0x0,0x1c7009000147000147000006000000⟩,
⟨0xe3310,0xfff060f0103c100fc183fc18130610f01030604fe0040f14431630883000,0x0,0x1c7200000185000185000005000000⟩,
⟨0xf3310,0xfff060f0103c100fc183fc18130610f01030604fe0040f04030610801000,0x0,0x1c7209000145000145000005000000⟩,
⟨0x65310,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e96429720cd2800,0x0,0x8200008009000209000008000000⟩,
⟨0x75310,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e86028700c50800,0x0,0x82090070090001c9000008000000⟩,
⟨0x95310,0xffe24ceb12b9900f8933fad8ca6680eb12ab632fe5320e6402668094c800,0x0,0x180009006009000189000007000000⟩,
⟨0xa5310,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e544256a08ca800,0x0,0x1802000060090001c7000007000000⟩,
⟨0xb5310,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e44024680848800,0x0,0x180209005009000187000007000000⟩,
⟨0xe5310,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e144216208c2800,0x0,0x188200006005000185000005000000⟩,
⟨0xf5310,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e04020600840800,0x0,0x188209005005000145000005000000⟩,
⟨0x66310,0xffe4d0e4983a180f9343f939028700e49824e40ff0400e9e529f24cb2400,0x0,0x8200008200000207000007000000⟩,
⟨0x76310,0xffe450e4183a180f9143f919028700e41824640ff0400e8e128f04c30400,0x0,0x8209007200000207000007000000⟩,
⟨0xa6310,0xffe2c8e29039100f8b23f8b8824680e29022e20fe0200e5c525ea48aa400,0x0,0x1802000062000001c7000006000000⟩,
⟨0xb6310,0xffe248e21039100f8923f898824680e21022620fe0200e4c124e84828400,0x0,0x1802090052000001c7000006000000⟩,
⟨0xc6310,0xffe0c0e19238100f8303f878420600e19221e10fe4100e1c521e249a6400,0x0,0x1880000071800001c7000006000000⟩,
⟨0xd6310,0xffe040e11238100f8103f858420600e11221610fe4100e0c120e04924400,0x0,0x188009006140000147000006000000⟩,
⟨0xe6310,0xffe0c0e09038100f8303f838020600e09020e00fe0000e1c521e248a2400,0x0,0x1882000061800001c5000005000000⟩,
⟨0xf6310,0xffe040e01038100f8103f818020600e01020600fe0000e0c120e04820400,0x0,0x188209005140000145000005000000⟩,
⟨0x77310,0xffe450e4183a180f9143f919028700e41824640ff0400e86028700c10000,0x0,0x72090072090001c7000007000000⟩,
⟨0xb7310,0xffe248e21039100f8923f898824680e21022620fe0200e44024680808000,0x0,0x140209005209000187000006000000⟩,
⟨0xc7310,0xffe040e11238100f8103f858420600e11221610fe4100e14421620986000,0x0,0x147000007187000187000006000000⟩,
⟨0xd7310,0xffe040e11238100f8103f858420600e11221610fe4100e04020600904000,0x0,0x147009006147000147000006000000⟩,
⟨0xe7310,0xffe040e01038100f8103f818020600e01020600fe0000e14421620882000,0x0,0x147200006185000185000005000000⟩,
⟨0xf7310,0xffe040e01038100f8103f818020600e01020600fe0000e04020600800000,0x0,0x147209005145000145000005000000⟩,
⟨0xcc310,0xffc084c982b0800f0213f278482600c98289e12fc5120c38503e241e6c00,0x0,0x1c70001c7000000147000005000000⟩,
⟨0xdc310,0xffc004c902b0800f0013f258482600c90289612fc5120c28102e04164c00,0x0,0x1c70071860000000c7000005000000⟩,
⟨0xec310,0xffc080c880b0000f0203f238080600c88088e02fc1020c18501e240e2c00,0x0,0x1c7180186000000145000003000000⟩,
⟨0xfc310,0xffc000c800b0000f0003f218080600c80088602fc1020c08100e04060c00,0x0,0x1c71871450000000c5000003000000⟩,
⟨0xdd310,0xffc004c902b0800f0013f258482600c90289612fc5120c20002600144800,0x0,0x186007186007000087000005000000⟩,
⟨0xed310,0xffc000c800b0000f0003f218080600c80088602fc1020c104016200c2800,0x0,0x1861401860050000c5000003000000⟩,
⟨0xfd310,0xffc000c800b0000f0003f218080600c80088602fc1020c00000600040800,0x0,0x186147145005000085000003000000⟩,
⟨0xee310,0xffc080c08030000f0203f038000600c08000e00fc0000c18501e240a2400,0x0,0x186180186180000142000002000000⟩,
⟨0xfe310,0xffc000c00030000f0003f018000600c00000600fc0000c08100e04020400,0x0,0x1861851451400000c2000002000000⟩,
⟨0x66610,0xff24d3e4997a180c934ff921268100e49964849ff0400e9e5e9927cb24c0,0x0,0x8200008200008200000006000000⟩,
⟨0x76610,0xff2451e4187a180c9147f901068100e41864041ff0400e8e1e8907c304c0,0x0,0x8207008200008200000006000000⟩,
⟨0xa6610,0xff22cbe09178100c8b2ff8a0a64080e09162829fe0000e1c5e58a78a24c0,0x0,0x1402000071c00071c0000005000000⟩,
⟨0xb6610,0xff2249e01078100c8927f880864080e01062021fe0000e0c1e48878204c0,0x0,0x1402070051c00051c0000005000000⟩,
⟨0xe6610,0xff20c3e09178100c830ff820260000e09160809fe0000e1c5e18278a24c0,0x0,0x1482000071c00071c0000004000000⟩,
⟨0xf6610,0xff2041e01078100c8107f800060000e01060001fe0000e0c1e08078204c0,0x0,0x148207005140005140000004000000⟩,
⟨0x77610,0xff2450e4183a180c9143f901028100e41824040ff0400e860e8103c100c0,0x0,0x82070082070071c0000006000000⟩,
⟨0xa7610,0xff224ae01138100c892bf880a24080e01122028fe0000e144e50a38820c0,0x0,0xc02000071c70061c0000005000000⟩,
⟨0xb7610,0xff2248e01038100c8923f880824080e01022020fe0000e040e40838000c0,0x0,0xc02070051c7005180000005000000⟩,
⟨0xe7610,0xff2042e01138100c810bf800220000e01120008fe0000e144e10238820c0,0x0,0xc82000071c5006180000004000000⟩,
⟨0xf7610,0x5e0040e01000000001037801e00000201020078dc0000c000208038000c2,0x0,0x1471c70030c4002040000001000000⟩,
⟨0xca610,0xff10a3c18370000c428ff460750010c1835181dfc4100c185d18371a64c0,0x0,0x1c70001c01c00071c0000004000000⟩,
⟨0xda610,0xff1021c10270000c4087f440550010c10251015fc4100c081d08171244c0,0x0,0x1c7007180140006140000004000000⟩,
⟨0xea610,0xff10a3c08170000c428ff420350010c0815080dfc0000c185d18370a24c0,0x0,0x1c71c01401c00051c0000003000000⟩,
⟨0xfa610,0xff1021c00070000c4087f400150010c00050005fc0000c081d08170204c0,0x0,0x1c71c70c0140003140000003000000⟩,
⟨0xbb610,0xff1228c00430040c48a3f480914090c00412024fc8000c010d40932000c0,0x0,0x1801c71801c70021c0000005000000⟩,
⟨0xdb610,0xff1020c10230000c4083f440510010c10211014fc4100c000d00131040c0,0x0,0x185007180147005140000004000000⟩,
⟨0xeb610,0xff1022c00130000c408bf400310010c0011000cfc0000c104d10330820c0,0x0,0x1851c01401c5003180000003000000⟩,
⟨0xfb610,0xfb0020000f3000040083f000100200800f00006fc00088000d00037800cc,0x0,0x2062460c01030030c0000004000000⟩,
⟨0xee610,0xff0083c08170000c020ff020240000c08140809fc0000c185c18270a24c0,0x0,0x1471c01471c0005140000002000000⟩,
⟨0xfe610,0xff0001c00070000c0007f000040000c00040001fc0000c081c08070204c0,0x0,0x1471c50c51400030c0000002000000⟩,
⟨0x77710,0xff2450e4183a180c9143f901028100e41824040ff0400e86028100c10000,0x0,0x71c70071c70071c7000006000000⟩,
⟨0xb7710,0xff2248e01038100c8923f880824080e01022020fe0000e04024080800000,0x0,0x801c7005187005187000005000000⟩,
⟨0xe7710,0xfe2000a0000000000003fe34200000000038d08fc000080442002080001e,0x0,0x840c0006144005184000004000000⟩,
⟨0xdb710,0xf9002000000000040083b4c0010000800203000dc00009008b2800780024,0x0,0xc50040c00c60030c5000003000000⟩,
⟨0xeb710,0xff1020c00030000c4083f400110010c00010004fc0000c10411030082000,0x0,0x1451800c0185003185000003000000⟩,
⟨0xee710,0xff0080c08030000c0203f020000000c08000800fc0000c185018240a2400,0x0,0xc61800c6180005142000002000000⟩,
⟨0xeee10,0xfc00830081400000020ff020240000008140809fc00000185c18270a24c0,0x0,0x145140145140145140000000000000⟩,
⟨0x33330,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664038640fc703c790e19000,0x0,0x208000208000208000208000000⟩,
⟨0x53330,0xfff470f4183e180fd1c3fd19138710f51a35654034540f86038710c11000,0x0,0x6008000208000208000208000000⟩,
⟨0x73330,0xfff470f4183e180fd1c3fd19138710f41834644030440f86038710c11000,0x0,0x6208000208000208000208000000⟩,
⟨0xc3330,0xfff060f0103c100fc183fc18130610f11231614024140f14431630883000,0x0,0x186000000186000186000186000000⟩,
⟨0xd3330,0xfff060f0103c100fc183fc18130610f11231614024140f04030610801000,0x0,0x186008000146000146000146000000⟩,
⟨0xf3330,0xfff060f0103c100fc183fc18130610f01030604020040f04030610801000,0x0,0x186208000145000145000145000000⟩,
⟨0x55330,0xffe454e4183a980f9153f91902a700ed1aad652035520ea602a700c10000,0x0,0x70080070080001c80001c8000000⟩,
⟨0x65330,0xffe450e4183a180f9143f919028700ec18ac642031420e96429720c92000,0x0,0x7200007008000208000208000000⟩,
⟨0x75330,0xffe450e4183a180f9143f919028700ec18ac642031420e86028700c10000,0x0,0x72080060080001c80001c8000000⟩,
⟨0x95330,0xffe24ce21039900f8933f898826680eb12ab632025320e64026680808000,0x0,0x140008005008000187000187000000⟩,
⟨0xa5330,0xffe248e21039100f8923f898824680ea10aa622021220e544256a088a000,0x0,0x1402000050080001c70001c7000000⟩,
⟨0xb5330,0xffe248e21039100f8923f898824680ea10aa622021220e44024680808000,0x0,0x140208004008000187000187000000⟩,
⟨0xc5330,0xffe044e01038900f8113f818022600e912a9612025120e34423620882000,0x0,0x147000005006000187000187000000⟩,
⟨0xd5330,0xffe044e01038900f8113f818022600e912a9612025120e24022600800000,0x0,0x147008005006000147000147000000⟩,
⟨0xe5330,0xffe040e01038100f8103f818020600e810a8602021020e14421620882000,0x0,0x147200005005000185000185000000⟩,
⟨0xf5330,0xffe040e01038100f8103f818020600e810a8602021020e04020600800000,0x0,0x147208004005000145000145000000⟩,
⟨0x77330,0xffe450e4183a180f9143f919028700e41824640030400e86028700c10000,0x0,0x62080062080001c70001c7000000⟩,
⟨0xb7330,0xffe248e21039100f8923f898824680e21022620020200e44024680808000,0x0,0x100208004208000186000186000000⟩,
⟨0xc7330,0xffe040e01038100f8103f818020600e11221610024100e14421620882000,0x0,0x106000005186000186000186000000⟩,
⟨0xd7330,0xffe040e01038100f8103f818020600e11221610024100e04020600800000,0x0,0x106008005146000146000146000000⟩,
⟨0xcc330,0xffc084c08030800f0213f038002600c98289e12005120c38503e240a2400,0x0,0x145000145000000145000145000000⟩,
⟨0xdc330,0xffc004c00030800f0013f018002600c90289612005120c28102e04020400,0x0,0x1450061450000000c50000c5000000⟩,
⟨0xfc330,0xffc000c00030000f0003f018000600c80088602001020c08100e04020400,0x0,0x1451861040000000c30000c3000000⟩,
⟨0xdd330,0xffc004c00030800f0013f018002600c90289612005120c20002600000000,0x0,0x145006145006000085000085000000⟩,
⟨0xed330,0xffc000c00030000f0003f018000600c80088602001020c10401620082000,0x0,0x1451401450050000c30000c3000000⟩,
⟨0x76530,0xff2450e4183a180c9143f901028100e478241c003040ce8e128904c30400,0x0,0x82080071c00070070001c7000000⟩,
⟨0x96530,0xff2348e01038120c8d23f8808240c0e172231b002410ce0c9248c4820400,0x0,0x100008006180006007000187000000⟩,
⟨0xb6530,0xff2248e01038100c8923f880824080e070221a002000ce0c124884820400,0x0,0x100208005180005006000186000000⟩,
⟨0xf6530,0xdd27c1606010100c1f03b000000000c020078026a00042041209e6800600,0x1d27c1406010100c1f01b000000000c020078024a00040041209e4800600,0x31448e0041c00030090003c4000000⟩,
⟨0x77530,0xff2450e4183a180c9143f901028100e478241c003040ce86028100c10000,0x0,0x71c80071c8006007000187000000⟩,
⟨0x97530,0xff2348e01038120c8d23f8808240c0e172231b002410ce048240c0800000,0x0,0xc0008006187005007000147000000⟩,
⟨0xa7530,0xff2248e01038100c8923f880824080e070221a002000ce144250a0882000,0x0,0xc01c00061c7005006000146000000⟩,
⟨0xb7530,0xff2248e01038100c8923f880824080e070221a002000ce04024080800000,0x0,0xc01c8005187004006000146000000⟩,
⟨0xe7530,0xc638c0e000201008e3039804000020a06038d880200040044e11e1002400,0x0,0xc41000061c6004006000103000000⟩,
⟨0xe9530,0xff1820c00030008c6083f400110018c8609818600102cc10611038082000,0x0,0x186180100005004005000105000000⟩,
⟨0xf9530,0xff1820c00030008c6083f400110018c8609818600102cc00210018000000,0x0,0x1861870c00050030050000c5000000⟩,
⟨0xca530,0xff11a0c08030020c4683f420110050c1e21199400410cc18d118740a2400,0x0,0x186000180180006006000186000000⟩,
⟨0xda530,0xff1120c00030020c4483f400110050c1621119400410cc08910854020400,0x0,0x1860071401400040060000c6000000⟩,
⟨0xfa530,0x9b178080000000095e00e00001000040401798004000880bc00817000402,0x0,0x2062080c0080003003000082000000⟩,
⟨0xbb530,0xff1228c00430040c48a3f480914090c064121a400800cc01014090200000,0x0,0x140187140187002007000145000000⟩,
⟨0xdb530,0xff1120c00030020c4483f400110050c1621119400410cc00810050000000,0x0,0x1450071401470030060000c6000000⟩,
⟨0xeb530,0xff1020c00030000c4083f400110010c0601018400000cc10411030082000,0x0,0x145180100185003005000103000000⟩,
⟨0xee530,0xff0080c08030000c0203f020000000c0e00098000000cc185018240a2400,0x0,0x106180106180005002000142000000⟩,
⟨0xc7730,0xff2040e01038100c8103f800020000e11221010024100e14421020882000,0x0,0x86000005186005186000145000000⟩,
⟨0xcb730,0xff1020c00030000c4083f400110010c10211014004100c10411030082000,0x0,0x1040000c0186003186000104000000⟩,
⟨0xdc730,0xff0004c00030800c0013f000002000c90289012005120c28102804020400,0x0,0xc50060c50000060c50000c5000000⟩,
⟨0x11111,0xffff7cff7ebf9e8ffdf3ffdfdbe7d8ff7ebf7f6ffd76cfe7a3e7d8f5db00,0x0,0x9000009000009000009000009⟩,
⟨0x21111,0xfffe78fe7cbf1c8ff9e3ff9f9bc798fe7cbe7e6ff966cfc723c798e59b00,0x0,0x200000009000009000009000009⟩,
⟨0x31111,0xfffe78fe7cbf1c8ff9e3ff9f9bc798fe7cbe7e6ff966cfc723c798e59b00,0x0,0x209000009000009000009000009⟩,
⟨0x61111,0xfffc70fc78be188ff1c3ff1f1b8718fc78bc7c6ff146cf86238718c51b00,0x0,0x8200000009000009000009000009⟩,
⟨0x71111,0xfffc70fc78be188ff1c3ff1f1b8718fc78bc7c6ff146cf86238718c51b00,0x0,0x8209000009000009000009000009⟩,
⟨0xe1111,0xfff860f870bc108fe183fe1e1b0618f870b8786fe106cf04230618841b00,0x0,0x208200000005000005000005000005⟩,
⟨0xf1111,0xfff860f870bc108fe183fe1e1b0618f870b8786fe106cf04230618841b00,0x0,0x208209000005000005000005000005⟩,
⟨0x22111,0xfff6f8f6fc3f1c0fdbe3fdbf93c790f6fc36fe4ff864cfc703c790e19300,0x0,0x200000200000009000009000009⟩,
⟨0x32111,0xfff678f67c3f1c0fd9e3fd9f93c790f67c367e4ff864cfc703c790e19300,0x0,0x209000200000009000009000009⟩,
⟨0x42111,0xfff5f0f5fa3e1a0fd7c3fd7f538750f5fa35fd4ff454cf86838750d15300,0x0,0x8000000200000009000009000009⟩,
⟨0x52111,0xfff570f57a3e1a0fd5c3fd5f538750f57a357d4ff454cf86838750d15300,0x0,0x8009000200000009000009000009⟩,
⟨0x62111,0xfff4f0f4f83e180fd3c3fd3f138710f4f834fc4ff044cf86038710c11300,0x0,0x8200000200000009000009000009⟩,
⟨0x72111,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf86038710c11300,0x0,0x8209000200000009000009000009⟩,
⟨0xc2111,0xfff1e0f1f23c120fc783fc7e530650f1f231f94fe414cf04830650905300,0x0,0x208000000140000007000007000007⟩,
⟨0xd2111,0xfff160f1723c120fc583fc5e530650f17231794fe414cf04830650905300,0x0,0x208009000140000007000007000007⟩,
⟨0xe2111,0xfff0e0f0f03c100fc383fc3e130610f0f030f84fe004cf04030610801300,0x0,0x208200000140000005000005000005⟩,
⟨0xf2111,0xfff060f0703c100fc183fc1e130610f07030784fe004cf04030610801300,0x0,0x208209000140000005000005000005⟩,
⟨0x33111,0xfff678f67c3f1c0fd9e3fd9f93c790f67c367e4ff864cfc703c790e19300,0x0,0x209000209000009000009000009⟩,
⟨0x53111,0xfff570f57a3e1a0fd5c3fd5f538750f57a357d4ff454cf86838750d15300,0x0,0x8009000209000009000009000009⟩,
⟨0x63111,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf86038710c11300,0x0,0x8200000209000009000009000009⟩,
⟨0x73111,0xfff470f4783e180fd1c3fd1f138710f478347c4ff044cf86038710c11300,0x0,0x8209000209000009000009000009⟩,
⟨0xc3111,0xfff160f1723c120fc583fc5e530650f17231794fe414cf04830650905300,0x0,0x208000000149000007000007000007⟩,
⟨0xd3111,0xfff160f1723c120fc583fc5e530650f17231794fe414cf04830650905300,0x0,0x208009000149000007000007000007⟩,
⟨0xe3111,0xfff060f0703c100fc183fc1e130610f07030784fe004cf04030610801300,0x0,0x208200000145000005000005000005⟩,
⟨0xf3111,0xfff060f0703c100fc183fc1e130610f07030784fe004cf04030610801300,0x0,0x208209000145000005000005000005⟩,
⟨0x66111,0xffe4d0e4f83a180f9343f93f028700e4f824fc0ff040ce86028700c10300,0x0,0x8200008200000007000007000007⟩,
⟨0x76111,0xffe450e4783a180f9143f91f028700e478247c0ff040ce86028700c10300,0x0,0x8209008200000007000007000007⟩,
⟨0xa6111,0xffe2c8e2f039100f8b23f8be824680e2f022fa0fe020ce44024680808300,0x0,0x140200005200000007000007000007⟩,
⟨0xb6111,0xffe248e27039100f8923f89e824680e270227a0fe020ce44024680808300,0x0,0x140209005200000007000007000007⟩,
⟨0xe6111,0xffe0c0e0f038100f8303f83e020600e0f020f80fe000ce04020600800300,0x0,0x148200005140000005000005000005⟩,
⟨0xf6111,0xffe040e07038100f8103f81e020600e07020780fe000ce04020600800300,0x0,0x148209005140000005000005000005⟩,
⟨0x77111,0xffe450e4783a180f9143f91f028700e478247c0ff040ce86028700c10300,0x0,0x8209008209000007000007000007⟩,
⟨0xb7111,0xffe248e27039100f8923f89e824680e270227a0fe020ce44024680808300,0x0,0x140209005209000007000007000007⟩,
⟨0xe7111,0xffe040e07038100f8103f81e020600e07020780fe000ce04020600800300,0x0,0x148200005145000005000005000005⟩,
⟨0xf7111,0xffe040e07038100f8103f81e020600e07020780fe000ce04020600800300,0x0,0x148209005145000005000005000005⟩,
⟨0xee111,0xffc080c0e030000f0203f03e000600c0e000f80fc000cc00000600000300,0x0,0x145140145140000002000002000002⟩,
⟨0xfe111,0xffc000c06030000f0003f01e000600c06000780fc000cc00000600000300,0x0,0x145145145140000002000002000002⟩,
⟨0x32211,0xfff679f61c7f1c0fd9e7fd9997c790f61c76665ff8640fc703c790e19000,0x0,0x249000200000200000008000008⟩,
⟨0x42211,0xfff4f3f59b7e180fd3cffd79778710f59b75e5dff4540f86038710d15000,0x0,0x7000000200000200000008000008⟩,
⟨0x52211,0xfff471f51a7e180fd1c7fd59578710f51a75655ff4540f86038710d15000,0x0,0x7009000200000200000008000008⟩,
⟨0x72211,0xfff471f4187e180fd1c7fd19178710f41874645ff0440f86038710c11000,0x0,0x7249000200000200000008000008⟩,
⟨0xc2211,0xfff0e3f1937c100fc38ffc78770610f19371e1dfe4140f04030610905000,0x0,0x1c7000000180000180000006000006⟩,
⟨0xd2211,0xfff061f1127c100fc187fc58570610f11271615fe4140f04030610905000,0x0,0x1c7009000140000140000006000006⟩,
⟨0xf2211,0xfff061f0107c100fc187fc18170610f01070605fe0040f04030610801000,0x0,0x1c7249000140000140000005000005⟩,
⟨0x33211,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664ff8640fc703c790e19000,0x0,0x209000209000200000008000008⟩,
⟨0x43211,0xfff472f51b3e180fd1cbfd59738710f51b3565cff4540f86038710d15000,0x0,0x7000000209000200000008000008⟩,
⟨0x53211,0xfff470f51a3e180fd1c3fd59538710f51a35654ff4540f86038710d15000,0x0,0x7009000209000200000008000008⟩,
⟨0x63211,0xfff472f4193e180fd1cbfd19338710f4193464cff0440f86038710c11000,0x0,0x7200000209000200000008000008⟩,
⟨0x73211,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f86038710c11000,0x0,0x7209000209000200000008000008⟩,
⟨0xc3211,0xfff062f1133c100fc18bfc58730610f1133161cfe4140f04030610905000,0x0,0x1c7000000187000140000006000006⟩,
⟨0xd3211,0xfff060f1123c100fc183fc58530610f11231614fe4140f04030610905000,0x0,0x1c7009000147000140000006000006⟩,
⟨0xe3211,0xfff062f0113c100fc18bfc18330610f0113060cfe0040f04030610801000,0x0,0x1c7200000185000140000005000005⟩,
⟨0xf3211,0xfff060f0103c100fc183fc18130610f01030604fe0040f04030610801000,0x0,0x1c7209000145000140000005000005⟩,
⟨0x64211,0xffe4d3ec99fa180f934ffb392e8700ec99ece4bff1420e86028700c50800,0x0,0x82000070000001c0000008000008⟩,
⟨0x74211,0xffe451ec18fa180f9147fb190e8700ec18ec643ff1420e86028700c50800,0x0,0x82090070000001c0000008000008⟩,
⟨0x84211,0xffe2cfeb93f9900f8b3ffaf8ee6680eb93ebe3bfe5320e6402668094c800,0x0,0x180000006000000180000007000007⟩,
⟨0x94211,0xffe24deb12f9900f8937fad8ce6680eb12eb633fe5320e6402668094c800,0x0,0x180009006000000180000007000007⟩,
⟨0xa4211,0xffe2cbea91f9100f8b2ffab8ae4680ea91eae2bfe1220e44024680848800,0x0,0x180200005000000180000007000007⟩,
⟨0xb4211,0xffe249ea10f9100f8927fa988e4680ea10ea623fe1220e44024680848800,0x0,0x180209005000000180000007000007⟩,
⟨0xe4211,0xffe0c3e891f8100f830ffa382e0600e891e8e0bfe1020e04020600840800,0x0,0x188200005000000140000005000005⟩,
⟨0xf4211,0xffe041e810f8100f8107fa180e0600e810e8603fe1020e04020600840800,0x0,0x188209005000000140000005000005⟩,
⟨0x55211,0xffe454ed1aba980f9153fb594aa700ed1aad652ff5520ea602a700d54800,0x0,0x80090080090001c0000008000008⟩,
⟨0x65211,0xffe452ec19ba180f914bfb192a8700ec19ac64aff1420e86028700c50800,0x0,0x82000070090001c0000008000008⟩,
⟨0x75211,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e86028700c50800,0x0,0x82090070090001c0000008000008⟩,
⟨0x95211,0xffe24ceb12b9900f8933fad8ca6680eb12ab632fe5320e6402668094c800,0x0,0x180009006009000180000007000007⟩,
⟨0xa5211,0xffe24aea11b9100f892bfa98aa4680ea11aa62afe1220e44024680848800,0x0,0x180200005009000180000007000007⟩,
⟨0xb5211,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e44024680848800,0x0,0x180209005009000180000007000007⟩,
⟨0xc5211,0xffe046e913b8900f811bfa586a2600e913a961afe5120e24022600944800,0x0,0x188000006007000140000007000007⟩,
⟨0xd5211,0xffe044e912b8900f8113fa584a2600e912a9612fe5120e24022600944800,0x0,0x188009006007000140000007000007⟩,
⟨0xe5211,0xffe042e811b8100f810bfa182a0600e811a860afe1020e04020600840800,0x0,0x188200005005000140000005000005⟩,
⟨0xf5211,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e04020600840800,0x0,0x188209005005000140000005000005⟩,
⟨0x66211,0xffe4d3e4997a180f934ff939268700e49964e49ff0400e86028700c10000,0x0,0x72000072000001c0000007000007⟩,
⟨0x76211,0xffe451e4187a180f9147f919068700e41864641ff0400e86028700c10000,0x0,0x72090072000001c0000007000007⟩,
⟨0xa6211,0xffe2cbe29179100f8b2ff8b8a64680e29162e29fe0200e44024680808000,0x0,0x140200005200000180000006000006⟩,
⟨0xb6211,0xffe249e21079100f8927f898864680e21062621fe0200e44024680808000,0x0,0x140209005200000180000006000006⟩,
⟨0xc6211,0xffe0c3e19378100f830ff878660600e19361e19fe4100e04020600904000,0x0,0x147000006180000140000006000006⟩,
⟨0xd6211,0xffe041e11278100f8107f858460600e11261611fe4100e04020600904000,0x0,0x147009006140000140000006000006⟩,
⟨0xe6211,0xffe0c3e09178100f830ff838260600e09160e09fe0000e04020600800000,0x0,0x147200005180000140000005000005⟩,
⟨0xf6211,0xffe041e01078100f8107f818060600e01060601fe0000e04020600800000,0x0,0x147209005140000140000005000005⟩,
⟨0x77211,0xffe450e4183a180f9143f919028700e41824640ff0400e86028700c10000,0x0,0x72090072090001c0000007000007⟩,
⟨0xb7211,0xffe248e21039100f8923f898824680e21022620fe0200e44024680808000,0x0,0x140209005209000180000006000006⟩,
⟨0xc7211,0xffe042e11338100f810bf858620600e11321618fe4100e04020600904000,0x0,0x147000006187000140000006000006⟩,
⟨0xd7211,0xffe040e11238100f8103f858420600e11221610fe4100e04020600904000,0x0,0x147009006147000140000006000006⟩,
⟨0xe7211,0xffe042e01138100f810bf818220600e01120608fe0000e04020600800000,0x0,0x147200005185000140000005000005⟩,
⟨0xf7211,0xffe040e01038100f8103f818020600e01020600fe0000e04020600800000,0x0,0x147209005145000140000005000005⟩,
⟨0xcc211,0xffc087c983f0800f021ff2786c2600c983c9e1bfc5120c20002600144800,0x0,0x1860001860000000c0000005000005⟩,
⟨0xdc211,0xffc005c902f0800f0017f2584c2600c902c9613fc5120c20002600144800,0x0,0x186007186000000080000005000005⟩,
⟨0xec211,0xffc083c881f0000f020ff2382c0600c881c8e0bfc1020c00000600040800,0x0,0x1861801450000000c0000003000003⟩,
⟨0xfc211,0xffc001c800f0000f0007f2180c0600c800c8603fc1020c00000600040800,0x0,0x186187145000000080000003000003⟩,
⟨0xdd211,0xffc004c902b0800f0013f258482600c90289612fc5120c20002600144800,0x0,0x186007186007000080000005000005⟩,
⟨0xed211,0xffc002c801b0000f000bf218280600c8018860afc1020c00000600040800,0x0,0x186140145005000080000003000003⟩,
⟨0xfd211,0xffc000c800b0000f0003f218080600c80088602fc1020c00000600040800,0x0,0x186147145005000080000003000003⟩,
⟨0xee211,0xffc083c08170000f020ff038240600c08140e09fc0000c00000600000000,0x0,0x1451801451800000c0000002000002⟩,
⟨0xfe211,0xffc001c00070000f0007f018040600c00040601fc0000c00000600000000,0x0,0x145185145140000080000002000002⟩,
⟨0x33311,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664ff8640fc703c790e19000,0x0,0x209000209000209000008000008⟩,
⟨0x53311,0xfff470f51a3e180fd1c3fd59538710f51a35654ff4540f86038710d15000,0x0,0x7009000209000209000008000008⟩,
⟨0x63311,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f86038710c11000,0x0,0x7200000209000209000008000008⟩,
⟨0x73311,0xfff470f4183e180fd1c3fd19138710f41834644ff0440f86038710c11000,0x0,0x7209000209000209000008000008⟩,
⟨0xc3311,0xfff060f1123c100fc183fc58530610f11231614fe4140f04030610905000,0x0,0x1c7000000147000147000006000006⟩,
⟨0xd3311,0xfff060f1123c100fc183fc58530610f11231614fe4140f04030610905000,0x0,0x1c7009000147000147000006000006⟩,
⟨0xe3311,0xfff060f0103c100fc183fc18130610f01030604fe0040f04030610801000,0x0,0x1c7200000145000145000005000005⟩,
⟨0xf3311,0xfff060f0103c100fc183fc18130610f01030604fe0040f04030610801000,0x0,0x1c7209000145000145000005000005⟩,
⟨0x65311,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e86028700c50800,0x0,0x82000070090001c9000008000008⟩,
⟨0x75311,0xffe450ec18ba180f9143fb190a8700ec18ac642ff1420e86028700c50800,0x0,0x82090070090001c9000008000008⟩,
⟨0x95311,0xffe24ceb12b9900f8933fad8ca6680eb12ab632fe5320e6402668094c800,0x0,0x180009006009000189000007000007⟩,
⟨0xa5311,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e44024680848800,0x0,0x180200005009000187000007000007⟩,
⟨0xb5311,0xffe248ea10b9100f8923fa988a4680ea10aa622fe1220e44024680848800,0x0,0x180209005009000187000007000007⟩,
⟨0xe5311,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e04020600840800,0x0,0x188200005005000145000005000005⟩,
⟨0xf5311,0xffe040e810b8100f8103fa180a0600e810a8602fe1020e04020600840800,0x0,0x188209005005000145000005000005⟩,
⟨0x66311,0xffe4d0e4983a180f9343f939028700e49824e40ff0400e86028700c10000,0x0,0x72000072000001c7000007000007⟩,
⟨0x76311,0xffe450e4183a180f9143f919028700e41824640ff0400e86028700c10000,0x0,0x72090072000001c7000007000007⟩,
⟨0xa6311,0xffe2c8e29039100f8b23f8b8824680e29022e20fe0200e44024680808000,0x0,0x140200005200000187000006000006⟩,
⟨0xb6311,0xffe248e21039100f8923f898824680e21022620fe0200e44024680808000,0x0,0x140209005200000187000006000006⟩,
⟨0xc6311,0xffe0c0e19238100f8303f878420600e19221e10fe4100e04020600904000,0x0,0x147000006140000147000006000006⟩,
⟨0xd6311,0xffe040e11238100f8103f858420600e11221610fe4100e04020600904000,0x0,0x147009006140000147000006000006⟩,
⟨0xe6311,0xffe0c0e09038100f8303f838020600e09020e00fe0000e04020600800000,0x0,0x147200005140000145000005000005⟩,
⟨0xf6311,0xffe040e01038100f8103f818020600e01020600fe0000e04020600800000,0x0,0x147209005140000145000005000005⟩,
⟨0x77311,0xffe450e4183a180f9143f919028700e41824640ff0400e86028700c10000,0x0,0x72090072090001c7000007000007⟩,
⟨0xb7311,0xffe248e21039100f8923f898824680e21022620fe0200e44024680808000,0x0,0x140209005209000187000006000006⟩,
⟨0xc7311,0xffe040e11238100f8103f858420600e11221610fe4100e04020600904000,0x0,0x147000006147000147000006000006⟩,
⟨0xd7311,0xffe040e11238100f8103f858420600e11221610fe4100e04020600904000,0x0,0x147009006147000147000006000006⟩,
⟨0xe7311,0xffe040e01038100f8103f818020600e01020600fe0000e04020600800000,0x0,0x147200005145000145000005000005⟩,
⟨0xcc311,0xffc084c982b0800f0213f278482600c98289e12fc5120c20002600144800,0x0,0x1860001860000000c7000005000005⟩,
⟨0xdc311,0xffc004c902b0800f0013f258482600c90289612fc5120c20002600144800,0x0,0x186007186000000087000005000005⟩,
⟨0xec311,0xffc080c880b0000f0203f238080600c88088e02fc1020c00000600040800,0x0,0x1861401450000000c5000003000003⟩,
⟨0xfc311,0xffc000c800b0000f0003f218080600c80088602fc1020c00000600040800,0x0,0x186147145000000085000003000003⟩,
⟨0xdd311,0xffc004c902b0800f0013f258482600c90289612fc5120c20002600144800,0x0,0x186007186007000087000005000005⟩,
⟨0xed311,0xffc000c800b0000f0003f218080600c80088602fc1020c00000600040800,0x0,0x186140145005000085000003000003⟩,
⟨0xee311,0xffc080c08030000f0203f038000600c08000e00fc0000c00000600000000,0x0,0x1451401451400000c2000002000002⟩,
⟨0x66611,0xff24d3e4997a180c934ff921268100e49964849ff0400e86028100c10000,0x0,0x71c00071c00071c0000006000006⟩,
⟨0x76611,0xff2451e4187a180c9147f901068100e41864041ff0400e86028100c10000,0x0,0x71c70071c00071c0000006000006⟩,
⟨0xa6611,0xff22cbe09178100c8b2ff8a0a64080e09162829fe0000e04024080800000,0x0,0xc01c0005180005180000005000005⟩,
⟨0xb6611,0xff2249e01078100c8927f880864080e01062021fe0000e04024080800000,0x0,0xc01c7005180005180000005000005⟩,
⟨0xe6611,0xff20c3e09178100c830ff820260000e09160809fe0000e04020000800000,0x0,0xc71c0005140005140000004000004⟩,
⟨0xf6611,0xff2041e01078100c8107f800060000e01060001fe0000e04020000800000,0x0,0xc71c7005140005140000004000004⟩,
⟨0x77611,0xff2450e4183a180c9143f901028100e41824040ff0400e86028100c10000,0x0,0x71c70071c70071c0000006000006⟩,
⟨0xa7611,0xff224ae01138100c892bf880a24080e01122028fe0000e04024080800000,0x0,0x801c0005187005180000005000005⟩,
⟨0xb7611,0xff2248e01038100c8923f880824080e01022020fe0000e04024080800000,0x0,0x801c7005187005180000005000005⟩,
⟨0xe7611,0xff2042e01138100c810bf800220000e01120008fe0000e04020000800000,0x0,0x871c0005145005140000004000004⟩,
⟨0xca611,0xff10a3c18370000c428ff460750010c1835181dfc4100c00010010104000,0x0,0x145000140140005140000004000004⟩,
⟨0xda611,0xff1021c10270000c4087f440550010c10251015fc4100c00010010104000,0x0,0x145007140140005140000004000004⟩,
⟨0xea611,0xff10a3c08170000c428ff420350010c0815080dfc0000c00010010000000,0x0,0x1451800c0140003140000003000003⟩,
⟨0xfa611,0xff1021c00070000c4087f400150010c00050005fc0000c00010010000000,0x0,0x145187080140002140000003000003⟩,
⟨0xbb611,0xff1228c00430040c48a3f480914090c00412024fc8000c01014090200000,0x0,0x1401871401870021c0000005000005⟩,
⟨0xdb611,0xff1020c10230000c4083f440510010c10211014fc4100c00010010104000,0x0,0x145007140147005140000004000004⟩,
⟨0xeb611,0xff1022c00130000c408bf400310010c0011000cfc0000c00010010000000,0x0,0x1451800c0145002140000003000003⟩,
⟨0xee611,0xff0083c08170000c020ff020240000c08140809fc0000c00000000000000,0x0,0xc51400c51400030c0000002000002⟩,
⟨0x33321,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664038640fc703c790e19000,0x0,0x208000208000208000200000008⟩,
⟨0x43321,0xfff470f4183e590fd1c3fd19139730f51a356540365c0f86038710c11000,0x0,0x6000000208000208000200000008⟩,
⟨0x53321,0xfff470f4183e180fd1c3fd19138710f51a35654034540f86038710c11000,0x0,0x6008000208000208000200000008⟩,
⟨0x73321,0xfff470f4183e180fd1c3fd19138710f41834644030440f86038710c11000,0x0,0x6208000208000208000200000008⟩,
⟨0xc3321,0xfff060f0103c510fc183fc18131630f112316140261c0f04030610801000,0x0,0x186000000186000186000140000005⟩,
⟨0xd3321,0xfff060f0103c100fc183fc18130610f11231614024140f04030610801000,0x0,0x186008000146000146000140000005⟩,
⟨0xf3321,0xfff060f0103c100fc183fc18130610f01030604020040f04030610801000,0x0,0x186208000145000145000140000005⟩,
⟨0x54321,0xffe454e4183ab84f9153f91902af04ed1aad652035d30ea602a700c10000,0x0,0x80080070000002080001c0000007⟩,
⟨0x74321,0xffe450e4183a384f9143f919028f04ec18ac642031c30e86028700c10000,0x0,0x82080060000002080001c0000007⟩,
⟨0x84321,0xffe2cce29039f14f8b33f8b8827ea4eb92abe32027bb0e64026680808000,0x0,0x1800000060000001c7000180000006⟩,
⟨0x94321,0xffe24ce21039b04f8933f898826e84eb12ab632025b30e64026680808000,0x0,0x1800080050000001c7000180000006⟩,
⟨0xb4321,0xffe248e21039304f8923f898824e84ea10aa622021a30e44024680808000,0x0,0x1802080040000001c7000180000006⟩,
⟨0xc4321,0xffe0c4e09038f14f8313f838023e24e992a9e120279b0e24022600800000,0x0,0x1880000060000001c7000140000005⟩,
⟨0xd4321,0xffe044e01038b04f8113f818022e04e912a9612025930e24022600800000,0x0,0x188008005000000147000140000005⟩,
⟨0xf4321,0xffe040e01038304f8103f818020e04e810a8602021830e04020600800000,0x0,0x188208004000000145000140000005⟩,
⟨0x55321,0xffe454e4183a980f9153f91902a700ed1aad652035520ea602a700c10000,0x0,0x70080070080001c80001c0000007⟩,
⟨0x65321,0xffe450e4183a590f9143f919029720ec18ac6420334a0e86028700c10000,0x0,0x72000070080002080001c0000007⟩,
⟨0x75321,0xffe450e4183a180f9143f919028700ec18ac642031420e86028700c10000,0x0,0x72080060080001c80001c0000007⟩,
⟨0x95321,0xffe24ce21039900f8933f898826680eb12ab632025320e64026680808000,0x0,0x140008005008000187000180000006⟩,
⟨0xa5321,0xffe248e21039510f8923f8988256a0ea10aa6220232a0e44024680808000,0x0,0x1402000050080001c7000180000006⟩,
⟨0xb5321,0xffe248e21039100f8923f898824680ea10aa622021220e44024680808000,0x0,0x140208004008000187000180000006⟩,
⟨0xc5321,0xffe044e01038d10f8113f818023620e912a96120271a0e24022600800000,0x0,0x147000006006000187000140000005⟩,
⟨0xd5321,0xffe044e01038900f8113f818022600e912a9612025120e24022600800000,0x0,0x147008005006000147000140000005⟩,
⟨0xe5321,0xffe040e01038510f8103f818021620e810a86020230a0e04020600800000,0x0,0x147200005005000185000140000005⟩,
⟨0xf5321,0xffe040e01038100f8103f818020600e810a8602021020e04020600800000,0x0,0x147208004005000145000140000005⟩,
⟨0x77321,0xffe450e4183a180f9143f919028700e41824640030400e86028700c10000,0x0,0x62080062080001c70001c0000007⟩,
⟨0xb7321,0xffe248e21039100f8923f898824680e21022620020200e44024680808000,0x0,0x100208004208000186000180000006⟩,
⟨0xc7321,0xffe040e01038510f8103f818021620e11221610026180e04020600800000,0x0,0x106000006186000186000140000005⟩,
⟨0xd7321,0xffe040e01038100f8103f818020600e11221610024100e04020600800000,0x0,0x106008005146000146000140000005⟩,
⟨0xcc321,0xffc084c08030e14f0213f038003e24c98289e120079b0c20002600000000,0x0,0x1860001860000001450000c0000003⟩,
⟨0xdc321,0xffc004c00030a04f0013f018002e04c90289612005930c20002600000000,0x0,0x1860061450000000c5000080000003⟩,
⟨0xfc321,0xffc000c00030204f0003f018000e04c80088602001830c00000600000000,0x0,0x1861861040000000c3000080000002⟩,
⟨0xdd321,0xffc004c00030800f0013f018002600c90289612005120c20002600000000,0x0,0x145006145006000085000080000003⟩,
⟨0xed321,0xffc000c00030410f0003f018001620c800886020030a0c00000600000000,0x0,0x1451401450050000c3000080000002⟩,
⟨0x77421,0xff2450e4183a183c9143f901028103e478241c003040fe86028100c10000,0x0,0x8208008208006000000180000006⟩,
⟨0x87421,0xff234ae01138533c8d2bf880a250e3e173231b802618fe048240c0800000,0x0,0xc00000071c7006000000180000006⟩,
⟨0x97421,0xff2348e01038123c8d23f8808240c3e172231b002410fe048240c0800000,0x0,0xc00080071c7005000000140000006⟩,
⟨0xb7421,0xff2248e01038103c8923f880824083e070221a002000fe04024080800000,0x0,0xc02080051c7004000000140000005⟩,
⟨0xf7421,0x3f2440000030103c8143f0000201e3c070201f803000f000000000000000,0x0,0x2071c7004104000000000000000000⟩,
⟨0xf8421,0xff1821c0007020fc6087f40015081fc860d818700183fc00210018000000,0x0,0x1c71c70c00000030000000c0000003⟩,
⟨0x99421,0xff1b2cc0043086bc6cb3f4809160dbc9669b1b600d12fc21a160d8200000,0x0,0x180007180007005000000140000006⟩,
⟨0xa9421,0xff1a2ac0053045bc68abf480b150bbc8659a1ae00b0afc01214098200000,0x0,0x1801c0180007004000000180000006⟩,
⟨0xb9421,0xff1a28c0043004bc68a3f48091409bc8649a1a600902fc01214098200000,0x0,0x1801c7180007003000000140000006⟩,
⟨0xe9421,0xff1822c0013041bc608bf40031103bc8619818e0030afc00210018000000,0x0,0x1871c0180005004000000100000003⟩,
⟨0xf9421,0xff1820c0003000bc6083f40011001bc8609818600102fc00210018000000,0x0,0x1871c70c00050030000000c0000003⟩,
⟨0xbb421,0xff1228c00430043c48a3f480914093c064121a400800fc01014090200000,0x0,0x1801c71801c7002000000140000005⟩,
⟨0xdb421,0xff1120c00030023c4483f400110053c1621119400410fc00810050000000,0x0,0x1850071801470030000000c0000004⟩,
⟨0xfb421,0xff1020c00030003c4083f400110013c0601018400000fc00010010000000,0x0,0x1851c70c01450020000000c0000003⟩,
⟨0x55521,0xff2d54e4183a9a8cb553f90102a148ed7aad1d203552cea6a2a148c10000,0x0,0x8008008008008008000180000008⟩,
⟨0x65521,0xff2c50e4183a598cb143f901029128ec78ac1c20334ace86228108c10000,0x0,0x81c0007008007008000180000007⟩,
⟨0x75521,0xff2c50e4183a188cb143f901028108ec78ac1c203142ce86228108c10000,0x0,0x81c8007008007008000180000007⟩,
⟨0x95521,0xff2b4ce01038928cad33f8808260c8e972ab1b202512ce24a260c8800000,0x0,0x140008006007006007000140000006⟩,
⟨0xa5521,0xff2a48e01038518ca923f8808250a8e870aa1a20230ace04224088800000,0x0,0x1401c0005007005007000140000005⟩,
⟨0xb5521,0xff2a48e01038108ca923f880824088e870aa1a202102ce04224088800000,0x0,0x1401c8005007005007000140000005⟩,
⟨0xc5521,0xff2944e01038d38ca513f800023068e972a91920271ace24a22048800000,0x0,0x148000006007006007000100000006⟩,
⟨0xd5521,0xff2944e01038928ca513f800022048e972a919202512ce24a22048800000,0x0,0x148008006007006007000100000006⟩,
⟨0xe5521,0xff2840e01038518ca103f800021028e870a81820230ace04220008800000,0x0,0x1481c0005005005005000100000005⟩,
⟨0xf5521,0xff2840e01038108ca103f800020008e870a818202102ce04220008800000,0x0,0x1481c8005005005005000100000005⟩,
⟨0x76521,0xff2450e4183a384c9143f901028904e478241c0030c1ce86028100c10000,0x0,0x72080071c0007007000180000006⟩,
⟨0x96521,0xff2348e01038324c8d23f8808248c4e172231b002491ce048240c0800000,0x0,0x100008006180005007000140000006⟩,
⟨0xb6521,0xff2248e01038304c8923f880824884e070221a002081ce04024080800000,0x0,0x100208005180005006000140000005⟩,
⟨0xc6521,0xff21c0e09038734c8703f820021864e1f22199002699ce04820040800000,0x0,0x107000006180006006000140000005⟩,
⟨0xd6521,0xff2140e01038324c8503f800020844e1722119002491ce04820040800000,0x0,0x107008006140005006000100000005⟩,
⟨0xf6521,0x9767c000000810489f03d0000209e544300798402081c000000000000000,0x0,0x2492080020c0003004000000000000⟩,
⟨0x77521,0xff2450e4183a180c9143f901028100e478241c003040ce86028100c10000,0x0,0x71c80071c8006007000180000006⟩,
⟨0x97521,0xff2348e01038120c8d23f8808240c0e172231b002410ce048240c0800000,0x0,0xc0008006187005007000140000006⟩,
⟨0xa7521,0xff2248e01038510c8923f8808250a0e070221a002208ce04024080800000,0x0,0xc01c00051c7005006000140000005⟩,
⟨0xb7521,0xff2248e01038100c8923f880824080e070221a002000ce04024080800000,0x0,0xc01c8005187004006000140000005⟩,
⟨0xc7521,0xff2140e01038530c8503f800021060e1722119002618ce04820040800000,0x0,0xc7000006187006006000100000005⟩,
⟨0xd7521,0xff2140e01038120c8503f800020040e1722119002410ce04820040800000,0x0,0xc7008006147005006000100000005⟩,
⟨0xe7521,0xff2040e01038510c8103f800021020e0702018002208ce04020000800000,0x0,0xc71c0005185005005000100000004⟩,
⟨0xc9521,0xff1924c00030c38c6493f400113078c962991960071acc20a12058000000,0x0,0x1860001800070060070000c0000006⟩,
⟨0xd9521,0xff1924c00030828c6493f400112058c9629919600512cc20a12058000000,0x0,0x1860071400070050070000c0000006⟩,
⟨0xe9521,0xff1820c00030418c6083f400111038c860981860030acc00210018000000,0x0,0x1861801000050040050000c0000003⟩,
⟨0xf9521,0xff1820c00030008c6083f400110018c8609818600102cc00210018000000,0x0,0x1861870c00050030050000c0000003⟩,
⟨0xca521,0xff11a0c08030634c4683f420111874c1e21199400699cc00810050000000,0x0,0x145000180180006006000100000004⟩,
⟨0xda521,0xff1120c00030224c4483f400110854c1621119400491cc00810050000000,0x0,0x1450071401400040060000c0000004⟩,
⟨0xfa521,0xff1020c00030204c4083f400110814c0601018400081cc00010010000000,0x0,0x1451c70c01400030050000c0000003⟩,
⟨0xbb521,0xff1228c00430040c48a3f480914090c064121a400800cc01014090200000,0x0,0x140187140187002007000140000005⟩,
⟨0xcb521,0xff1120c00030430c4483f400111070c1621119400618cc00810050000000,0x0,0x1450001801870030060000c0000004⟩,
⟨0xdb521,0xff1120c00030020c4483f400110050c1621119400410cc00810050000000,0x0,0x1450071401470030060000c0000004⟩,
⟨0xeb521,0xff1020c00030410c4083f400111030c0601018400208cc00010010000000,0x0,0x1451801001850030050000c0000003⟩,
⟨0xcc521,0xff0984c08030e3cc2613f02000386cc9e2899920079bcc20a02048000000,0x0,0x1860001860000060050000c0000005⟩,
⟨0xdc521,0xff0904c00030a2cc2413f00000284cc9628919200593cc20a02048000000,0x0,0x186007146000006005000080000005⟩,
⟨0xec521,0xff0880c0803061cc2203f02000182cc8e0889820038bcc00200008000000,0x0,0x1861801050000060030000c0000003⟩,
⟨0xfc521,0xff0800c0003020cc2003f00000080cc8608818200183cc00200008000000,0x0,0x1861870c5000003003000080000003⟩,
⟨0xdd521,0xff0904c00030828c2413f000002048c9628919200512cc20a02048000000,0x0,0x146007146007005005000080000005⟩,
⟨0xed521,0xff0800c00030418c2003f000001028c860881820030acc00200008000000,0x0,0x146140105005004003000080000003⟩,
⟨0xee521,0xff0080c08030614c0203f020001824c0e00098000289cc00000000000000,0x0,0x1051801051800050020000c0000002⟩,
⟨0xc7721,0xff2040e01038510c8103f800021020e11221010026180e04020000800000,0x0,0x86000006186006186000100000004⟩,
⟨0xcb721,0xff1020c00030410c4083f400111030c10211014006180c00010010000000,0x0,0x1040000c01860031860000c0000003⟩,
⟨0xcc721,0xff0084c08030e14c0213f020003824c982898120079b0c20002000000000,0x0,0xc60000c60000061450000c0000003⟩,
⟨0xdc721,0xff0004c00030a04c0013f000002804c90289012005930c20002000000000,0x0,0xc60060c50000060c5000080000003⟩,
⟨0xccc21,0xfc0987008140e3f0261ff02024386f09e3c999b0079bf020a02048000000,0x0,0x186000186000186000000100000004⟩,
⟨0xdcc21,0xfc0905000040a2f02417f00004284f0962c919300593f020a02048000000,0x0,0x186005186000186000000080000004⟩,
⟨0xfcc21,0xfc080100004020f02007f00004080f0860c818300183f000200008000000,0x0,0x1861450c30000c3000000080000002⟩,
⟨0xddc21,0xfc090400000082b02413f00000204b09628919200512f020a02048000000,0x0,0x186005186005145000000000000004⟩,
⟨0xedc21,0xfc080200010041b0200bf00020102b08618818a0030af000200008000000,0x0,0x1860c0186003104000000080000002⟩,
⟨0x33331,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664038640fc703c790e19000,0x0,0x208000208000208000208000008⟩,
⟨0x53331,0xfff470f4183e180fd1c3fd19138710f51a35654034540f86038710c11000,0x0,0x6008000208000208000208000008⟩,
⟨0x63331,0xfff470f4183e180fd1c3fd19138710f41834644030440f86038710c11000,0x0,0x6200000208000208000208000008⟩,
⟨0x73331,0xfff470f4183e180fd1c3fd19138710f41834644030440f86038710c11000,0x0,0x6208000208000208000208000008⟩,
⟨0xc3331,0xfff060f0103c100fc183fc18130610f11231614024140f04030610801000,0x0,0x186000000146000146000146000005⟩,
⟨0xd3331,0xfff060f0103c100fc183fc18130610f11231614024140f04030610801000,0x0,0x186008000146000146000146000005⟩,
⟨0xe3331,0xfff060f0103c100fc183fc18130610f01030604020040f04030610801000,0x0,0x186200000145000145000145000005⟩,
⟨0x55331,0xffe454e4183a980f9153f91902a700ed1aad652035520ea602a700c10000,0x0,0x70080070080001c80001c8000007⟩,
⟨0x65331,0xffe450e4183a180f9143f919028700ec18ac642031420e86028700c10000,0x0,0x72000060080001c80001c8000007⟩,
⟨0x75331,0xffe450e4183a180f9143f919028700ec18ac642031420e86028700c10000,0x0,0x72080060080001c80001c8000007⟩,
⟨0x95331,0xffe24ce21039900f8933f898826680eb12ab632025320e64026680808000,0x0,0x140008005008000187000187000006⟩,
⟨0xa5331,0xffe248e21039100f8923f898824680ea10aa622021220e44024680808000,0x0,0x140200004008000187000187000006⟩,
⟨0xb5331,0xffe248e21039100f8923f898824680ea10aa622021220e44024680808000,0x0,0x140208004008000187000187000006⟩,
⟨0xc5331,0xffe044e01038900f8113f818022600e912a9612025120e24022600800000,0x0,0x147000005006000147000147000005⟩,
⟨0xd5331,0xffe044e01038900f8113f818022600e912a9612025120e24022600800000,0x0,0x147008005006000147000147000005⟩,
⟨0xe5331,0xffe040e01038100f8103f818020600e810a8602021020e04020600800000,0x0,0x147200004005000145000145000005⟩,
⟨0x66331,0xffe4d0e4983a180f9343f939028700e49824e40030400e86028700c10000,0x0,0x62000062000001c70001c7000007⟩,
⟨0x76331,0xffe450e4183a180f9143f919028700e41824640030400e86028700c10000,0x0,0x62080062000001c70001c7000007⟩,
⟨0xa6331,0xffe2c8e29039100f8b23f8b8824680e29022e20020200e44024680808000,0x0,0x100200004200000186000186000006⟩,
⟨0xb6331,0xffe248e21039100f8923f898824680e21022620020200e44024680808000,0x0,0x100208004200000186000186000006⟩,
⟨0xc6331,0xffe0c0e09038100f8303f838020600e19221e10024100e04020600800000,0x0,0x106000005140000146000146000005⟩,
⟨0xd6331,0xffe040e01038100f8103f818020600e11221610024100e04020600800000,0x0,0x106008005140000146000146000005⟩,
⟨0xe6331,0xffe0c0e09038100f8303f838020600e09020e00020000e04020600800000,0x0,0x106200004140000145000145000005⟩,
⟨0xc7331,0xffe040e01038100f8103f818020600e11221610024100e04020600800000,0x0,0x106000005146000146000146000005⟩,
⟨0xcc331,0xffc084c08030800f0213f038002600c98289e12005120c20002600000000,0x0,0x1450001450000000c50000c5000003⟩,
⟨0xdc331,0xffc004c00030800f0013f018002600c90289612005120c20002600000000,0x0,0x145006145000000085000085000003⟩,
⟨0xec331,0xffc080c08030000f0203f038000600c88088e02001020c00000600000000,0x0,0x1451401040000000c30000c3000002⟩,
⟨0x66531,0xff24d0e4983a180c9343f921028100e4f8249c003040ce86028100c10000,0x0,0x71c00071c00070070001c7000006⟩,
⟨0x76531,0xff2450e4183a180c9143f901028100e478241c003040ce86028100c10000,0x0,0x71c80071c0006007000187000006⟩,
⟨0x96531,0xff2348e01038120c8d23f8808240c0e172231b002410ce048240c0800000,0x0,0xc0008006180005007000147000006⟩,
⟨0xa6531,0xff22c8e09038100c8b23f8a0824080e0f0229a002000ce04024080800000,0x0,0xc01c0005180005006000186000005⟩,
⟨0xb6531,0xff2248e01038100c8923f880824080e070221a002000ce04024080800000,0x0,0xc01c8005180004006000146000005⟩,
⟨0xe6531,0xff20c0e09038100c8303f820020000e0f02098002000ce04020000800000,0x0,0xc71c0005140005005000145000004⟩,
⟨0x97531,0xff2348e01038120c8d23f8808240c0e172231b002410ce048240c0800000,0x0,0xc0008006187005007000147000006⟩,
⟨0xa7531,0xff2248e01038100c8923f880824080e070221a002000ce04024080800000,0x0,0xc01c0005187004006000146000005⟩,
⟨0xe9531,0xff1820c00030008c6083f400110018c8609818600102cc00210018000000,0x0,0x1861800c00050030050000c5000003⟩,
⟨0xaa531,0xff12a8c08430040c4aa3f4a0914090c0e4129a400800cc01014090200000,0x0,0x140180140180003007000145000005⟩,
⟨0xba531,0xff1228c00430040c48a3f480914090c064121a400800cc01014090200000,0x0,0x140187140180002007000145000005⟩,
⟨0xca531,0xff11a0c08030020c4683f420110050c1e21199400410cc00810050000000,0x0,0x145000140140004006000106000004⟩,
⟨0xda531,0xff1120c00030020c4483f400110050c1621119400410cc00810050000000,0x0,0x1450071401400030060000c6000004⟩,
⟨0xea531,0xff10a0c08030000c4283f420110010c0e01098400000cc00010010000000,0x0,0x1451800c0140003005000103000003⟩,
⟨0x66631,0xff24d3e4997a180c934ff921268100e49964849030400e86028100c10000,0x0,0x71c00071c00071c0000206000006⟩,
⟨0x76631,0xff2451e4187a180c9147f901068100e41864041030400e86028100c10000,0x0,0x71c70061c00061c00001c6000006⟩,
⟨0xa6631,0xff22cbe09178100c8b2ff8a0a64080e09162829020000e04024080800000,0x0,0xc01c0005180005180000185000005⟩,
⟨0xb6631,0xff2249e01078100c8927f880864080e01062021020000e04024080800000,0x0,0xc01c7004180004180000145000005⟩,
⟨0xc6631,0xff20c3e09178100c830ff820260000e19361819024100e04020000800000,0x0,0xc7000006140006140000185000004⟩,
⟨0xd6631,0xff2041e01078100c8107f800060000e11261011024100e04020000800000,0x0,0xc7007005140005140000145000004⟩,
⟨0xe6631,0xff20c3e09178100c830ff820260000e09160809020000e04020000800000,0x0,0xc71c0005140005140000184000004⟩,
⟨0xa7631,0xff224ae01138100c892bf880a24080e01122028020000e04024080800000,0x0,0x801c0005186004180000185000005⟩,
⟨0xc7631,0xff2042e01138100c810bf800220000e11321018024100e04020000800000,0x0,0x86000006146005140000145000004⟩,
⟨0xca631,0xff10a3c08170000c428ff420350010c1835181d004100c00010010000000,0x0,0x145000100140004140000184000003⟩,
⟨0xda631,0xff1021c00070000c4087f400150010c10251015004100c00010010000000,0x0,0x1450060c01400031400000c4000003⟩,
⟨0xea631,0xff10a3c08170000c428ff420350010c0815080d000000c00010010000000,0x0,0x1451800c0140003140000183000003⟩,
⟨0xcb631,0xff1022c00130000c408bf400310010c1031101c004100c00010010000000,0x0,0x104000100146003140000104000003⟩,
⟨0xcc631,0xff0087c08170800c021ff020242000c983c981b005120c20002000000000,0x0,0x1060001060000050c0000145000003⟩,
⟨0xdc631,0xff0005c00070800c0017f000042000c902c9013005120c20002000000000,0x0,0x1060060c50000050800000c5000003⟩,
⟨0xec631,0xff0083c08170000c020ff020240000c881c880b001020c00000000000000,0x0,0x1061400c50000040c0000143000002⟩,
⟨0xcc731,0xff0084c08030800c0213f020002000c98289812005120c20002000000000,0x0,0xc50000c50000050c50000c5000003⟩,
⟨0xccc31,0xfc09870081408280261ff02024204809e3c999b00512c020a02048000000,0x0,0x145000145000145000000106000004⟩,
⟨0xdcc31,0xfc090500004082802417f0000420480962c919300512c020a02048000000,0x0,0x145005145000145000000086000004⟩,
⟨0xecc31,0xfc08830081400080220ff02024000808e1c898b00102c000200008000000,0x0,0x1450c0104000104000000104000002⟩,
⟨0x66661,0xff24d3e4997a797c934c0921269927e49964849032c93e86028100c10000,0x0,0x8200008200008200008200000006⟩,
⟨0x76661,0xff2451e4187a387c91440901068907e41864041030c13e86028100c10000,0x0,0x82060071c00071c00071c0000006⟩,
⟨0xa6661,0xff20c3e09178717c8b2c08a0a658a7e09160809022893e04020000800000,0x0,0x100200006180006180006180000004⟩,
⟨0xb6661,0xff2041e01078307c89240880864887e01060001020813e04020000800000,0x0,0x100206005140005140005140000004⟩,
⟨0xe6661,0xff20c3e09178717c830c0820261827e09160809022893e04020000800000,0x0,0x108200006180006180006180000004⟩,
⟨0xa7661,0xff2042e01138513c89280880a250a3e01120008022083e04020000800000,0x0,0x801c0006185005180005180000004⟩,
⟨0xaa661,0xff0083c08570657c4aac04a0b558b7c0854080900a893c01000000200000,0x0,0x140180140180005180005180000003⟩,
⟨0xba661,0xff0001c00470247c48a40480954897c00440001008813c01000000200000,0x0,0x1401850c0140003180003180000003⟩,
⟨0xca661,0xff0083c08170617c428c0420351837c18341819006993c00000000000000,0x0,0x146000140180006180006180000002⟩,
⟨0xda661,0xff0001c00070207c40840400150817c10241011004913c00000000000000,0x0,0x1460050c01400040c00040c0000002⟩,
⟨0xea661,0xff0083c08170617c428c0420351837c08140809002893c00000000000000,0x0,0x146180100180005180005180000002⟩,
⟨0xca761,0xff0080c08030614c42800420111834c18201810006990c00000000000000,0x0,0xc50000c0140006184004100000002⟩,
⟨0xeca61,0xfc00830081406173020c0038241e270881c880b0038b3000000000000000,0x0,0x186180145000140140005140000000⟩,
⟨0x33333,0xfff678f61c3f1c0fd9e3fd9993c790f61c36664038640fc703c790e19000,0x0,0x208000208000208000208000208⟩,
⟨0x53333,0xfff470f4183e180fd1c3fd19138710f41834644030440f86038710c11000,0x0,0x6008000208000208000208000208⟩,
⟨0xc3333,0xfff060f0103c100fc183fc18130610f01030604020040f04030610801000,0x0,0x186000000145000145000145000145⟩,
⟨0x55333,0xffe454e4183a980f9153f91902a700e41824640030400ea602a700c10000,0x0,0x60080060080001c70001c70001c7⟩,
⟨0x65333,0xffe450e4183a180f9143f919028700e41824640030400e86028700c10000,0x0,0x62000060080001c70001c70001c7⟩,
⟨0x95333,0xffe24ce21039900f8933f898826680e21022620020200e64026680808000,0x0,0x100008004008000186000186000186⟩,
⟨0xa5333,0xffe248e21039100f8923f898824680e21022620020200e44024680808000,0x0,0x100200004008000186000186000186⟩,
⟨0xc5333,0xffe044e01038900f8113f818022600e01020600020000e24022600800000,0x0,0x106000004005000145000145000145⟩,
⟨0xcc333,0xffc084c08030800f0213f038002600c08000e00000000c20002600000000,0x0,0x1040001040000000c30000c30000c3⟩,
⟨0x65533,0xff2c50e4183a188cb143f901028108e41824040030400e86228108c10000,0x0,0x71c0006007006007000187000187⟩,
⟨0x95533,0xff2b4ce01038928cad33f8808260c8e01022020020000e24a260c8800000,0x0,0xc0007005006005006000146000146⟩,
⟨0xa5533,0xff2a48e01038108ca923f880824088e01022020020000e04224088800000,0x0,0xc01c0004006004006000145000145⟩,
⟨0x96533,0xff2348e01038120c8d23f8808240c0e01022020020000e048240c0800000,0x0,0x80007005180004006000146000146⟩,
⟨0xc6533,0xff21c0e09038120c8703f820020040e09020800020000e04820040800000,0x0,0x86000005140005005000145000145⟩,
⟨0xc9533,0xff1924c00030828c6493f400112058c00010004000000c20a12058000000,0x0,0x1450000c00050030050000c60000c6⟩,
⟨0xca533,0xff11a0c08030020c4683f420110050c08010804000000c00810050000000,0x0,0x1040000c0140003005000104000104⟩,
⟨0xcc533,0xff0984c08030828c2613f020002048c08000800000000c20a02048000000,0x0,0xc50000c50000030030000c50000c5⟩,
⟨0xa9653,0xff0002c805b0040c48a80680b94090c00500008008000c01000000240800,0x0,0xc01400c0005003140003005000104⟩]

def peak (b : Bill) := ((List.range 20).filter fun h => b.support.testBit h).foldl (fun z h => max z (capacity b h)) 0
def bank (v : V) : List Nat := (catalogue[heading v]!).toList
def check (j : Fin 605) : Bool :=
  let b := bills[j.val]!
  let t := sites ⟨j.val+1,by omega⟩
  let fee := fun h : V => capacity b (heading h)
  let top := peak b
  decide (∀ h : V, h∈t → fee h ≤ top ∧ (bank h).all (fun m =>
    decide (fast (m &&& b.first) + fast (m &&& b.second) ≤ fee h))=true) &&
  decide ((∑ h ∈ t,fee h) + (10-t.card)*top < fast b.first + fast b.second)

theorem certifyBill (t : Finset V) (score : Nat → Nat) (fee : V → Nat)
    (top mass : Nat)
    (ok : (decide (∀ h : V, h ∈ t → fee h ≤ top ∧
       (bank h).all (fun m => decide (score m ≤ fee h)) = true) &&
       decide ((∑ h ∈ t,fee h) + (10-t.card)*top < mass)) = true) :
    (∀ h ∈ t,fee h ≤ top) ∧ (∀ h ∈ t,∀ m ∈ bank h, score m ≤ fee h) ∧
    ((∑ h ∈ t,fee h) + (10-t.card)*top < mass) := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
  have hh : ∀ h : V, h ∈ t → fee h ≤ top ∧
      (bank h).all (fun m => decide (score m ≤ fee h)) = true :=
    of_decide_eq_true hl
  refine ⟨fun h ht => (hh h ht).1, ?_, of_decide_eq_true hr⟩
  intro h ht m hm
  exact of_decide_eq_true ((List.all_eq_true.mp (hh h ht).2) m hm)

theorem fromCheck (j : Fin 605) (ok : check j = true) :
    Priced 10 (sites ⟨j.val+1,by omega⟩) := by
  let b := bills[j.val]!
  let t := sites ⟨j.val+1,by omega⟩
  let fee := fun h : V => capacity b (heading h)
  let score := fun m : Nat => fast (m &&& b.first) + fast (m &&& b.second)
  obtain ⟨upper,cap,strict⟩ := certifyBill t score fee (peak b)
    (fast b.first + fast b.second) ok
  exact Prices.physicalPrices 10 t bank b.first b.second (peak b) fee
    upper Indexed.physicalMenu cap strict
theorem emptyPrice : Priced 10 ∅ := by
  refine ⟨fun _ => 1,fun _ => 0,0,by simp,by simp,?_⟩
  simp [NineBoard.total]
theorem sizeDispatch : ∀ i : Idx, i.val=0 ∨ i.val≤605 ∨ 10<(sites i).card := by decide +kernel
theorem zeroSite : sites 0=∅ := by decide +kernel
theorem lower (computed : ∀ j : Fin 605, check j = true)
    {cs : List (PEqualNP.ProofComplexity.Clause V)}
    (run : PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP 5 4) cs) (last : ∅∈cs) :
    11 ≤ cs.length := by
  by_contra bad
  obtain ⟨t,small,refute⟩ := physical run last (show cs.length≤10 by omega)
  obtain ⟨i,r,c,ident⟩ := PHP54Orbit.complete t (by omega)
  have eq := identCard ident
  have priced : Priced 10 (sites i) := by
    by_cases iz : i.val=0
    · have e : i=0 := Fin.ext iz
      rw [e,zeroSite]
      exact emptyPrice
    · rcases sizeDispatch i with no|good|large
      · exact False.elim (iz no)
      · let j : Fin 605 := ⟨i.val-1,by omega⟩
        have e : (⟨j.val+1,by omega⟩ : Idx) = i := by
          apply Fin.ext
          change i.val-1+1=i.val
          omega
        rw [←e]
        exact fromCheck j (computed j)
      · omega
  apply refute
  apply PricingTransport.pullPrice r.symm c.symm t (sites i) ?_ 10 priced
  rintro ⟨p,h⟩
  simpa [ChartSymmetry.cell] using (ident (r.symm p) (c.symm h)).symm
theorem pg0 : ∀ u : Fin 8, check ⟨min 604 (0*8+u.val),by omega⟩=true := by decide +kernel
theorem pg1 : ∀ u : Fin 8, check ⟨min 604 (1*8+u.val),by omega⟩=true := by decide +kernel
theorem pg2 : ∀ u : Fin 8, check ⟨min 604 (2*8+u.val),by omega⟩=true := by decide +kernel
theorem pg3 : ∀ u : Fin 8, check ⟨min 604 (3*8+u.val),by omega⟩=true := by decide +kernel
theorem pg4 : ∀ u : Fin 8, check ⟨min 604 (4*8+u.val),by omega⟩=true := by decide +kernel
theorem pg5 : ∀ u : Fin 8, check ⟨min 604 (5*8+u.val),by omega⟩=true := by decide +kernel
theorem pg6 : ∀ u : Fin 8, check ⟨min 604 (6*8+u.val),by omega⟩=true := by decide +kernel
theorem pg7 : ∀ u : Fin 8, check ⟨min 604 (7*8+u.val),by omega⟩=true := by decide +kernel
theorem pg8 : ∀ u : Fin 8, check ⟨min 604 (8*8+u.val),by omega⟩=true := by decide +kernel
theorem pg9 : ∀ u : Fin 8, check ⟨min 604 (9*8+u.val),by omega⟩=true := by decide +kernel
theorem pg10 : ∀ u : Fin 8, check ⟨min 604 (10*8+u.val),by omega⟩=true := by decide +kernel
theorem pg11 : ∀ u : Fin 8, check ⟨min 604 (11*8+u.val),by omega⟩=true := by decide +kernel
theorem pg12 : ∀ u : Fin 8, check ⟨min 604 (12*8+u.val),by omega⟩=true := by decide +kernel
theorem pg13 : ∀ u : Fin 8, check ⟨min 604 (13*8+u.val),by omega⟩=true := by decide +kernel
theorem pg14 : ∀ u : Fin 8, check ⟨min 604 (14*8+u.val),by omega⟩=true := by decide +kernel
theorem pg15 : ∀ u : Fin 8, check ⟨min 604 (15*8+u.val),by omega⟩=true := by decide +kernel
theorem pg16 : ∀ u : Fin 8, check ⟨min 604 (16*8+u.val),by omega⟩=true := by decide +kernel
theorem pg17 : ∀ u : Fin 8, check ⟨min 604 (17*8+u.val),by omega⟩=true := by decide +kernel
theorem pg18 : ∀ u : Fin 8, check ⟨min 604 (18*8+u.val),by omega⟩=true := by decide +kernel
theorem pg19 : ∀ u : Fin 8, check ⟨min 604 (19*8+u.val),by omega⟩=true := by decide +kernel
theorem pg20 : ∀ u : Fin 8, check ⟨min 604 (20*8+u.val),by omega⟩=true := by decide +kernel
theorem pg21 : ∀ u : Fin 8, check ⟨min 604 (21*8+u.val),by omega⟩=true := by decide +kernel
theorem pg22 : ∀ u : Fin 8, check ⟨min 604 (22*8+u.val),by omega⟩=true := by decide +kernel
theorem pg23 : ∀ u : Fin 8, check ⟨min 604 (23*8+u.val),by omega⟩=true := by decide +kernel
theorem pg24 : ∀ u : Fin 8, check ⟨min 604 (24*8+u.val),by omega⟩=true := by decide +kernel
theorem pg25 : ∀ u : Fin 8, check ⟨min 604 (25*8+u.val),by omega⟩=true := by decide +kernel
theorem pg26 : ∀ u : Fin 8, check ⟨min 604 (26*8+u.val),by omega⟩=true := by decide +kernel
theorem pg27 : ∀ u : Fin 8, check ⟨min 604 (27*8+u.val),by omega⟩=true := by decide +kernel
theorem pg28 : ∀ u : Fin 8, check ⟨min 604 (28*8+u.val),by omega⟩=true := by decide +kernel
theorem pg29 : ∀ u : Fin 8, check ⟨min 604 (29*8+u.val),by omega⟩=true := by decide +kernel
theorem pg30 : ∀ u : Fin 8, check ⟨min 604 (30*8+u.val),by omega⟩=true := by decide +kernel
theorem pg31 : ∀ u : Fin 8, check ⟨min 604 (31*8+u.val),by omega⟩=true := by decide +kernel
theorem pg32 : ∀ u : Fin 8, check ⟨min 604 (32*8+u.val),by omega⟩=true := by decide +kernel
theorem pg33 : ∀ u : Fin 8, check ⟨min 604 (33*8+u.val),by omega⟩=true := by decide +kernel
theorem pg34 : ∀ u : Fin 8, check ⟨min 604 (34*8+u.val),by omega⟩=true := by decide +kernel
theorem pg35 : ∀ u : Fin 8, check ⟨min 604 (35*8+u.val),by omega⟩=true := by decide +kernel
theorem pg36 : ∀ u : Fin 8, check ⟨min 604 (36*8+u.val),by omega⟩=true := by decide +kernel
theorem pg37 : ∀ u : Fin 8, check ⟨min 604 (37*8+u.val),by omega⟩=true := by decide +kernel
theorem pg38 : ∀ u : Fin 8, check ⟨min 604 (38*8+u.val),by omega⟩=true := by decide +kernel
theorem pg39 : ∀ u : Fin 8, check ⟨min 604 (39*8+u.val),by omega⟩=true := by decide +kernel
theorem pg40 : ∀ u : Fin 8, check ⟨min 604 (40*8+u.val),by omega⟩=true := by decide +kernel
theorem pg41 : ∀ u : Fin 8, check ⟨min 604 (41*8+u.val),by omega⟩=true := by decide +kernel
theorem pg42 : ∀ u : Fin 8, check ⟨min 604 (42*8+u.val),by omega⟩=true := by decide +kernel
theorem pg43 : ∀ u : Fin 8, check ⟨min 604 (43*8+u.val),by omega⟩=true := by decide +kernel
theorem pg44 : ∀ u : Fin 8, check ⟨min 604 (44*8+u.val),by omega⟩=true := by decide +kernel
theorem pg45 : ∀ u : Fin 8, check ⟨min 604 (45*8+u.val),by omega⟩=true := by decide +kernel
theorem pg46 : ∀ u : Fin 8, check ⟨min 604 (46*8+u.val),by omega⟩=true := by decide +kernel
theorem pg47 : ∀ u : Fin 8, check ⟨min 604 (47*8+u.val),by omega⟩=true := by decide +kernel
theorem pg48 : ∀ u : Fin 8, check ⟨min 604 (48*8+u.val),by omega⟩=true := by decide +kernel
theorem pg49 : ∀ u : Fin 8, check ⟨min 604 (49*8+u.val),by omega⟩=true := by decide +kernel
theorem pg50 : ∀ u : Fin 8, check ⟨min 604 (50*8+u.val),by omega⟩=true := by decide +kernel
theorem pg51 : ∀ u : Fin 8, check ⟨min 604 (51*8+u.val),by omega⟩=true := by decide +kernel
theorem pg52 : ∀ u : Fin 8, check ⟨min 604 (52*8+u.val),by omega⟩=true := by decide +kernel
theorem pg53 : ∀ u : Fin 8, check ⟨min 604 (53*8+u.val),by omega⟩=true := by decide +kernel
theorem pg54 : ∀ u : Fin 8, check ⟨min 604 (54*8+u.val),by omega⟩=true := by decide +kernel
theorem pg55 : ∀ u : Fin 8, check ⟨min 604 (55*8+u.val),by omega⟩=true := by decide +kernel
theorem pg56 : ∀ u : Fin 8, check ⟨min 604 (56*8+u.val),by omega⟩=true := by decide +kernel
theorem pg57 : ∀ u : Fin 8, check ⟨min 604 (57*8+u.val),by omega⟩=true := by decide +kernel
theorem pg58 : ∀ u : Fin 8, check ⟨min 604 (58*8+u.val),by omega⟩=true := by decide +kernel
theorem pg59 : ∀ u : Fin 8, check ⟨min 604 (59*8+u.val),by omega⟩=true := by decide +kernel
theorem pg60 : ∀ u : Fin 8, check ⟨min 604 (60*8+u.val),by omega⟩=true := by decide +kernel
theorem pg61 : ∀ u : Fin 8, check ⟨min 604 (61*8+u.val),by omega⟩=true := by decide +kernel
theorem pg62 : ∀ u : Fin 8, check ⟨min 604 (62*8+u.val),by omega⟩=true := by decide +kernel
theorem pg63 : ∀ u : Fin 8, check ⟨min 604 (63*8+u.val),by omega⟩=true := by decide +kernel
theorem pg64 : ∀ u : Fin 8, check ⟨min 604 (64*8+u.val),by omega⟩=true := by decide +kernel
theorem pg65 : ∀ u : Fin 8, check ⟨min 604 (65*8+u.val),by omega⟩=true := by decide +kernel
theorem pg66 : ∀ u : Fin 8, check ⟨min 604 (66*8+u.val),by omega⟩=true := by decide +kernel
theorem pg67 : ∀ u : Fin 8, check ⟨min 604 (67*8+u.val),by omega⟩=true := by decide +kernel
theorem pg68 : ∀ u : Fin 8, check ⟨min 604 (68*8+u.val),by omega⟩=true := by decide +kernel
theorem pg69 : ∀ u : Fin 8, check ⟨min 604 (69*8+u.val),by omega⟩=true := by decide +kernel
theorem pg70 : ∀ u : Fin 8, check ⟨min 604 (70*8+u.val),by omega⟩=true := by decide +kernel
theorem pg71 : ∀ u : Fin 8, check ⟨min 604 (71*8+u.val),by omega⟩=true := by decide +kernel
theorem pg72 : ∀ u : Fin 8, check ⟨min 604 (72*8+u.val),by omega⟩=true := by decide +kernel
theorem pg73 : ∀ u : Fin 8, check ⟨min 604 (73*8+u.val),by omega⟩=true := by decide +kernel
theorem pg74 : ∀ u : Fin 8, check ⟨min 604 (74*8+u.val),by omega⟩=true := by decide +kernel
theorem pg75 : ∀ u : Fin 8, check ⟨min 604 (75*8+u.val),by omega⟩=true := by decide +kernel
theorem pages (n : Fin 76) : ∀ u : Fin 8, check ⟨min 604 (n.val*8+u.val),by omega⟩=true := by
  fin_cases n
  · exact pg0
  · exact pg1
  · exact pg2
  · exact pg3
  · exact pg4
  · exact pg5
  · exact pg6
  · exact pg7
  · exact pg8
  · exact pg9
  · exact pg10
  · exact pg11
  · exact pg12
  · exact pg13
  · exact pg14
  · exact pg15
  · exact pg16
  · exact pg17
  · exact pg18
  · exact pg19
  · exact pg20
  · exact pg21
  · exact pg22
  · exact pg23
  · exact pg24
  · exact pg25
  · exact pg26
  · exact pg27
  · exact pg28
  · exact pg29
  · exact pg30
  · exact pg31
  · exact pg32
  · exact pg33
  · exact pg34
  · exact pg35
  · exact pg36
  · exact pg37
  · exact pg38
  · exact pg39
  · exact pg40
  · exact pg41
  · exact pg42
  · exact pg43
  · exact pg44
  · exact pg45
  · exact pg46
  · exact pg47
  · exact pg48
  · exact pg49
  · exact pg50
  · exact pg51
  · exact pg52
  · exact pg53
  · exact pg54
  · exact pg55
  · exact pg56
  · exact pg57
  · exact pg58
  · exact pg59
  · exact pg60
  · exact pg61
  · exact pg62
  · exact pg63
  · exact pg64
  · exact pg65
  · exact pg66
  · exact pg67
  · exact pg68
  · exact pg69
  · exact pg70
  · exact pg71
  · exact pg72
  · exact pg73
  · exact pg74
  · exact pg75

theorem allChecks (j : Fin 605) : check j=true := by
  let n : Fin 76 := ⟨j.val/8,by omega⟩
  let u : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have e : (⟨min 604 (n.val*8+u.val),by omega⟩ : Fin 605) = j := by
    apply Fin.ext
    dsimp [n,u]
    omega
  rw [←e]
  exact pages n u
theorem unrestricted {cs : List (PEqualNP.ProofComplexity.Clause V)}
    (run : PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP 5 4) cs) (last : ∅∈cs) :
    11 ≤ cs.length := lower allChecks run last
end PEqualNP.Outside.L_meta_9246.TenFloor
