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
  simpa only [←eq,Finset.sum_map]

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
