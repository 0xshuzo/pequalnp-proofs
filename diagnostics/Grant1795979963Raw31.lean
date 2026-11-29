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
namespace PEqualNP.Outside.L_meta_9471.CountNine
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

theorem heads (imm : CH → Finset X) (col : CH → Fin 5) (cs : List CH)
    (per : ∀ c∈cs,(imm c).card ≤ 120)
    (overlap : ∀ c∈cs,∀ d∈cs,col c=col d → 24 ≤ (imm c ∩ imm d).card) :
    (unions imm cs).card ≤ 96*cs.length + 24*((cs.map col).toFinset.card) := by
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

end PEqualNP.Outside.L_meta_9471.CountNine
namespace PEqualNP.Outside.L_meta_9471.NineBoard
abbrev P := Fin 6
abbrev H := Fin 5
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 5).all fun h => (List.finRange 6).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 6).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3),(4,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
theorem total : U.card=1800 := by decide +kernel
theorem immediate : (imm (0,0)).card=120 := by decide +kernel
theorem collision : (imm (0,0) ∩ imm (1,0)).card=24 := by decide +kernel
theorem beyond : (S canonical \ imm (0,0)).card=33 := by decide +kernel
end PEqualNP.Outside.L_meta_9471.NineBoard
namespace PEqualNP.Outside.L_meta_9471.NineAssembly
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
end PEqualNP.Outside.L_meta_9471.NineAssembly
namespace PEqualNP.Outside.L_meta_9471.ChartSymmetry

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

abbrev P := Fin 6
abbrev H := Fin 5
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
end PEqualNP.Outside.L_meta_9471.ChartSymmetry
namespace PEqualNP.Outside.L_meta_9471.NineNormalize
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

theorem prefixProps (k : Nat) (hk : k≤5) :
    ((canonical.take k).map Prod.fst).Nodup ∧ ((canonical.take k).map Prod.snd).Nodup ∧
    (canonical.take k).length = k := by
  interval_cases k <;> decide

theorem normalize (ch : List V) (ok : BoundedFamilies.Chart Finset.univ Finset.univ ch) :
    ∃ (r : Equiv.Perm P) (c : Equiv.Perm H), ch.map (cell r c) = canonical.take ch.length := by
  obtain ⟨rows,cols,_,le⟩ := paths ok
  have bound : ch.length≤5 := by simpa using le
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
theorem transportI (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) (x : X) :
    board r c x ∈ imm (cell r c v) ↔ x∈imm v := by
  simp only [imm,Finset.mem_filter,transportU,Bool.and_eq_true,flag,doubled,
    ChartSymmetry.flag_transport,ChartSymmetry.double_transport]
theorem transportBit (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) (x : X) :
    bit (board r c x) (cell r c v) = bit x v := by simp [bit,ChartSymmetry.board,ChartSymmetry.cell]
theorem takeMono (ss : List V) (k : Nat) (x : X)
    (m : ChartSymmetry.selected (ss.take k) x) : ChartSymmetry.selected ss x := by
  induction ss generalizing k with
  | nil => simpa using m
  | cons v vs ih =>
    cases k with
    | zero => exact False.elim m
    | succ k =>
      obtain ⟨f,h⟩ := m
      exact ⟨f,h.imp_right (ih k)⟩
theorem takeS (ss : List V) (k : Nat) : S (ss.take k) ⊆ S ss := by
  intro x hx
  obtain ⟨u,t⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨u,(catches _ _).mpr (takeMono _ _ _ ((catches _ _).mp t))⟩
theorem via {a b : Finset X} (e : Equiv.Perm X)
    (h : ∀x∈a,e x∈b) : a.card ≤ b.card := by
  have sub : a.map e.toEmbedding ⊆ b := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp m
    exact h x hx
  simpa using Finset.card_le_card sub
theorem normalizedCover (ch : List V) (r : Equiv.Perm P) (c : Equiv.Perm H)
    (eq : ch.map (cell r c)=canonical.take ch.length) {x:X} (m:x∈S ch) :
    board r c x ∈ S canonical := by
  have a := (transportS r c ch x).mpr m
  rw [eq] at a
  exact takeS _ _ a


end PEqualNP.Outside.L_meta_9471.NineNormalize

namespace PEqualNP.Outside.L_meta_9471.Colors
open NineBoard
def mix (k : Fin 64) (x y : X) : X := fun p => if k.val.testBit p.val then x p else y p
def vertices : Array X := #[![0,0,1,2,3,4],
![0,0,1,2,4,3],
![0,0,1,3,2,4],
![0,0,1,3,4,2],
![0,0,1,4,2,3],
![0,0,1,4,3,2],
![0,0,2,1,3,4],
![0,0,2,1,4,3],
![0,0,2,3,1,4],
![0,0,2,3,4,1],
![0,0,2,4,1,3],
![0,0,2,4,3,1],
![0,0,3,1,2,4],
![0,0,3,1,4,2],
![0,0,3,2,1,4],
![0,0,3,2,4,1],
![0,0,3,4,1,2],
![0,0,3,4,2,1],
![0,0,4,1,2,3],
![0,0,4,1,3,2],
![0,0,4,2,1,3],
![0,0,4,2,3,1],
![0,0,4,3,1,2],
![0,0,4,3,2,1],
![0,1,0,2,3,4],
![0,1,0,2,4,3],
![0,1,0,3,2,4],
![0,1,0,3,4,2],
![0,1,0,4,2,3],
![0,1,0,4,3,2],
![0,1,1,2,3,4],
![0,1,1,2,4,3],
![0,1,1,3,2,4],
![0,1,1,3,4,2],
![0,1,1,4,2,3],
![0,1,1,4,3,2],
![0,1,2,0,3,4],
![0,1,2,0,4,3],
![0,1,2,1,3,4],
![0,1,2,1,4,3],
![0,1,2,2,3,4],
![0,1,2,2,4,3],
![0,1,2,3,0,4],
![0,1,2,3,1,4],
![0,1,2,3,2,4],
![0,1,2,3,3,4],
![0,1,2,3,4,0],
![0,1,2,3,4,1],
![0,1,2,3,4,2],
![0,1,2,3,4,3],
![0,1,2,3,4,4],
![0,1,2,4,0,3],
![0,1,2,4,1,3],
![0,1,2,4,2,3],
![0,1,2,4,3,0],
![0,1,2,4,3,1],
![0,1,2,4,3,2],
![0,1,3,0,2,4],
![0,1,3,0,4,2],
![0,1,3,1,2,4],
![0,1,3,1,4,2],
![0,1,3,2,0,4],
![0,1,3,2,1,4],
![0,1,3,2,4,0],
![0,1,3,2,4,1],
![0,1,3,4,0,2],
![0,1,3,4,1,2],
![0,1,3,4,2,0],
![0,1,3,4,2,1],
![0,1,4,0,2,3],
![0,1,4,0,3,2],
![0,1,4,1,2,3],
![0,1,4,1,3,2],
![0,1,4,2,0,3],
![0,1,4,2,1,3],
![0,1,4,2,3,0],
![0,1,4,2,3,1],
![0,1,4,3,0,2],
![0,1,4,3,1,2],
![0,1,4,3,2,0],
![0,1,4,3,2,1],
![0,2,0,1,3,4],
![0,2,0,1,4,3],
![0,2,0,3,1,4],
![0,2,0,3,4,1],
![0,2,0,4,1,3],
![0,2,0,4,3,1],
![0,2,1,0,3,4],
![0,2,1,0,4,3],
![0,2,1,3,0,4],
![0,2,1,3,4,0],
![0,2,1,4,0,3],
![0,2,1,4,3,0],
![0,2,3,0,1,4],
![0,2,3,0,4,1],
![0,2,3,1,0,4],
![0,2,3,1,4,0],
![0,2,3,4,0,1],
![0,2,3,4,1,0],
![0,2,4,0,1,3],
![0,2,4,0,3,1],
![0,2,4,1,0,3],
![0,2,4,1,3,0],
![0,2,4,3,0,1],
![0,2,4,3,1,0],
![0,3,0,1,2,4],
![0,3,0,1,4,2],
![0,3,0,2,1,4],
![0,3,0,2,4,1],
![0,3,0,4,1,2],
![0,3,0,4,2,1],
![0,3,1,0,2,4],
![0,3,1,0,4,2],
![0,3,1,2,0,4],
![0,3,1,2,4,0],
![0,3,1,4,0,2],
![0,3,1,4,2,0],
![0,3,2,0,1,4],
![0,3,2,0,4,1],
![0,3,2,1,0,4],
![0,3,2,1,4,0],
![0,3,2,4,0,1],
![0,3,2,4,1,0],
![0,3,4,0,1,2],
![0,3,4,0,2,1],
![0,3,4,1,0,2],
![0,3,4,1,2,0],
![0,3,4,2,0,1],
![0,3,4,2,1,0],
![0,4,0,1,2,3],
![0,4,0,1,3,2],
![0,4,0,2,1,3],
![0,4,0,2,3,1],
![0,4,0,3,1,2],
![0,4,0,3,2,1],
![0,4,1,0,2,3],
![0,4,1,0,3,2],
![0,4,1,2,0,3],
![0,4,1,2,3,0],
![0,4,1,3,0,2],
![0,4,1,3,2,0],
![0,4,2,0,1,3],
![0,4,2,0,3,1],
![0,4,2,1,0,3],
![0,4,2,1,3,0],
![0,4,2,3,0,1],
![0,4,2,3,1,0],
![0,4,3,0,1,2],
![0,4,3,0,2,1],
![0,4,3,1,0,2],
![0,4,3,1,2,0],
![0,4,3,2,0,1],
![0,4,3,2,1,0]]
def colors : Array (Fin 31) := #[14,15,13,12,1,0,11,9,5,4,3,2,7,10,23,19,17,20,8,6,22,18,21,16,10,8,7,6,2,3,25,24,20,21,4,5,2,3,18,19,29,27,0,16,22,26,1,17,23,30,28,6,8,9,7,8,9,0,4,15,14,1,11,5,9,4,10,0,10,1,5,13,12,2,12,3,12,7,9,6,11,22,16,9,11,4,12,19,23,20,18,21,23,14,22,22,15,16,14,10,6,19,21,14,4,14,17,19,18,23,20,7,9,9,17,23,12,12,13,13,16,11,20,17,21,10,2,12,10,0,21,13,5,1,15,8,11,5,9,8,13,15,18,3,19,18,22,20,16,17,11,15,8]

abbrev N := Fin 153
def v (i : N) : X := vertices[i.val]!
def tint (i : N) : Fin 31 := colors[i.val]!
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem filterOK : ∀ i : N, onto (v i)=true ∧ caught canonical (v i)=true := by decide +kernel
def key (x:X) : Nat := (List.finRange 6).foldl (fun n p=>5*n+(x p).val) 0
theorem distinguish : ∀ i j : N, key (v i)=key (v j) → i=j := by decide +kernel
theorem inj : Function.Injective v := fun i j eq => distinguish i j (congrArg key eq)
theorem bankCard : (S canonical).card=153 := by decide +kernel
theorem incompatible : ∀ i j:N, i≠j → tint i=tint j → ∃k:Fin 64, caught canonical (mix k (v i) (v j))=false := by decide +kernel
theorem covers {x:X} (h:x∈S canonical) : ∃i:N,v i=x := by
  classical
  let bank := Finset.univ.image v
  have sub : bank ⊆ S canonical := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have ⟨q,c⟩ := filterOK i
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩,c⟩
  have size : bank.card=153 := by simp [bank,Finset.card_image_of_injective _ inj]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size,bankCard])
  obtain ⟨i,_,ev⟩ := Finset.mem_image.mp (show x∈bank from eq.symm ▸ h)
  exact ⟨i,ev⟩


open Classical
attribute [local instance] propDecidable
theorem boxPrice (D:X→Prop)
    (closed : ∀ x y, D x → D y → ∀k, D (mix k x y))
    (cap : ∀x,D x → caught canonical x=true) : (U.filter D).card≤31 := by
  classical
  let K := {x // x∈U.filter D}
  have inChart (u : K) : u.val ∈ S canonical :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp u.property).1,cap _ (Finset.mem_filter.mp u.property).2⟩
  let ind (u : K) : N := Classical.choose (covers (inChart u))
  have ev (u : K) : v (ind u)=u.val := Classical.choose_spec (covers (inChart u))
  let lab (u : K) : Fin 31 := tint (ind u)
  have unique : Function.Injective lab := by
    intro u w eq
    by_contra diff
    have ne : ind u ≠ ind w := by
      intro e
      exact diff (Subtype.ext ((ev u).symm.trans ((congrArg v e).trans (ev w))))
    obtain ⟨k,bad⟩ := incompatible _ _ ne eq
    rw [ev u,ev w] at bad
    have good := cap _ (closed _ _ (Finset.mem_filter.mp u.property).2 (Finset.mem_filter.mp w.property).2 k)
    simp_all
  simpa [K] using Fintype.card_le_of_injective lab unique
end PEqualNP.Outside.L_meta_9471.Colors

namespace PEqualNP.Outside.L_meta_9471.FirstRaw
open PEqualNP.ProofComplexity PEqualNP.Search NineBoard
open ChartSymmetry (board)
open Classical
attribute [local instance] propDecidable
noncomputable def lost (a:Clause V) := U.filter (fun x => ¬ BoundedFamilies.Sat (bit x) a)
theorem price (a : Clause V) (paid : IsRUP (PHP 6 5) a) : (lost a).card≤31 := by
  classical
  let A : Set BoundedFamilies.Xt := {z | ∃x:X,z=bit x ∧ ¬BoundedFamilies.Sat z a}
  have pay : IsRUP (PHP 6 5 ∪ {q | q∈([] : List (Clause V))}) a := by simpa using paid
  obtain ⟨ch,ok,cov⟩ := BoundedFamilies.paidChart (prior:=[]) (A:=A) pay
    (fun _ ⟨x,e,_⟩ => e ▸ (NineAssembly.hot x).1)
    (fun _ ⟨x,e,_⟩ => e ▸ (NineAssembly.hot x).2)
    (by simp) (fun _ ⟨_,_,miss⟩ => miss)
  obtain ⟨r,c,norm⟩ := NineNormalize.normalize ch ok
  let E := board r c
  let D : X → Prop := fun y => ¬ BoundedFamilies.Sat (bit (E.symm y)) a
  have cap : ∀y,D y → caught canonical y=true := by
    intro y hy
    let x := E.symm y
    have atX := (NineAssembly.readChart ch x).mp (cov (bit x) ⟨x,rfl,hy⟩)
    have sel := (NineNormalize.catches _ _).mp atX
    have tr := (ChartSymmetry.selected_transport r c ch x).2 sel
    rw [norm] at tr
    have tc := NineNormalize.takeMono _ _ _ tr
    have eto : board r c x=y := E.apply_symm_apply y
    rw [eto] at tc
    exact (NineNormalize.catches _ _).mpr tc
  have closed : ∀x y,D x → D y → ∀k,D (Colors.mix k x y) := by
    rintro x y hx hy k ⟨⟨⟨p,h⟩,b⟩,mem,val⟩
    have evalBit (u:X) : bit (E.symm u) (p,h)=decide (c.symm (u (r p))=h) := rfl
    rw [evalBit] at val
    by_cases branch : k.val.testBit (r p).val
    · apply hx
      exact ⟨((p,h),b),mem,by rw [evalBit]; simpa only [Colors.mix,branch,ite_true] using val⟩
    · apply hy
      exact ⟨((p,h),b),mem,by rw [evalBit]; simpa only [Colors.mix,branch,ite_false] using val⟩
  apply le_trans (NineNormalize.via E (a:=lost a) (b:=U.filter D) ?_) (Colors.boxPrice D closed cap)
  intro x hx
  obtain ⟨u,miss⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨(NineNormalize.transportU r c x).2 u,?_⟩
  change ¬BoundedFamilies.Sat (bit (E.symm (E x))) a
  simpa using miss
end PEqualNP.Outside.L_meta_9471.FirstRaw
