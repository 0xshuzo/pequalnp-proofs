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

theorem laterPriceAll (ch : List V) (ok : NineAssembly.legal ch) :
    (S ch \ imm (NineAssembly.label ch)).card≤33 := by
  cases ch with
  | nil =>
    have z : S [] = ∅ := by ext x; simp [S,caught]
    simp [z]
  | cons v vs =>
    obtain ⟨r,c,eq⟩ := normalize (v::vs) ok
    have head : cell r c v=(0,0) := by
      exact (List.cons.inj eq).1
    apply le_trans _ (le_of_eq beyond)
    apply via (board r c)
    intro x hx
    obtain ⟨hit,no⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨normalizedCover _ r c eq hit,?_⟩
    intro m
    exact no ((transportI r c v x).mp (head.symm ▸ m))

theorem singletonPrice (v : V) : (imm v).card=120 := by
  let r := Equiv.swap v.1 (0:P)
  let c := Equiv.swap v.2 (0:H)
  have eq : cell r c v=(0,0) := by simp [r,c,ChartSymmetry.cell]
  have eq' : cell r c (0,0)=v := by simp [r,c,ChartSymmetry.cell]
  apply Nat.le_antisymm
  · rw [←immediate]
    apply via (board r c)
    intro x hx
    exact eq ▸ (transportI r c v x).mpr hx
  · rw [←immediate]
    apply via (board r c)
    intro x hx
    exact eq' ▸ (transportI r c (0,0) x).mpr hx

theorem overlapPrice (v w : V) (h:v.2=w.2) : 24≤(imm v ∩ imm w).card := by
  by_cases same : v.1=w.1
  · have eq := Prod.ext same h
    simpa [eq,singletonPrice] using (show (24:Nat)≤120 by decide)
  have one : ([0,1] : List P).Nodup := by decide
  obtain ⟨r,perm⟩ := ChartSymmetry.extendPerm ([0,1] : List P) [v.1,w.1] one (by simp [same]) rfl
  have re : r 0=v.1 ∧ r 1=w.1 := by simpa using perm
  let c := Equiv.swap (0:H) v.2
  have a : cell r c (0,0)=v := by simp [ChartSymmetry.cell,c,re.1]
  have b : cell r c (1,0)=w := by simp [ChartSymmetry.cell,c,re.2,h]
  rw [←collision]
  apply via (board r c)
  intro x hx
  obtain ⟨a',b'⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨a ▸ (transportI r c (0,0) x).mpr a',b ▸ (transportI r c (1,0) x).mpr b'⟩


end PEqualNP.Outside.L_meta_9471.NineNormalize
namespace PEqualNP.Outside.L_meta_9471.NineNormalize
open NineBoard
open ChartSymmetry (cell board)

def exactPair (a b : V) : Finset X :=
  (imm a ∩ imm b).filter (fun x => ∀ w : V, x∈imm w → w=a ∨ w=b)

theorem pairPrice0 : (exactPair (0,0) (1,0)).card=24 := by decide +kernel

theorem pairPrice (h:H) (p q:P) (ne:p≠q) : 24 ≤ (exactPair (p,h) (q,h)).card := by
  obtain ⟨r,perm⟩ := ChartSymmetry.extendPerm ([0,1] : List P) [p,q] (by decide) (by simp [ne]) rfl
  have re : r 0=p ∧ r 1=q := by simpa using perm
  let c := Equiv.swap (0:H) h
  have a : cell r c (0,0)=(p,h) := by simp [ChartSymmetry.cell,c,re.1]
  have b : cell r c (1,0)=(q,h) := by simp [ChartSymmetry.cell,c,re.2]
  rw [←pairPrice0]
  apply via (board r c)
  intro x hx
  obtain ⟨im,only⟩ := Finset.mem_filter.mp hx
  obtain ⟨im0,im1⟩ := Finset.mem_inter.mp im
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨a ▸ (transportI r c (0,0) x).mpr im0,
    b ▸ (transportI r c (1,0) x).mpr im1⟩,?_⟩
  intro w wm
  let u := cell r.symm c.symm w
  have back : cell r c u=w := by simp [u,ChartSymmetry.cell]
  have inside := (transportI r c u x).mp (back.symm ▸ wm)
  rcases only u inside with eq|eq
  · exact Or.inl (back.symm.trans ((congrArg (cell r c) eq).trans a))
  · exact Or.inr (back.symm.trans ((congrArg (cell r c) eq).trans b))

def choices (s:Finset P) : Finset (P×P) := Finset.univ.filter (fun t => t.1<t.2 ∧ t.1∉s ∧ t.2∉s)
theorem nchoices : ∀s:Finset P,(choices s).card=Nat.choose (6-s.card) 2 := by decide +kernel
def col (u:Finset V) (h:H) : Finset P := Finset.univ.filter (fun p => (p,h)∈u)
def bucket (t:H×P×P) := exactPair (t.2.1,t.1) (t.2.2,t.1)
theorem uniq (a b:H×P×P) (aa:a.2.1<a.2.2) (bb:b.2.1<b.2.2) {x:X}
    (ha:x∈bucket a) (hb:x∈bucket b) : a=b := by
  rcases a with ⟨h,p,q⟩
  rcases b with ⟨k,r,s⟩
  change p<q at aa
  change r<s at bb
  obtain ⟨_,only⟩ := Finset.mem_filter.mp ha
  obtain ⟨both,_⟩ := Finset.mem_filter.mp hb
  obtain ⟨rr,ss⟩ := Finset.mem_inter.mp both
  have ar := only (r,k) rr
  have as' := only (s,k) ss
  rcases ar with ar|ar <;> rcases as' with bs|bs
  · have ep : r=p := congrArg Prod.fst ar
    have sp : s=p := congrArg Prod.fst bs
    exact False.elim ((ne_of_lt bb) (ep.trans sp.symm))
  · exact Prod.ext (congrArg Prod.snd ar).symm (Prod.ext (congrArg Prod.fst ar).symm (congrArg Prod.fst bs).symm)
  · have eq : r=q := congrArg Prod.fst ar
    have sp : s=p := congrArg Prod.fst bs
    have rev : q<p := by simpa only [eq,sp] using bb
    exact False.elim ((not_lt_of_ge (le_of_lt aa)) rev)
  · have eq : r=q := congrArg Prod.fst ar
    have sq : s=q := congrArg Prod.fst bs
    exact False.elim ((ne_of_lt bb) (eq.trans sq.symm))

theorem unionPrice {I : Type} [DecidableEq I] (t:Finset I) (f:I → Finset X)
    (p : ∀ a∈t,24≤(f a).card) (dis : ∀ a∈t,∀ b∈t,a≠b → Disjoint (f a) (f b)) :
    24*t.card≤(t.biUnion f).card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a ts na ih =>
    have h := ih (fun v vt => p v (Finset.mem_insert_of_mem vt))
      (fun v vt w wt d => dis v (Finset.mem_insert_of_mem vt) w (Finset.mem_insert_of_mem wt) d)
    have pa := p a (Finset.mem_insert_self _ _)
    have far : Disjoint (f a) (ts.biUnion f) := by
      apply Finset.disjoint_left.mpr
      intro x xx y
      obtain ⟨b,bt,hm⟩ := Finset.mem_biUnion.mp y
      exact (Finset.disjoint_left.mp (dis a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem bt)
        (fun e=>na (e.symm ▸ bt)))) xx hm
    rw [Finset.biUnion_insert,Finset.card_union_of_disjoint far,Finset.card_insert_of_notMem na]
    omega

def indices (u:Finset V) := Finset.univ.filter (fun t:H×P×P => t.2∈choices (col u t.1))
theorem remainder (u:Finset V) : (∑h:H,24*Nat.choose (6-(col u h).card) 2) ≤ (U \ u.biUnion imm).card := by
  classical
  let t := indices u
  have mem (a:H×P×P) (m:a∈t) : a.2.1<a.2.2 ∧ a.2.1∉col u a.1 ∧ a.2.2∉col u a.1 :=
    (Finset.mem_filter.mp ((Finset.mem_filter.mp m).2)).2
  have paid := unionPrice t bucket (fun a ha=>pairPrice _ _ _ (ne_of_lt (mem a ha).1))
    (fun a ha b hb ne=>Finset.disjoint_left.mpr (fun _ ax bx=>ne (uniq _ _ (mem a ha).1 (mem b hb).1 ax bx)))
  have sub : t.biUnion bucket ⊆ U \ u.biUnion imm := by
    intro x xm
    obtain ⟨a,at',bel⟩ := Finset.mem_biUnion.mp xm
    obtain ⟨both,only⟩ := Finset.mem_filter.mp bel
    have vu := (Finset.mem_filter.mp (Finset.mem_inter.mp both).1).1
    refine Finset.mem_sdiff.mpr ⟨vu,?_⟩
    intro hit
    obtain ⟨w,wu,wi⟩ := Finset.mem_biUnion.mp hit
    rcases only w wi with eq|eq
    · exact (mem a at').2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ wu⟩)
    · exact (mem a at').2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ wu⟩)
  have fib (h:H) : (choices (col u h)).card=(t.filter (fun a => a.1=h)).card := by
    let e : (P×P) ↪ (H×P×P) := ⟨fun z=>(h,z),fun _ _ eq=>congrArg Prod.snd eq⟩
    have eq : (choices (col u h)).map e=t.filter (fun a=>a.1=h) := by
      ext a
      rcases a with ⟨g,z⟩
      constructor
      · intro m
        obtain ⟨v,vm,eq⟩ := Finset.mem_map.mp m
        change (h,v)=(g,z) at eq
        cases eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,vm⟩,rfl⟩
      · intro m
        obtain ⟨tm,eq⟩ := Finset.mem_filter.mp m
        change g=h at eq
        subst g
        exact Finset.mem_map.mpr ⟨z,(Finset.mem_filter.mp tm).2,rfl⟩
    rw [←eq,Finset.card_map]
  have sum := Finset.card_eq_sum_card_fiberwise (s:=t) (t:=Finset.univ) (f:=Prod.fst) (fun _ _=>Finset.mem_univ _)
  simp_rw [←nchoices, fib]
  rw [←Finset.mul_sum,←sum]
  exact le_trans paid (Finset.card_le_card sub)
end PEqualNP.Outside.L_meta_9471.NineNormalize
namespace PEqualNP.Outside.L_meta_9471.NineNormalize
open NineBoard
open ChartSymmetry (cell board)
def heads (u : Finset V) := u.biUnion imm
def foreign (u : Finset V) (v:V) (h:H) := (col u h).erase v.1
def poor (n:Nat) (u:Finset V) (v:V) := ∃h:H,h≠v.2 ∧ (foreign u v h).card<n
noncomputable def bad (n:Nat) (u:Finset V) (v:V) : Bool := @decide (poor n u v) (Classical.propDecidable _)
def extra (s:Finset P) : Finset X := (S canonical \ imm (0,0)).filter
  (fun x => ∀p∈s, ¬(bit x (p,1)=true ∧ twin x (p,1)=true))
theorem extraNumeric : ∀s:Finset P, 0∉s → (extra s).card+6*min 2 s.card≤33 := by decide +kernel
theorem individual (u:Finset V) (q:List V) (valid:NineAssembly.legal q) (present:NineAssembly.label q∈u) :
    (S q \ heads u).card≤21 + (if bad 1 u (NineAssembly.label q) then 6 else 0)
      + (if bad 2 u (NineAssembly.label q) then 6 else 0) := by
  classical
  cases q with
  | nil =>
    have z : S []=∅ := by ext; simp [S,caught]
    simp [z]
  | cons v tail =>
    change v∈u at present
    cases tail with
    | nil =>
      have z : S [v] ⊆ heads u := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨v,present,by simpa [S,imm,caught] using hx⟩
      rw [Finset.sdiff_eq_empty_iff_subset.mpr z]
      simp
    | cons w tail =>
      obtain ⟨r,c,eq⟩ := normalize (v::w::tail) valid
      obtain ⟨hv,rest⟩ := List.cons.inj eq
      have hw : cell r c w=(1,1) := (List.cons.inj rest).1
      have cv : c v.2=0 := congrArg Prod.snd hv
      have cw : c w.2=1 := congrArg Prod.snd hw
      have rv : r v.1=0 := congrArg Prod.fst hv
      have ne : w.2≠v.2 := by intro z; rw [z,cv] at cw; exact (by decide : (0:H)≠1) cw
      let f := foreign u v w.2
      let e := f.map r.toEmbedding
      have zero : 0∉e := by
        intro m
        obtain ⟨a,af,eq⟩ := Finset.mem_map.mp m
        exact (Finset.mem_erase.mp af).1 (r.injective (eq.trans rv.symm))
      have priced := extraNumeric e zero
      have sz : e.card=f.card := Finset.card_map _
      rw [sz] at priced
      have bound : (S (v::w::tail) \ heads u).card ≤ (extra e).card := by
        apply via (board r c)
        intro x hx
        obtain ⟨hit,no⟩ := Finset.mem_sdiff.mp hx
        have norm := normalizedCover _ r c eq hit
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨norm,?_⟩,?_⟩
        · intro first
          exact no (Finset.mem_biUnion.mpr ⟨v,present,(transportI r c v x).mp (hv.symm ▸ first)⟩)
        · intro p pe both
          obtain ⟨a,af,ape⟩ := Finset.mem_map.mp pe
          have cu : (a,w.2)∈u := (Finset.mem_filter.mp (Finset.mem_erase.mp af).2).2
          have cp : cell r c (a,w.2)=(p,1) := Prod.ext ape cw
          have im : board r c x∈imm (p,1) := Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp norm).1,by simpa only [Bool.and_eq_true] using both⟩
          exact no (Finset.mem_biUnion.mpr ⟨_,cu,(transportI r c (a,w.2) x).mp (cp.symm ▸ im)⟩)
      change (S (v::w::tail) \ heads u).card ≤ 21+(if bad 1 u v then 6 else 0)+(if bad 2 u v then 6 else 0)
      by_cases a : poor 1 u v <;> by_cases b : poor 2 u v
      · simp [bad,a,b]; omega
      · have t : 2≤f.card := Nat.le_of_not_gt (fun lt=>b ⟨w.2,ne,lt⟩)
        simp [bad,a,b]; omega
      · have t : 1≤f.card := Nat.le_of_not_gt (fun lt=>a ⟨w.2,ne,lt⟩)
        simp [bad,a,b]; omega
      · have t : 2≤f.card := Nat.le_of_not_gt (fun lt=>b ⟨w.2,ne,lt⟩)
        simp [bad,a,b]; omega
end PEqualNP.Outside.L_meta_9471.NineNormalize
namespace PEqualNP.Outside.L_meta_9471.NineNormalize
open NineBoard

def band (n:Nat) (u:Finset V) := Finset.univ.filter (fun h:H => (col u h).card=n)
def stripe (h:H) (p:P) : Finset V := Finset.univ.filter (fun w => w.1=p ∧ w.2≠h)
theorem stripePrice : ∀h p,(stripe h p).card=4 := by decide +kernel
section
open Classical
attribute [local instance] propDecidable
theorem badCount (n:Nat) (u:Finset V) (ok:∀h,n≤(col u h).card) :
    (u.filter (poor n u)).card ≤ (band n u).card*(n*4) := by
  classical
  let f := fun h:H => (col u h).biUnion (stripe h)
  have bound (h:H) (hh:h∈band n u) : (f h).card≤n*4 := by
    have fee := Finset.card_biUnion_le (s:=col u h) (t:=stripe h)
    have eq := (Finset.mem_filter.mp hh).2
    simpa [f,stripePrice,eq] using fee
  have sub : u.filter (poor n u) ⊆ (band n u).biUnion f := by
    intro v inside
    obtain ⟨_,h,ne,small⟩ := Finset.mem_filter.mp inside
    have large := ok h
    have mem : v.1∈col u h := by
      by_contra no
      have eq : foreign u v h=col u h := Finset.erase_eq_of_notMem no
      rw [eq] at small
      omega
    have size := Finset.card_erase_add_one mem
    change ((col u h).erase v.1).card<n at small
    have eq : (col u h).card=n := by omega
    refine Finset.mem_biUnion.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩,?_⟩
    exact Finset.mem_biUnion.mpr ⟨v.1,mem,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,ne.symm⟩⟩
  have fe := Finset.card_biUnion_le (s:=band n u) (t:=f)
  calc
    _ ≤ ((band n u).biUnion f).card := Finset.card_le_card sub
    _ ≤ ∑h∈band n u,(f h).card := fe
    _ ≤ ∑_h∈band n u,(n*4) := Finset.sum_le_sum bound
    _ = _ := by simp

end
set_option maxHeartbeats 2000000
def allowance (n:Nat) (t:H→Fin 7) : Nat :=
  if (List.finRange 5).any (fun h => decide ((t h).val<n)) then 15 else min 15 (15-(∑h,(t h).val)+(Finset.univ.filter (fun h=>(t h).val=n)).card*(n*4))
def weight (t:H→Fin 7) := ∑h,24*(6-(t h).val).choose 2

theorem totalCols (used : Finset V) : (∑h:H,(col used h).card)=used.card := by
  classical
  have f (h:H) : (col used h).card=(used.filter (fun v=>v.2=h)).card := by
    let e : P ↪ V := ⟨fun p => (p,h),fun _ _ z => congrArg Prod.fst z⟩
    have eq : (col used h).map e = used.filter (fun v=>v.2=h) := by
      ext v
      obtain ⟨p,k⟩ := v
      constructor
      · intro m
        obtain ⟨a,am,z⟩ := Finset.mem_map.mp m
        change (a,h)=(p,k) at z
        have au : (a,h)∈used := (Finset.mem_filter.mp am).2
        exact Finset.mem_filter.mpr ⟨z ▸ au,(congrArg Prod.snd z).symm⟩
      · intro m
        obtain ⟨pu,eq⟩ := Finset.mem_filter.mp m
        change k=h at eq
        subst k
        exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pu⟩,rfl⟩
    rw [←eq,Finset.card_map]
  simp_rw [f]
  exact (Finset.card_eq_sum_card_fiberwise (s:=used) (t:=Finset.univ) (f:=Prod.snd)
    (fun _ _ => Finset.mem_univ _)).symm

theorem extraList (l : List V) (pred : V → Prop) [DecidablePred pred] :
    (l.filter (fun v=>decide (pred v))).length + l.toFinset.card
      ≤ l.length + (l.toFinset.filter pred).card := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases aIn : a∈l
    · by_cases ap : pred a <;> simp [ap,aIn,List.toFinset_cons,Finset.insert_eq_of_mem] at * <;> omega
    · have fresh : a∉l.toFinset := by simpa using aIn
      by_cases ap : pred a
      · have af : a∉l.toFinset.filter pred := fun m=>fresh (Finset.mem_filter.mp m).1
        simp [ap,Finset.filter_insert,Finset.card_insert_of_notMem fresh,
          Finset.card_insert_of_notMem af,List.toFinset_cons] at * <;> omega
      · simp [ap,Finset.filter_insert,Finset.card_insert_of_notMem fresh,List.toFinset_cons] at * <;> omega

theorem grid00 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid01 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid02 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid03 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid04 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid05 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid06 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid10 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid11 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid12 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid13 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid14 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid15 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid16 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid20 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid21 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid22 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid23 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid24 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid25 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid26 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid30 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid31 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid32 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid33 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid34 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid35 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid36 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid40 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid41 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid42 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid43 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid44 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid45 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid46 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid50 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid51 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid52 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid53 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid54 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid55 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid56 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid60 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid61 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid62 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid63 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid64 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid65 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid66 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid (t:H→Fin 7) (lim:(∑h,(t h).val)≤15) : 316+6*allowance 1 t+6*allowance 2 t≤weight t := by
  have eq : t=![t 0,t 1,t 2,t 3,t 4] := by funext h; fin_cases h <;> rfl
  rw [eq] at lim ⊢
  generalize e : t 0=a at lim ⊢
  generalize f : t 1=b at lim ⊢
  fin_cases a <;> fin_cases b
  · exact grid00 _ _ _ lim
  · exact grid01 _ _ _ lim
  · exact grid02 _ _ _ lim
  · exact grid03 _ _ _ lim
  · exact grid04 _ _ _ lim
  · exact grid05 _ _ _ lim
  · exact grid06 _ _ _ lim
  · exact grid10 _ _ _ lim
  · exact grid11 _ _ _ lim
  · exact grid12 _ _ _ lim
  · exact grid13 _ _ _ lim
  · exact grid14 _ _ _ lim
  · exact grid15 _ _ _ lim
  · exact grid16 _ _ _ lim
  · exact grid20 _ _ _ lim
  · exact grid21 _ _ _ lim
  · exact grid22 _ _ _ lim
  · exact grid23 _ _ _ lim
  · exact grid24 _ _ _ lim
  · exact grid25 _ _ _ lim
  · exact grid26 _ _ _ lim
  · exact grid30 _ _ _ lim
  · exact grid31 _ _ _ lim
  · exact grid32 _ _ _ lim
  · exact grid33 _ _ _ lim
  · exact grid34 _ _ _ lim
  · exact grid35 _ _ _ lim
  · exact grid36 _ _ _ lim
  · exact grid40 _ _ _ lim
  · exact grid41 _ _ _ lim
  · exact grid42 _ _ _ lim
  · exact grid43 _ _ _ lim
  · exact grid44 _ _ _ lim
  · exact grid45 _ _ _ lim
  · exact grid46 _ _ _ lim
  · exact grid50 _ _ _ lim
  · exact grid51 _ _ _ lim
  · exact grid52 _ _ _ lim
  · exact grid53 _ _ _ lim
  · exact grid54 _ _ _ lim
  · exact grid55 _ _ _ lim
  · exact grid56 _ _ _ lim
  · exact grid60 _ _ _ lim
  · exact grid61 _ _ _ lim
  · exact grid62 _ _ _ lim
  · exact grid63 _ _ _ lim
  · exact grid64 _ _ _ lim
  · exact grid65 _ _ _ lim
  · exact grid66 _ _ _ lim
theorem countCap (ls:List V) (short:ls.length≤15) (n:Nat) :
    let u := ls.toFinset
    let t : H→Fin 7 := fun h => ⟨(col u h).card, by
      simpa using Nat.lt_succ_of_le (Finset.card_le_univ (col u h))⟩
    (ls.filter (bad n u)).length ≤ allowance n t := by
  classical
  let u := ls.toFinset
  let t : H→Fin 7 := fun h => ⟨(col u h).card,by simpa using Nat.lt_succ_of_le (Finset.card_le_univ (col u h))⟩
  change (ls.filter (bad n u)).length≤allowance n t
  have len := List.length_filter_le (bad n u) ls
  by_cases any : ∃h,(t h).val<n
  · simpa [allowance,any] using le_trans len short
  · have ok : ∀h,n≤(col u h).card := fun h => Nat.le_of_not_gt (fun z=>any ⟨h,z⟩)
    have fee := badCount n u ok
    have bound := extraList ls (poor n u)
    change (ls.filter (bad n u)).length+u.card ≤ ls.length+(u.filter (poor n u)).card at bound
    have total : (∑h,(t h).val)=u.card := totalCols u
    have bands : (Finset.univ.filter (fun h=>(t h).val=n))=band n u := rfl
    unfold allowance
    have n : ¬(List.finRange 5).any (fun h=>decide ((t h).val<n))=true := by simpa using any
    rw [if_neg n,total,bands]
    exact le_min (le_trans len short) (by omega)

theorem totalFee (u:Finset V) (qs:List (List V)) (ok:∀q∈qs,NineAssembly.legal q)
    (present:∀q∈qs,NineAssembly.label q∈u) :
    (CountNine.unions (fun q=>S q \ heads u) qs).card ≤ 21*qs.length+
      6*((qs.map NineAssembly.label).filter (bad 1 u)).length+6*((qs.map NineAssembly.label).filter (bad 2 u)).length := by
  classical
  induction qs with
  | nil => simp [CountNine.unions]
  | cons q qs ih =>
    have i := individual u q (ok q List.mem_cons_self) (present q List.mem_cons_self)
    have rest := ih (fun x z=>ok x (List.mem_cons_of_mem _ z)) (fun x z=>present x (List.mem_cons_of_mem _ z))
    have cap := Finset.card_union_le (S q \ heads u) (CountNine.unions (fun t => S t \ heads u) qs)
    cases h1 : bad 1 u (NineAssembly.label q) <;> cases h2 : bad 2 u (NineAssembly.label q) <;>
      simp only [CountNine.unions,List.length_cons,List.map_cons,List.filter_cons,h1,h2,
        Bool.false_eq_true,if_false,if_true] at * <;> omega
theorem lowerSixteen {cs : List (PEqualNP.ProofComplexity.Clause V)}
    (run : PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP 6 5) cs) (last : ∅∈cs) :
    16≤cs.length := by
  classical
  obtain ⟨qs,length,valid,cover⟩ := BoundedFamilies.physicalCharts run last
  by_contra! small
  let ls := qs.map NineAssembly.label
  let u := ls.toFinset
  let t : H→Fin 7 := fun h => ⟨(col u h).card,by simpa using Nat.lt_succ_of_le (Finset.card_le_univ (col u h))⟩
  have len : ls.length=qs.length := by simp [ls]
  have lim : ls.length≤15 := by omega
  have smallcard : u.card≤ls.length := List.toFinset_card_le ls
  have total : (∑h,(t h).val)=u.card := totalCols u
  have arithmetic := grid t (by rw [total]; exact le_trans smallcard lim)
  have bound1 := countCap ls lim 1
  have bound2 := countCap ls lim 2
  change (ls.filter (bad 1 u)).length ≤ allowance 1 t at bound1
  change (ls.filter (bad 2 u)).length ≤ allowance 2 t at bound2
  have rem := remainder u
  change weight t ≤ (U \ heads u).card at rem
  have inc : U \ heads u ⊆ CountNine.unions (fun q=> S q \ heads u) qs := by
    intro x hx
    obtain ⟨xu,no⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨q,hq,hit⟩ := cover (bit x) (NineAssembly.hot x)
    exact CountNine.partOf _ hq (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨xu,(NineAssembly.readChart q x).mp hit⟩,no⟩)
  have cost := totalFee u qs valid (fun q mem => List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,mem,rfl⟩))
  have cap := Finset.card_le_card inc
  change _ ≤ 21*qs.length+6*(ls.filter (bad 1 u)).length+6*(ls.filter (bad 2 u)).length at cost
  omega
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
  simpa only [K,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective lab unique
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
    (by rintro _ ⟨x,rfl,_⟩; exact (NineAssembly.hot x).1)
    (by rintro _ ⟨x,rfl,_⟩; exact (NineAssembly.hot x).2)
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
      exact ⟨((p,h),b),mem,by rw [evalBit]; simpa [Colors.mix,branch] using val⟩
  apply le_trans (NineNormalize.via E (a:=lost a) (b:=@Finset.filter X D (fun z=>Classical.propDecidable (D z)) U) ?_) (Colors.boxPrice D closed cap)
  intro x hx
  obtain ⟨u,miss⟩ := Finset.mem_filter.mp hx
  have inFilter (Q : X → Prop) [DecidablePred Q] (v : X) (hv : v ∈ U) (hQ : Q v) :
      v ∈ U.filter Q := Finset.mem_filter.mpr ⟨hv,hQ⟩
  apply @inFilter D (fun z => Classical.propDecidable (D z)) (E x) ((NineNormalize.transportU r c x).2 u)
  change ¬BoundedFamilies.Sat (bit (E.symm (E x))) a
  simpa using miss
end PEqualNP.Outside.L_meta_9471.FirstRaw

namespace PEqualNP.Outside.L_meta_9471.Third
open NineBoard NineNormalize
open ChartSymmetry (cell board)

def extraAt (k : H) (s : Finset P) := ((S canonical \ imm (0,0)) ∩ imm (Fin.castLE (by decide : 5≤6) k,k)).filter
  (fun x=>∀p∈s, ¬(bit x (p,k)=true ∧ twin x (p,k)=true))
def f1 (t : Nat) (m : Bool) := 6*(4-(t-(if m then 1 else 0)))
def f2 (t : Nat) (m : Bool) := 2*(3-(t-(if m then 2 else 1)))
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem oneFee : ∀s:Finset P, (extraAt 1 s).card≤f1 s.card (decide (0∈s)) := by decide +kernel
theorem twoFee : ∀s:Finset P, (extraAt 2 s).card≤f2 s.card (decide (0∈s)) := by decide +kernel
def rest := ((S canonical \ imm (0,0)) \ imm (1,1)) \ imm (2,2)
theorem remFee : rest.card≤3 := by decide +kernel

theorem fee (q : List V) (u : Finset V) (ok : NineAssembly.legal q) (present : NineAssembly.label q∈u) :
    ∃ a b:H,a≠b ∧ a≠(NineAssembly.label q).2 ∧ b≠(NineAssembly.label q).2 ∧
      (S q \ heads u).card ≤ 3+f1 (col u a).card (decide ((NineAssembly.label q).1∈col u a))+
        f2 (col u b).card (decide ((NineAssembly.label q).1∈col u b)) := by
  classical
  cases q with
  | nil =>
    refine ⟨1,2,by decide,by decide,by decide,?_⟩
    have z : S []=∅ := by ext; simp [S,caught]
    simp [z]
  | cons v tail =>
    let q := v::tail
    obtain ⟨r,c,eq⟩ := NineNormalize.normalize q ok
    have first : cell r c v=(0,0) := (List.cons.inj eq).1
    have row : r v.1=0 := congrArg Prod.fst first
    have column : c v.2=0 := congrArg Prod.snd first
    let a := c.symm 1
    let b := c.symm 2
    have onea : c a=1 := c.apply_symm_apply _
    have twob : c b=2 := c.apply_symm_apply _
    have ab : a≠b := fun e => (by decide : (1:H)≠2) (onea.symm.trans ((congrArg c e).trans twob))
    have an : a≠v.2 := fun e => (by decide : (1:H)≠0) (onea.symm.trans ((congrArg c e).trans column))
    have bn : b≠v.2 := fun e => (by decide : (2:H)≠0) (twob.symm.trans ((congrArg c e).trans column))
    refine ⟨a,b,ab,an,bn,?_⟩
    let F (k:H) := (col u (c.symm k)).map r.toEmbedding
    have cardF (k:H) : (F k).card=(col u (c.symm k)).card := Finset.card_map _
    have inF (k:H) : 0∈F k ↔ v.1∈col u (c.symm k) := by
      constructor
      · intro h; obtain ⟨t,ht,et⟩ := Finset.mem_map.mp h
        exact r.injective (et.trans row.symm) ▸ ht
      · intro h; exact Finset.mem_map.mpr ⟨v.1,h,row⟩
    have bound : (S q \ heads u).card ≤ ((rest ∪ extraAt 1 (F 1)) ∪ extraAt 2 (F 2)).card := by
      apply via (board r c)
      intro x hx
      obtain ⟨hit,no⟩ := Finset.mem_sdiff.mp hx
      have norm := normalizedCover q r c eq hit
      have skip : board r c x∉imm (0,0) := by
        intro h
        exact no (Finset.mem_biUnion.mpr ⟨v,present,(transportI r c v x).mp (first.symm ▸ h)⟩)
      have extra (k:H) (hitK : board r c x∈imm (Fin.castLE (by decide : 5≤6) k,k)) :
          board r c x∈extraAt k (F k) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨norm,skip⟩,hitK⟩,?_⟩
        intro p mem both
        obtain ⟨orig,hc,pe⟩ := Finset.mem_map.mp mem
        have hh : (orig,c.symm k)∈u := (Finset.mem_filter.mp hc).2
        have cp : cell r c (orig,c.symm k)=(p,k) := Prod.ext pe (c.apply_symm_apply k)
        have im : board r c x∈imm (p,k) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp norm).1,by simpa only [Bool.and_eq_true] using both⟩
        exact no (Finset.mem_biUnion.mpr ⟨_,hh,(transportI r c _ x).mp (cp.symm ▸ im)⟩)
      by_cases h : board r c x∈imm (1,1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (extra 1 h))
      by_cases k : board r c x∈imm (2,2)
      · exact Finset.mem_union_right _ (extra 2 k)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨norm,skip⟩,h⟩,k⟩))
    have x1 := oneFee (F 1)
    have x2 := twoFee (F 2)
    have membership (k:H) : decide (0∈F k)=decide (v.1∈col u (c.symm k)) := by
      by_cases h : 0∈F k
      · simp [h,(inF k).mp h]
      · have no : v.1∉col u (c.symm k) := fun x=>h ((inF k).mpr x)
        simp [h,no]
    rw [cardF,membership] at x1 x2
    have u1 := Finset.card_union_le rest (extraAt 1 (F 1))
    have u2 := Finset.card_union_le (rest ∪ extraAt 1 (F 1)) (extraAt 2 (F 2))
    have tailCap := remFee
    change (S q \ heads u).card ≤ 3+f1 (col u (c.symm 1)).card (decide (v.1∈col u (c.symm 1)))+
      f2 (col u (c.symm 2)).card (decide (v.1∈col u (c.symm 2)))
    omega
end PEqualNP.Outside.L_meta_9471.Third

namespace PEqualNP.Outside.L_meta_9471.Ledger
open NineBoard
abbrev J := Fin 7
def ty : J→H→Nat := ![![0,3,4,4,4],![1,2,4,4,4],![1,3,3,3,5],![1,3,3,4,4],![2,2,3,3,5],![2,2,3,4,4],![2,3,3,3,4]]
def W : J→H→Nat := ![![17,35,29,29,29],![47,29,25,25,25],![42,26,26,26,23],![43,27,27,23,23],![37,37,19,19,19],![37,37,19,19,19],![42,20,20,20,17]]

def allowance (n:Nat) (t:H→Fin 7) : Nat :=
  if (List.finRange 5).any (fun h => decide ((t h).val<n)) then 15 else min 15 (15-(∑h,(t h).val)+(Finset.univ.filter (fun h=>(t h).val=n)).card*(n*4))
def weight (t:H→Fin 7) := ∑h,24*(6-(t h).val).choose 2
def rank (t:H→Fin 7) (h:H) : H := ⟨((List.finRange 5).filter (fun j=>decide (t j<t h ∨ (t j=t h ∧ j<h)))).length%5,by omega⟩
def family (t:H→Fin 7) : J := ((List.finRange 7).find? (fun i=>decide (∀h,(t h).val=ty i (rank t h)))).getD 0
def classified (t:H→Fin 7) : Prop :=
    347+6*allowance 1 t+6*allowance 2 t≤weight t ∨
    ((∑h,(t h).val)=15 ∧ (∀ h k,rank t h=rank t k → h=k) ∧ ∀h,(t h).val=ty (family t) (rank t h))
instance (t:H→Fin 7) : Decidable (classified t) := by unfold classified; infer_instance
def fee1 (t:Nat) (m:Bool) := 6*(4-(t-(if m then 1 else 0)))
def fee2 (t:Nat) (m:Bool) := 2*(3-(t-(if m then 2 else 1)))
def pairCost (i:J) (m:Finset H) (h a b:H) : Nat :=
  if h≠a ∧ h≠b ∧ a≠b then 3+fee1 (ty i a) (decide (a∈m))+fee2 (ty i b) (decide (b∈m)) else 0
def peak (i:J) (m:Finset H) (h:H) : Nat :=
  Finset.univ.sup (fun a => Finset.univ.sup (fun b => pairCost i m h a b))
theorem posFee (i:J) (m:Finset H) {h a b:H} (ha:h≠a) (hb:h≠b) (ab:a≠b) :
    3+fee1 (ty i a) (decide (a∈m))+fee2 (ty i b) (decide (b∈m)) ≤ peak i m h := by
  have one : pairCost i m h a b ≤ Finset.univ.sup (fun k=>pairCost i m h a k) :=
    Finset.le_sup (f:=fun k=>pairCost i m h a k) (Finset.mem_univ b)
  have two : Finset.univ.sup (fun k=>pairCost i m h a k) ≤ peak i m h :=
    Finset.le_sup (f:=fun j=>Finset.univ.sup (fun k=>pairCost i m h j k)) (Finset.mem_univ a)
  have test : h≠a ∧ h≠b ∧ a≠b := ⟨ha,hb,ab⟩
  simpa only [pairCost,if_pos test] using one.trans two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem rowPrice : ∀i:J, ∀m:Finset H, (∑h∈m,peak i m h) ≤ ∑h∈m,W i h := by decide +kernel
theorem bankPrice : ∀i:J, 32+∑h,ty i h*W i h ≤ ∑h,24*(6-ty i h).choose 2 := by decide +kernel
theorem grid00 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid01 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid02 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid03 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid04 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid05 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid06 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid10 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid11 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid12 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid13 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid14 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid15 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid16 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid20 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid21 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid22 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid23 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid24 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid25 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid26 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid30 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid31 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid32 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid33 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid34 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid35 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid36 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid40 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid41 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid42 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid43 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid44 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid45 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid46 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid50 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid51 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid52 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid53 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid54 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid55 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid56 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid60 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid61 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid62 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid63 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid64 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid65 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid66 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid (t:H→Fin 7) (lim:(∑h,(t h).val)≤15) : classified t := by
  have eq : t=![t 0,t 1,t 2,t 3,t 4] := by funext h; fin_cases h <;> rfl
  rw [eq] at lim ⊢
  generalize e : t 0=a at lim ⊢
  generalize f : t 1=b at lim ⊢
  fin_cases a <;> fin_cases b
  · exact grid00 _ _ _ lim
  · exact grid01 _ _ _ lim
  · exact grid02 _ _ _ lim
  · exact grid03 _ _ _ lim
  · exact grid04 _ _ _ lim
  · exact grid05 _ _ _ lim
  · exact grid06 _ _ _ lim
  · exact grid10 _ _ _ lim
  · exact grid11 _ _ _ lim
  · exact grid12 _ _ _ lim
  · exact grid13 _ _ _ lim
  · exact grid14 _ _ _ lim
  · exact grid15 _ _ _ lim
  · exact grid16 _ _ _ lim
  · exact grid20 _ _ _ lim
  · exact grid21 _ _ _ lim
  · exact grid22 _ _ _ lim
  · exact grid23 _ _ _ lim
  · exact grid24 _ _ _ lim
  · exact grid25 _ _ _ lim
  · exact grid26 _ _ _ lim
  · exact grid30 _ _ _ lim
  · exact grid31 _ _ _ lim
  · exact grid32 _ _ _ lim
  · exact grid33 _ _ _ lim
  · exact grid34 _ _ _ lim
  · exact grid35 _ _ _ lim
  · exact grid36 _ _ _ lim
  · exact grid40 _ _ _ lim
  · exact grid41 _ _ _ lim
  · exact grid42 _ _ _ lim
  · exact grid43 _ _ _ lim
  · exact grid44 _ _ _ lim
  · exact grid45 _ _ _ lim
  · exact grid46 _ _ _ lim
  · exact grid50 _ _ _ lim
  · exact grid51 _ _ _ lim
  · exact grid52 _ _ _ lim
  · exact grid53 _ _ _ lim
  · exact grid54 _ _ _ lim
  · exact grid55 _ _ _ lim
  · exact grid56 _ _ _ lim
  · exact grid60 _ _ _ lim
  · exact grid61 _ _ _ lim
  · exact grid62 _ _ _ lim
  · exact grid63 _ _ _ lim
  · exact grid64 _ _ _ lim
  · exact grid65 _ _ _ lim
  · exact grid66 _ _ _ lim

end PEqualNP.Outside.L_meta_9471.Ledger
namespace PEqualNP.Outside.L_meta_9471.Pay
open NineBoard NineNormalize
open Ledger (J W ty peak)
theorem permSum (e : Equiv.Perm H) (f : H→Nat) :
    (∑ h:H, f (e h)) = ∑ h:H, f h := Equiv.sum_comp e f

theorem sumDense (u : Finset V) (F : V→Nat) :
    (∑v∈u,F v) = ∑p:P,∑h:H,if (p,h)∈u then F (p,h) else 0 := by
  calc
    _ = ∑v:V, if v∈u then F v else 0 := by rw [←Finset.sum_filter]; simp
    _ = _ := Fintype.sum_prod_type _

def pat (u : Finset V) (e : Equiv.Perm H) (p:P) : Finset H :=
  Finset.univ.filter (fun j => (p,e.symm j)∈u)
theorem patMem (u : Finset V) (e : Equiv.Perm H) (p:P) (h:H) :
    e h∈pat u e p ↔ (p,h)∈u := by simp [pat]

theorem money (u : Finset V) (e : Equiv.Perm H) (i:J)
    (sizes : ∀h,(col u h).card=ty i (e h)) :
    (∑v∈u,peak i (pat u e v.1) (e v.2)) + 32 ≤
      ∑h:H,24*(6-(col u h).card).choose 2 := by
  have per (p:P) : (∑h:H,if (p,h)∈u then peak i (pat u e p) (e h) else 0) ≤
      ∑h:H,if (p,h)∈u then W i (e h) else 0 := by
    have shuffle (f:H→Nat) :
       (∑h:H,if (p,h)∈u then f (e h) else 0) = ∑ j∈pat u e p,f j := by
      unfold pat
      rw [Finset.sum_filter]
      have go := permSum e (fun h => if (p,e.symm h) ∈ u then f h else 0)
      simpa only [Equiv.symm_apply_apply] using go
    rw [shuffle,shuffle]
    exact Ledger.rowPrice i _
  have money := Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset P)) => per p)
  have total : (∑p:P,∑h:H,if (p,h)∈u then W i (e h) else 0) =
        ∑h:H,(col u h).card * W i (e h) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [←Finset.sum_filter]
    simp [col]
  rw [sumDense]
  rw [total] at money
  have base := Ledger.bankPrice i
  have v1 := permSum e (fun h=>ty i h*W i h)
  have v2 := permSum e (fun h=>24*(6-ty i h).choose 2)
  simp_rw [sizes] at money ⊢
  omega

theorem each (u:Finset V) (e:Equiv.Perm H) (i:J) (sizes:∀h,(col u h).card=ty i (e h))
    (q:List V) (ok:NineAssembly.legal q) (mem:NineAssembly.label q∈u) :
    (S q \ heads u).card ≤ peak i (pat u e (NineAssembly.label q).1) (e (NineAssembly.label q).2) := by
  obtain ⟨a,b,ab,an,bn,cost⟩ := Third.fee q u ok mem
  let p := (NineAssembly.label q).1
  let h := (NineAssembly.label q).2
  have ax : e h≠ e a := fun eq=>an (e.injective eq).symm
  have bx : e h≠ e b := fun eq=>bn (e.injective eq).symm
  have fx := Ledger.posFee i (pat u e p) ax bx (fun eq=>ab (e.injective eq))
  simp only [patMem] at fx
  rw [← sizes a, ← sizes b] at fx
  apply cost.trans
  simpa only [col,Finset.mem_filter,Finset.mem_univ,true_and,
        Third.f1,Third.f2,Ledger.fee1,Ledger.fee2,p,h] using fx

theorem sumUnion (u : Finset V) (F:V→Nat) (qs:List (List V))
    (fresh : (qs.map NineAssembly.label).toFinset.card=qs.length)
    (fee : ∀q∈qs, (S q \ heads u).card ≤ F (NineAssembly.label q)) :
    (CountNine.unions (fun q=>S q \ heads u) qs).card ≤ ∑v∈(qs.map NineAssembly.label).toFinset,F v := by
  induction qs with
  | nil => simp [CountNine.unions]
  | cons q tail ih =>
    let r := NineAssembly.label q
    let s := (tail.map NineAssembly.label).toFinset
    have ls : s.card≤tail.length := by simpa [s] using (List.toFinset_card_le (tail.map NineAssembly.label))
    have key : (insert r s).card=tail.length+1 := by
      simpa only [r,s,List.map_cons,List.toFinset_cons,List.length_cons] using fresh
    have free : r∉s := by
      intro present
      rw [Finset.insert_eq_of_mem present] at key
      omega
    rw [Finset.card_insert_of_notMem free] at key
    have remaining := ih (show s.card=tail.length by omega) (fun a ha => fee a (List.mem_cons_of_mem _ ha))
    have beginCost := fee q List.mem_cons_self
    have join := Finset.card_union_le (S q \ heads u) (CountNine.unions (fun t=>S t \ heads u) tail)
    simp only [List.map_cons,List.toFinset_cons]
    change _ ≤ ∑v∈insert r s,F v
    rw [Finset.sum_insert free]
    change ((S q \ heads u) ∪ _).card ≤ _
    change _ ≤ ∑v∈s,F v at remaining
    change _ ≤ F r at beginCost
    omega

theorem fifteenMissing (qs : List (List V)) (limq : qs.length≤15)
    (legal : ∀q∈qs,NineAssembly.legal q) : 32 ≤ (U \ CountNine.unions S qs).card := by
  classical
  let ls := qs.map NineAssembly.label
  let u := ls.toFinset
  let t : H→Fin 7 := fun h => ⟨(col u h).card,by simpa using Nat.lt_succ_of_le (Finset.card_le_univ (col u h))⟩
  have len : ls.length=qs.length := by simp [ls]
  have lim : ls.length≤15 := by omega
  have smallcard : u.card≤ls.length := List.toFinset_card_le ls
  have total : (∑h,(t h).val)=u.card := totalCols u
  have rem := remainder u
  change weight t ≤ (U \ heads u).card at rem
  let missing := U \ CountNine.unions S qs
  let covered := CountNine.unions (fun q=>S q \ heads u) qs
  have inside : U \ heads u ⊆ missing ∪ covered := by
    intro x hx
    obtain ⟨xu,xh⟩ := Finset.mem_sdiff.mp hx
    by_cases qt : ∃ q∈qs, x∈S q
    · obtain ⟨q,hq,hit⟩ := qt
      exact Finset.mem_union_right _ (CountNine.partOf _ hq (Finset.mem_sdiff.mpr ⟨hit,xh⟩))
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨xu,?_⟩
      have extract (rs : List (List V)) (take : x∈CountNine.unions S rs) : ∃ q∈rs,x∈S q := by
        induction rs with
        | nil => simp [CountNine.unions] at take
        | cons r rs ih =>
          rcases Finset.mem_union.mp take with hr|ht
          · exact ⟨r,List.mem_cons_self,hr⟩
          · obtain ⟨q,hq,hit⟩ := ih ht
            exact ⟨q,List.mem_cons_of_mem _ hq,hit⟩
      exact fun w => qt (extract qs w)
  have inc := le_trans (Finset.card_le_card inside) (Finset.card_union_le missing covered)
  have present (q) (mem:q∈qs) : NineAssembly.label q∈u :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,mem,rfl⟩)
  have grid := Ledger.grid t (by rw [total]; omega)
  change 32≤missing.card
  rcases grid with plain | ⟨fifteen,hi,shape⟩
  · have bound1 := countCap ls lim 1
    have bound2 := countCap ls lim 2
    change (ls.filter (bad 1 u)).length ≤ allowance 1 t at bound1
    change (ls.filter (bad 2 u)).length ≤ allowance 2 t at bound2
    change 347+6*allowance 1 t+6*allowance 2 t≤weight t at plain
    have cost := totalFee u qs legal (fun q mem=>present q mem)
    change covered.card ≤ 21*qs.length+6*(ls.filter (bad 1 u)).length+6*(ls.filter (bad 2 u)).length at cost
    omega
  · let e := Equiv.ofBijective (Ledger.rank t) (show Function.Bijective (Ledger.rank t) from
      ⟨hi,Finite.injective_iff_surjective.mp hi⟩)
    let i := Ledger.family t
    have sizes (h:H) : (col u h).card=ty i (e h) := shape h
    have fresh : (qs.map NineAssembly.label).toFinset.card=qs.length := by
      change u.card=qs.length
      omega
    have lower := money u e i sizes
    change (∑v∈u,peak i (pat u e v.1) (e v.2))+32 ≤ weight t at lower
    have cost := sumUnion u (fun v=>peak i (pat u e v.1) (e v.2)) qs fresh
      (fun q mem=>each u e i sizes q (legal q mem) (present q mem))
    change covered.card≤∑v∈u,peak i (pat u e v.1) (e v.2) at cost
    omega
end PEqualNP.Outside.L_meta_9471.Pay

namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity

theorem suffixCharts (pre tail : List C) (run : IsRUPRun (PHP 6 5) (tail ++ pre)) :
    ∃ bank : List (List V), bank.length = tail.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → (∀d∈pre,Sat x d) → (∃c∈tail,¬Sat x c) →
        ∃ch∈bank,Captured ch x := by
  classical
  induction tail with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons c tail ih =>
    change IsRUPRun (PHP 6 5) (c :: (tail ++ pre)) at run
    cases run with
    | learn earlier pay =>
      obtain ⟨bank,cost,legal,cover⟩ := ih earlier
      let A : Set Xt := {x | OneHot x ∧ (∀ d∈tail ++ pre,Sat x d) ∧ ¬Sat x c}
      obtain ⟨ch,ok,owns⟩ := paidChart (A:=A) pay (fun x m => m.1.1)
        (fun x m => m.1.2) (fun d hd x m => m.2.1 d hd) (fun x m => m.2.2)
      refine ⟨ch::bank,by simp [cost],?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · exact ok
        · exact legal _ h
      · intro x hot init loss
        by_cases old : ∃d∈tail, ¬Sat x d
        · obtain ⟨q,hq,found⟩ := cover x hot init old
          exact ⟨q,List.mem_cons_of_mem _ hq,found⟩
        · have keep : ∀d∈tail, Sat x d := by
            intro d hd
            by_contra bad
            exact old ⟨d,hd,bad⟩
          have all : ∀d∈tail ++ pre, Sat x d := by
            intro d hd
            rcases List.mem_append.mp hd with h|h
            · exact keep _ h
            · exact init _ h
          obtain ⟨d,hd,bad⟩ := loss
          rcases List.mem_cons.mp hd with rfl|h
          · exact ⟨ch,List.mem_cons_self,owns x ⟨hot,all,bad⟩⟩
          · exact (bad (keep _ h)).elim
end PEqualNP.Outside.L_meta_9471.BoundedFamilies


namespace PEqualNP.Outside.L_meta_9471.Seventeenth
open NineBoard PEqualNP.ProofComplexity PEqualNP.Search
theorem firstPaid (a:Clause V) (tail:List (Clause V)) (run:IsRUPRun (PHP 6 5) (tail++[a])) :
    IsRUP (PHP 6 5) a := by
  induction tail with
  | nil =>
    cases run with
    | learn prev step => simpa using step
  | cons c cs ih =>
    change IsRUPRun _ (c::(cs++[a])) at run
    cases run with | learn prev _ => exact ih prev

theorem lower17 (cs:List (Clause V)) (run:IsRUPRun (PHP 6 5) cs) (final:(∅:Clause V)∈cs) :
    17≤cs.length := by
  classical
  by_contra short
  cases rev : cs.reverse with
  | nil =>
    have none : cs=[] := by simpa using congrArg List.reverse rev
    simp [none] at final
  | cons a back =>
    have split : cs=back.reverse++[a] := by simpa using congrArg List.reverse rev
    rw [split] at run final short
    have left := FirstRaw.price a (firstPaid a back.reverse run)
    obtain ⟨qs,cost,ok,cov⟩ := BoundedFamilies.suffixCharts [a] back.reverse run
    have budget : qs.length≤15 := by simp only [List.length_append,List.length_cons,List.length_nil] at short; omega
    have right := Pay.fifteenMissing qs budget ok
    have inside : U \ CountNine.unions S qs ⊆ FirstRaw.lost a := by
      intro x hx
      obtain ⟨xu,missing⟩ := Finset.mem_sdiff.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨xu,?_⟩
      intro sat
      have earlier : ∀d∈[a],BoundedFamilies.Sat (bit x) d := by simpa using sat
      have no : ¬BoundedFamilies.Sat (bit x) (∅:Clause V) := by simp [BoundedFamilies.Sat]
      have inTail : (∅:Clause V)∈back.reverse := (List.mem_append.mp final).resolve_right (fun h=>no (earlier _ h))
      obtain ⟨q,hq,cap⟩ := cov (bit x) (NineAssembly.hot x) earlier ⟨∅,inTail,no⟩
      exact missing (CountNine.partOf S hq (Finset.mem_filter.mpr ⟨xu,(NineAssembly.readChart q x).mp cap⟩))
    have bound := Finset.card_le_card inside
    omega
end PEqualNP.Outside.L_meta_9471.Seventeenth
