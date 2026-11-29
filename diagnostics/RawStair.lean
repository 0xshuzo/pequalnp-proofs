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
namespace PEqualNP.Outside.L_meta_9471.Stair
open PEqualNP.ProofComplexity PEqualNP.Search NineBoard
abbrev Doms := P → Finset H
def fits (D : Doms) (x : X) := ∀p, x p ∈ D p
def trim (D : Doms) (p : P) (h : H) : Doms := fun r => if r=p then D r else (D r).erase h

def peels (D : Doms) : List V → Prop
  | [] => ∃q, D q=∅
  | (p,h)::ls => (∃q,D q=∅) ∨ (D p ⊆ {h} ∧ peels (trim D p h) ls)

theorem chartPeels (ls : List V) (D : Doms)
    (cov : ∀x, fits D x → BoundedFamilies.Captured ls (bit x)) : peels D ls := by
  classical
  induction ls generalizing D with
  | nil =>
    by_contra no
    have alive : ∀p,(D p).Nonempty := fun p => Finset.nonempty_iff_ne_empty.mpr (fun eq => no ⟨p,eq⟩)
    exact cov (fun p=>(alive p).choose) (fun p=>(alive p).choose_spec)
  | cons v ls ih =>
    obtain ⟨p,h⟩ := v
    by_cases empty : ∃q,D q=∅
    · exact Or.inl empty
    right
    have alive : ∀q,(D q).Nonempty := fun q => Finset.nonempty_iff_ne_empty.mpr (fun eq=>empty ⟨q,eq⟩)
    constructor
    · intro k hk
      let x : X := Function.update (fun q=>(alive q).choose) p k
      have fit : fits D x := by
        intro q
        by_cases e:q=p
        · subst q; simpa [x] using hk
        · simpa [x,e] using (alive q).choose_spec
      have seen := (cov x fit).1
      have eq : k=h := by simpa [bit,x] using seen
      exact Finset.mem_singleton.mpr eq
    · apply ih
      intro x fit
      have old : fits D x := by
        intro q
        have z := fit q
        by_cases e:q=p
        · simpa [trim,e] using z
        · exact Finset.mem_of_mem_erase (by simpa [trim,e] using z : x q ∈ (D q).erase h)
      have cap := (cov x old).2
      apply cap.resolve_left
      rintro ⟨q,ne,hit⟩
      have z : x q ∈ (D q).erase h := by simpa [trim,ne] using fit q
      exact (Finset.mem_erase.mp z).1 (by simpa [bit] using hit)

theorem rawPeels (c : Clause V) (paid : IsRUP (PHP 6 5) c) (D : Doms)
    (miss : ∀x, fits D x → ¬BoundedFamilies.Sat (bit x) c) :
    ∃ls, NineAssembly.legal ls ∧ peels D ls := by
  classical
  let A : Set BoundedFamilies.Xt := {y | ∃x, fits D x ∧ y=bit x}
  have pay : IsRUP (PHP 6 5 ∪ {q | q∈([] : List (Clause V))}) c := by simpa using paid
  obtain ⟨ls,legal,cov⟩ := BoundedFamilies.paidChart (prior:=[]) (A:=A) pay
    (by rintro _ ⟨x,_,rfl⟩; exact (NineAssembly.hot x).1)
    (by rintro _ ⟨x,_,rfl⟩; exact (NineAssembly.hot x).2)
    (by simp) (by rintro _ ⟨x,h,rfl⟩; exact miss x h)
  exact ⟨ls,legal,chartPeels ls D (fun x hx => cov (bit x) ⟨x,hx,rfl⟩)⟩
end PEqualNP.Outside.L_meta_9471.Stair
