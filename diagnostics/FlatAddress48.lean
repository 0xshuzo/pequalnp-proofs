import PEqualNP.Defs
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

theorem ordered (n : ℕ) (D : Circuit) (h : PEqualNP.TopForm.IsAO2 n D) (w : ℕ) :
    Monotone (fun x : Fin n → Bool => (D.wires (List.ofFn x)).getD w false) := by
  let C : Circuit := ⟨D.gates,w⟩
  have hm : PEqualNP.MetaComplexity.Monotone2 C := by
    intro g hg
    exact ⟨h.1 g hg,by have eq := h.2.2 g hg; omega⟩
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  exact cmono C hm n x y hxy

end PlaneOrdered

namespace Promise17245
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev W := Fin 26
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def vec (X Y : Finset V) (i : W) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val∈X) else decide (Fin.ofNat 13 i.val∈Y)
def pts (x : W → Bool) := Finset.univ.filter fun p : V => x (Fin.castAdd 13 p)=true
def lns (x : W → Bool) := Finset.univ.filter fun l : V => x (Fin.natAdd 13 l)=true
theorem rebuild (x : W → Bool) : vec (pts x) (lns x)=x := by
  funext i
  unfold vec
  split <;> rename_i hi
  · have eq : Fin.castAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change i.val%13=i.val; omega)
    simp [pts]
    exact congrArg x eq
  · have eq : Fin.natAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change 13+i.val%13=i.val; have := i.isLt; omega)
    simp only [lns,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    cases x i <;> rfl
end Promise17245

namespace TerminalStars6530
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Promise17245
abbrev X := W → Bool
abbrev Flag := V × V
def pt (z : Flag) : W := Fin.castAdd 13 z.1
def ln (z : Flag) : W := Fin.natAdd 13 z.2
def flags : Finset Flag := Finset.univ.filter fun e => Inc e.1 e.2
def hasEdge (x : X) : Prop :=
  ∃p l : V, Inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def singletonInput (a : W) : X := fun v => decide (v=a)
def pair (a b : W) : X := fun v => decide (v=a ∨ v=b)
def adj (a b : W) : Bool :=
  decide ((a.val<13 ∧ 13≤b.val ∨ b.val<13 ∧ 13≤a.val) ∧
    (a.val+b.val)%13 ∈ ([0,1,3,9] : List Nat))
def closed (a v : W) : Bool := decide (v=a) || adj a v
def away (a : W) : Finset Flag := flags.filter fun z =>
  closed a (pt z)=false ∧ closed a (ln z)=false
def outside (a : W) : Finset Flag := flags.filter fun z => pt z ≠ a ∧ ln z ≠ a
theorem away_count : ∀a, (away a).card=36 := by decide +kernel
theorem outside_count : ∀a, (outside a).card=48 := by decide +kernel
theorem c4 : ∀a b c d : W, a≠b → c≠d → adj a c=true → adj a d=true →
    adj b c=true → adj b d=false := by decide +kernel
theorem symm : ∀a b, adj a b=adj b a := by decide +kernel
theorem pairEdge : ∀a b, hasEdge (pair a b) ↔ adj a b=true := by
  unfold hasEdge
  decide +kernel
def wire (C : Circuit) (k : Nat) (x : X) := (C.wires (List.ofFn x)).getD k false
def exactPair (C : Circuit) (a b : Nat) : Prop :=
  ∀P L : Finset V, GateOp.and.eval ([a,b].map (fun w => wire C w (vec P L)))=true ↔
    ∃p∈P,∃l∈L,Inc p l
def S (C : Circuit) (k : Nat) := Finset.univ.filter fun a : W =>
  wire C k (singletonInput a)=true
theorem decode {C a b} (h : exactPair C a b) (x : X) :
    wire C a x=true ∧ wire C b x=true ↔ hasEdge x := by
  have step := h (pts x) (lns x)
  rw [rebuild] at step
  change (wire C a x && (wire C b x && true))=true ↔ _ at step
  simp only [Bool.and_true,Bool.and_eq_true] at step
  rw [step]
  constructor
  · rintro ⟨p,hp,l,hl,ed⟩
    exact ⟨p,l,ed,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hl).2⟩
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,ed⟩
theorem liftWire (C : Circuit) (h : Monotone2 C) (k : Nat) (v a b : W)
    (hv : v=a ∨ v=b) (yes : wire C k (singletonInput v)=true) : wire C k (pair a b)=true := by
  let D : Circuit := ⟨C.gates,k⟩
  have hd : Monotone2 D := h
  apply PlaneOrdered.cmono D hd 26 (singletonInput v) (pair a b) _ yes
  intro i
  apply Bool.le_iff_imp.mpr
  intro hi
  have eq : i=v := of_decide_eq_true hi
  apply decide_eq_true
  simpa only [eq] using hv
theorem cross {C a b} (h : Monotone2 C) (e : exactPair C a b) :
    ∀u∈S C a,∀v∈S C b, adj u v=true := by
  intro u hu v hv
  apply (pairEdge u v).mp
  apply (decode e _).mp
  exact ⟨liftWire C h a u u v (Or.inl rfl) (Finset.mem_filter.mp hu).2,
    liftWire C h b v u v (Or.inr rfl) (Finset.mem_filter.mp hv).2⟩
theorem shape {A B : Finset W} (h : ∀u∈A,∀v∈B,adj u v=true) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃k, (A={k} ∨ B={k}) ∧ ∀v∈A∪B, closed k v=true := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  by_cases one : ∀w∈A,w=u
  · have ea : A={u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu,one⟩
    refine ⟨u,Or.inl ea,?_⟩
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · simp [closed,one w hw]
    · simp [closed,h u hu w hw]
  · push_neg at one
    obtain ⟨z,hz,hzu⟩ := one
    have only (w : W) (hw : w∈B) : w=v := by
      by_contra hne
      have bad := c4 z u w v hzu hne (h z hz w hw) (h z hz v hv) (h u hu w hw)
      rw [h u hu v hv] at bad
      contradiction
    have eb : B={v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv,only⟩
    refine ⟨v,Or.inr eb,?_⟩
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · have same : adj v w=true := (symm v w).trans (h w hw v hv)
      simp [closed,same]
    · simp [closed,only w hw]
def doubleFlags (C : Circuit) (a b : Nat) : Finset Flag :=
  flags.filter fun z => pt z ∉ S C a ∪ S C b ∧ ln z ∉ S C a ∪ S C b
def splitFlags (C : Circuit) (a b : Nat) : Finset Flag :=
  flags.filter fun z => (pt z ∈ S C a ∧ ln z ∈ S C b) ∨ (ln z ∈ S C a ∧ pt z ∈ S C b)
theorem bounds {C a b} (h : Monotone2 C) (e : exactPair C a b)
    (ha : (S C a).Nonempty) (hb : (S C b).Nonempty) :
    36≤(doubleFlags C a b).card ∧ 48≤(flags \ splitFlags C a b).card := by
  obtain ⟨k,one,sub⟩ := shape (cross h e) ha hb
  constructor
  · rw [←away_count k]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨flag,pp,ll⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨flag,fun y => by rw [sub _ y] at pp; contradiction,
      fun y => by rw [sub _ y] at ll; contradiction⟩
  · rw [←outside_count k]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨flag,pp,ll⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨flag,?_⟩
    intro hh
    have hh' := (Finset.mem_filter.mp hh).2
    rcases one with eo|eo <;> rw [eo] at hh' <;>
      simp only [Finset.mem_singleton] at hh' <;> tauto
end TerminalStars6530
namespace TerminalStars6530
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Promise17245

def boost (x : X) (a : W) : X := fun i => x i || decide (i=a)
def Agree (f : X → Bool) (x : X) : Prop := f x=true ↔ hasEdge x
theorem monotoneWire (C : Circuit) (hm : Monotone2 C) (w : Nat) : Monotone (wire C w) := by
  intro x y sub
  let D : Circuit := ⟨C.gates,w⟩
  have hd : Monotone2 D := hm
  exact Bool.le_iff_imp.mpr (PlaneOrdered.cmono D hd 26 x y sub)
theorem leBoost (x : X) (a : W) : x ≤ boost x a := by
  intro i
  apply Bool.le_iff_imp.mpr
  intro hi
  simp [boost,hi]
theorem singletonBoost (x : X) (a : W) : singletonInput a ≤ boost x a := by
  intro i
  apply Bool.le_iff_imp.mpr
  intro hi
  have e : i=a := of_decide_eq_true hi
  simp [e,boost]
theorem flagAdj : ∀p l : V, Inc p l → adj (Fin.castAdd 13 p) (Fin.natAdd 13 l)=true := by decide +kernel
theorem boostEdge (a : W) (x : X) (off : ∀v,x v=true → adj a v=false) :
    hasEdge (boost x a) → hasEdge x := by
  rintro ⟨p,l,ed,hp,hl⟩
  have ad := flagAdj p l ed
  change (x _ || decide (_=a))=true at hp hl
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hp hl
  rcases hp with hp|hp <;> rcases hl with hl|hl
  · exact ⟨p,l,ed,hp,hl⟩
  · rw [hl] at ad
    have bad := off _ hp
    rw [symm,ad] at bad
    contradiction
  · rw [hp] at ad
    rw [off _ hl] at ad
    contradiction
  · have noSame : Fin.castAdd 13 p ≠ Fin.natAdd 13 l := by
      intro eq
      have eq' := congrArg Fin.val eq
      change p.val=13+l.val at eq'
      omega
    exact (noSame (hp.trans hl.symm)).elim
theorem guardRestriction {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b)
    (u : W) (hu : u∈S C a) (x : X) (off : ∀v,x v=true → adj u v=false) :
    Agree (wire C b) x := by
  constructor
  · intro yes
    have ha := Bool.le_iff_imp.mp (monotoneWire C hm a (singletonBoost x u)) (Finset.mem_filter.mp hu).2
    have hb := Bool.le_iff_imp.mp (monotoneWire C hm b (leBoost x u)) yes
    exact boostEdge u x off ((decode ex _).mp ⟨ha,hb⟩)
  · intro yes
    exact ((decode ex _).mpr yes).2
theorem flipPair {C : Circuit} {a b : Nat} (ex : exactPair C a b) : exactPair C b a := by
  intro P L
  have e := ex P L
  change (_ && (_ && true))=true ↔ _ at e ⊢
  simpa only [Bool.and_true,Bool.and_eq_true,and_comm] using e
def coreVertices (u v : W) : Finset W := Finset.univ.filter fun w => adj u w=false ∧ adj v w=false
def coreFlags (u v : W) : Finset Flag := flags.filter fun f => pt f∈coreVertices u v ∧ ln f∈coreVertices u v
theorem coreCounts : ∀u v, adj u v=true → (coreVertices u v).card=18 ∧ (coreFlags u v).card=27 := by decide +kernel
theorem sameCore {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b) {u v : W}
    (hu : u∈S C a) (hv : v∈S C b) :
    (coreVertices u v).card=18 ∧ (coreFlags u v).card=27 ∧
    ∀x : X,(∀w,x w=true → w∈coreVertices u v) → Agree (wire C a) x ∧ Agree (wire C b) x := by
  have ad := cross hm ex _ hu _ hv
  obtain ⟨m,n⟩ := coreCounts u v ad
  refine ⟨m,n,?_⟩
  intro x mask
  exact ⟨guardRestriction hm (flipPair ex) v hv x (fun w h => (Finset.mem_filter.mp (mask w h)).2.2),
    guardRestriction hm ex u hu x (fun w h => (Finset.mem_filter.mp (mask w h)).2.1)⟩
theorem distinguish : ∀a v : W, a≠v → ∃k : W,adj a k=false ∧ adj v k=true := by decide +kernel
theorem essential25 {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b) {u : W}
    (hu : u∈S C a) (v : W) (different : u≠v) :
    ∃x y : X, x u=true ∧ y u=true ∧ (∀i,i≠v → x i=y i) ∧ wire C b x=false ∧ wire C b y=true := by
  obtain ⟨k,uk,vk⟩ := distinguish _ _ different
  let x := pair u k
  let y := boost x v
  have hit : wire C a x=true := liftWire C hm a u u k (Or.inl rfl) (Finset.mem_filter.mp hu).2
  have no : wire C b x=false := by
    cases h : wire C b x with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (uk.symm.trans ((pairEdge u k).mp ((decode ex x).mp ⟨hit,h⟩))))
  have pos : hasEdge y := by
    obtain ⟨p,l,edge,hp,hl⟩ := (pairEdge v k).mpr vk
    have sub (j : W) (h : pair v k j=true) : y j=true := by
      have h' : j=v ∨ j=k := of_decide_eq_true h
      rcases h' with rfl|rfl <;> simp [y,boost,x,pair]
    exact ⟨p,l,edge,sub _ hp,sub _ hl⟩
  refine ⟨x,y,by simp [x,pair],by simp [x,y,boost,pair],?_,no,((decode ex y).mpr pos).2⟩
  intro i hi
  simp [y,boost,hi]
end TerminalStars6530
namespace TerminalStars6530
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Promise17245

def Ignores (C : Circuit) (w : Nat) (v : W) : Prop :=
  ∀x y : X,(∀i,i≠v → x i=y i) → wire C w x=wire C w y
theorem omittedNeighbors {C a b} (ex : exactPair C a b) {v : W} (hOmit : Ignores C a v) :
    ∀w : W,adj v w=true → w∈S C a := by
  intro w hw
  have yes := ((decode ex _).mpr ((pairEdge v w).mpr hw)).1
  have eq := hOmit (pair v w) (singletonInput w) (by intro i hi; simp [pair,singletonInput,hi])
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans yes⟩
end TerminalStars6530
namespace TerminalStars6530
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Promise17245
def rays (v : W) := Finset.univ.filter fun u : W => adj v u=true
def activeTwo (v : W) (x : X) := Finset.univ.filter fun w : W =>
    x w=true ∧ ∃u∈rays v,adj u w=true
theorem rays_four : ∀v : W, (rays v).card=4 := by decide +kernel
theorem everyRay {C a b} (hm : Monotone2 C) (ex : exactPair C a b)
    {v : W} (hi : Ignores C a v) {x : X} (bad : ¬hasEdge x) (on : wire C b x=true) :
    ∀u∈rays v,∃w,x w=true ∧ adj u w=true := by
  intro u hu
  by_contra h
  have off (w : W) (hw : x w=true) : adj u w=false := by
    cases hv : adj u w with
    | false => rfl
    | true => exact (h ⟨w,hw,hv⟩).elim
  exact bad ((guardRestriction hm ex u (omittedNeighbors ex hi u (Finset.mem_filter.mp hu).2)
    x off).mp on)
theorem fourActive {C a b} (hm : Monotone2 C) (ex : exactPair C a b)
    {v : W} (hi : Ignores C a v) {x : X} (zero : x v=false) (bad : ¬hasEdge x)
    (on : wire C b x=true) : 4≤(activeTwo v x).card := by
  classical
  have takeOne (u : ↥(rays v)) : ∃w,x w=true ∧ adj u.val w=true :=
    everyRay hm ex hi bad on u.val u.property
  choose pick spec using takeOne
  have mem (u : ↥(rays v)) : pick u ∈ activeTwo v x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(spec u).1,?_⟩
    exact ⟨u.val,u.property,(spec u).2⟩
  let f : ↥(rays v) → ↥(activeTwo v x) := fun u => ⟨pick u,mem u⟩
  have inj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    by_contra hpq
    have same : pick p=pick q := congrArg Subtype.val he
    have vw : v≠pick p := fun eq => Bool.false_ne_true (zero.symm.trans (by rw [eq]; exact (spec p).1))
    have v1 := (Finset.mem_filter.mp p.property).2
    have v2 := (Finset.mem_filter.mp q.property).2
    have anti := c4 v (pick p) p.val q.val vw hpq v1 v2 ((symm (pick p) p.val).trans (spec p).2)
    have yes : adj (pick p) q.val=true := (symm (pick p) q.val).trans (by rw [same]; exact (spec q).2)
    exact Bool.false_ne_true (anti.symm.trans yes)
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,rays_four] using h
end TerminalStars6530

namespace Short18950
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TerminalStars6530 Promise17245
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

/-- The allowed gates: AND, OR, NOT reading at most two wires. -/
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem omittedAt {C : Circuit} {a : ℕ} (hm : Monotone2 C) (internal : 26≤a)
    (bounds : a<26+C.size) : ∃ I : Finset W, 50≤a+I.card ∧ ∀v∈I,Ignores C a v := by
  classical
  let n := a+1-26
  let pre := C.gates.take n
  let S := (suppsFrom pre (inputSupps 26)).getD a ∅
  have hread (x : X) : wire C a x = (wiresFrom pre (List.ofFn x)).getD a false := by
    change (PlaneOrdered.wf C.gates _).getD a false = (PlaneOrdered.wf (C.gates.take n) _).getD a false
    conv_lhs => rw [← List.take_append_drop n C.gates]
    apply PlaneOrdered.wf_prefix
    rw [List.length_ofFn,List.length_take]
    change a < 26 + min n C.gates.length
    change a < 26 + C.gates.length at bounds
    dsimp [n]
    omega
  have oks : ∀ g ∈ pre, Ok g := by
    intro g hg
    have data := hm g (List.mem_of_mem_take hg)
    exact ⟨by rcases data.1 with h | h <;> simp_all [Set.mem_insert_iff,Set.mem_singleton_iff],data.2⟩
  have cost := cnt_suppsFrom pre 0 (inputSupps 26) oks cnt_inputs {a}
  simp only [Finset.singleton_biUnion,Finset.card_singleton,Nat.zero_add] at cost
  change S.card ≤ pre.length+1 at cost
  have hs : pre.length ≤ n := by simp [pre,List.length_take]
  refine ⟨Sᶜ,?_,?_⟩
  · have hcard : (Sᶜ).card=26-S.card := by simp [Finset.card_compl]
    dsimp [n] at hs
    omega
  · intro v hv x y h
    rw [hread,hread]
    apply (agree_wiresFrom x y pre _ _ _ (agree_inputs _ _)).2.2 a
    intro k hk
    exact h k (fun eq => Finset.mem_compl.mp hv (eq ▸ hk))

theorem shortPencil {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (bounds : a<26+C.size) (short : a<50) :
    ∃ v : W, Ignores C a v ∧ ∀x : X, x v=false → (activeTwo v x).card≤3 →
      (wire C b x=true ↔ hasEdge x) := by
  obtain ⟨I,sz,hi⟩ := omittedAt hm internal bounds
  have hn : 0<I.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hn
  refine ⟨v,hi v hv,?_⟩
  intro x off small
  constructor
  · intro on
    by_contra bad
    have := fourActive hm ex (hi v hv) off bad on
    omega
  · intro hit
    exact ((decode ex x).mpr hit).2
end Short18950


namespace PEqualNP.Outside.L_meta_18950.SmallWitness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm
  PEqualNP.HeptadCover PEqualNP.GenericRejection

private lemma foldl_append_length {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_append_getD_lt {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (k : ℕ) (hk : k < acc.length) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hk' : k < (acc ++ [f acc a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih (acc ++ [f acc a]) hk']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]

private lemma foldl_append_getD_gate {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD (acc.length + j) d =
      f ((l.take j).foldl (fun w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    have h1 := (List.take_append_drop j l).symm
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]
    exact h1
  have hget : l.getD j defaultA = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set pre := (l.take j).foldl (fun w g => w ++ [f w g]) acc
  have hprelen : pre.length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
    rw [List.length_append, List.length_singleton, hprelen]
    omega
  rw [foldl_append_getD_lt f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
  rw [List.getD_eq_getElem?_getD, ← hprelen]
  simp

private lemma foldl_append_take_getD {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j i : ℕ) (hj : j ≤ l.length) (hi : i < acc.length + j) :
    ((l.take j).foldl (fun w g => w ++ [f w g]) acc).getD i d =
      (l.foldl (fun w g => w ++ [f w g]) acc).getD i d := by
  have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hprelen : ((l.take j).foldl (fun w g => w ++ [f w g]) acc).length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left hj]
  rw [foldl_append_getD_lt f (l.drop j) _ d i (hprelen ▸ hi)]

private lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

private lemma lt_gates_of_and {C : Circuit} {j : ℕ} (hop : (gateAt C j).op = GateOp.and) :
    j < C.gates.length := by
  by_contra hge
  push Not at hge
  have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl
  rw [hdef] at hop
  cases hop

private lemma gateOp_and_or {C : Circuit} (hMono : Monotone2 C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
  have h := (hMono (gateAt C j) (gateAt_mem hj)).1
  simpa using h

private lemma gate_inputs_len_le {C : Circuit} (hMono : Monotone2 C) {j : ℕ}
    (hj : j < C.gates.length) :
    (gateAt C j).inputs.length ≤ 2 :=
  (hMono (gateAt C j) (gateAt_mem hj)).2

private lemma wires_length (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  unfold Circuit.wires
  exact foldl_append_length _ C.gates inp

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) {w : ℕ}
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [wires_length]; exact hw

private lemma wires_getD_input (C : Circuit) (inp : List Bool) {w : ℕ} (hw : w < inp.length) :
    (C.wires inp).getD w false = inp.getD w false := by
  unfold Circuit.wires
  exact foldl_append_getD_lt _ C.gates inp false w hw

private lemma wires_getD_gate {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {j : ℕ} (hj : j < C.gates.length) :
    (C.wires inp).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun w => (C.wires inp).getD w false) := by
  unfold Circuit.wires
  have hgate := foldl_append_getD_gate
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates inp false j hj ⟨GateOp.or, []⟩
  rw [hlen] at hgate
  rw [hgate]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := by
    rw [hlen]
    exact hRB j hj i hi
  exact foldl_append_take_getD _ C.gates inp false j i (Nat.le_of_lt hj) hilt

private lemma orSets_length (n : ℕ) (C : Circuit) :
    (orSets n C).length = C.gates.length := by
  unfold orSets orStep
  rw [foldl_append_length]
  simp

private lemma orSets_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (orSets n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [orSets_length]; exact hj

private lemma orSets_getD_lt_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    (orSets n C).getD j [] =
      j :: ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (orSets n C).getD (w - n) []) := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = _
  rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
  congr 1
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma orSets_getD_lt_not_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op ≠ GateOp.or) :
    (orSets n C).getD j [] = [j] := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = [j]
  rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]

private lemma orReaches_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (w g : ℕ) :
    OrReaches n C w g ↔
      ∃ j < C.gates.length, w = n + j ∧
        (g = j ∨ ((gateAt C j).op = GateOp.or ∧ ∃ u ∈ (gateAt C j).inputs, OrReaches n C u g)) := by
  constructor
  · rintro ⟨hnw, hmem⟩
    have hlt : w - n < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [orSets_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨w - n, hlt, by omega, ?_⟩
    by_cases hop : (gateAt C (w - n)).op = GateOp.or
    · rw [orSets_getD_lt_or n C hlt hop, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨u, hu, hgu⟩
        rw [List.mem_filter, decide_eq_true_eq] at hu
        exact ⟨hop, u, hu.1, hu.2.1, hgu⟩
    · rw [orSets_getD_lt_not_or n C hlt hop, List.mem_singleton] at hmem
      exact Or.inl hmem
  · rintro ⟨j, hj, rfl, hcase⟩
    refine ⟨Nat.le_add_right n j, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hcase with rfl | ⟨hop, u, hu, hnu, hgu⟩
    · by_cases hop : (gateAt C g).op = GateOp.or
      · rw [orSets_getD_lt_or n C hj hop]; exact List.mem_cons_self
      · rw [orSets_getD_lt_not_or n C hj hop]; exact List.mem_singleton_self g
    · rw [orSets_getD_lt_or n C hj hop, List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨u, ?_, hgu⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, hnu, hRB j hj u hu⟩

private lemma orReaches_self {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j : ℕ} (hj : j < C.gates.length) :
    OrReaches n C (n + j) j :=
  (orReaches_iff hRB (n + j) j).mpr ⟨j, hj, rfl, Or.inl rfl⟩

private lemma orReaches_le {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g → n + g ≤ w ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, u, hu, hug⟩⟩
    · exact ⟨le_rfl, hj⟩
    · have hlt : u < n + j := hRB j hj u hu
      have hrec := ih _ hlt g hug
      exact ⟨by omega, hrec.2⟩

private lemma orReaches_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g h : ℕ, OrReaches n C w g → OrReaches n C (n + g) h → OrReaches n C w h := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g h hwg hgh
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hgh
    · have hrec := ih _ (hRB j hj u hu) g h hug hgh
      exact (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hrec⟩⟩

private lemma orReaches_parent {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      w = n + g ∨
        ∃ h < C.gates.length, (gateAt C h).op = GateOp.or ∧ OrReaches n C w h ∧
          n + g ∈ (gateAt C h).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact Or.inl rfl
    · right
      rcases ih _ (hRB j hj u hu) g hug with rfl | ⟨h, hh, hhop, hreach, hmem⟩
      · exact ⟨j, hj, hop, orReaches_self hRB hj, hu⟩
      · exact ⟨h, hh, hhop,
          (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hreach⟩⟩, hmem⟩

private lemma wires_true_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w g : ℕ, OrReaches n C w g →
      (C.wires inp).getD (n + g) false = true → (C.wires inp).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg hg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hg
    · have hut : (C.wires inp).getD u false = true := ih u (hRB j hj u hu) g hug hg
      rw [wires_getD_gate hRB inp hlen hj, hop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      exact ⟨u, hu, hut⟩

private lemma cones_length (n : ℕ) (C : Circuit) :
    (cones n C).length = C.gates.length := by
  unfold cones coneStep
  rw [foldl_append_length]
  simp

private lemma cones_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (cones n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [cones_length]; exact hj

private lemma cones_getD_lt (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    (cones n C).getD j [] =
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (w - n) :: (cones n C).getD (w - n) []) := by
  unfold cones coneStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) =>
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++
      [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change (((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
      (fun w => (w - n) :: pre.getD (w - n) [])) = _
  rw [hprelen]
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  congr 1
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma inCone_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (i j : ℕ) :
    InCone n C i j ↔
      j < C.gates.length ∧
        ∃ w ∈ (gateAt C j).inputs, n ≤ w ∧ (i = w - n ∨ InCone n C i (w - n)) := by
  unfold InCone
  constructor
  · intro hmem
    have hj : j < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [cones_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨hj, ?_⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap] at hmem
    rcases hmem with ⟨w, hw, hiw⟩
    rw [List.mem_filter, decide_eq_true_eq] at hw
    rw [List.mem_cons] at hiw
    exact ⟨w, hw.1, hw.2.1, hiw⟩
  · rintro ⟨hj, w, hw, hnw, hiw⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap]
    refine ⟨w, ?_, ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hw, hnw, hRB j hj w hw⟩
    · rw [List.mem_cons]
      exact hiw

private lemma inCone_lt {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, InCone n C i j → i < j ∧ j < C.gates.length := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    rw [inCone_iff hRB] at hij
    rcases hij with ⟨hj, w, hw, hnw, rfl | hrec⟩
    · have hwlt := hRB j hj w hw
      exact ⟨by omega, hj⟩
    · have hwlt := hRB j hj w hw
      have hsub := ih (w - n) (by omega) i hrec
      exact ⟨by omega, hj⟩

private lemma inCone_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ c a b : ℕ, InCone n C a b → InCone n C b c → InCone n C a c := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b hab hbc
    rw [inCone_iff hRB] at hbc
    rcases hbc with ⟨hc, w, hw, hnw, rfl | hrec⟩
    · exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hab⟩
    · have hwlt := hRB c hc w hw
      have hsub := ih (w - n) (by omega) a b hab hrec
      exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hsub⟩

private lemma inCone_of_orReaches_ne {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, OrReaches n C (n + j) i → i ≠ j → InCone n C i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hji hne
    rw [orReaches_iff hRB] at hji
    rcases hji with ⟨j', hj', heq, rfl | ⟨_, u, hu, hui⟩⟩
    · exact absurd (by omega) hne
    · rcases (by omega : j = j') with rfl
      have hnu : n ≤ u := hui.1
      have hult : u < n + j := hRB j hj' u hu
      by_cases hiu : i = u - n
      · exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inl hiu⟩
      · have hui' : OrReaches n C (n + (u - n)) i := by
          have : n + (u - n) = u := by omega
          rwa [this]
        have hsub := ih (u - n) (by omega) i hui' hiu
        exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inr hsub⟩

private lemma inCone_of_input_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j w i : ℕ} (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hwi : OrReaches n C w i) :
    InCone n C i j := by
  have hnw : n ≤ w := hwi.1
  by_cases hiw : i = w - n
  · exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inl hiw⟩
  · have hwi' : OrReaches n C (n + (w - n)) i := by
      have : n + (w - n) = w := by omega
      rwa [this]
    exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inr (inCone_of_orReaches_ne hRB (w - n) i hwi' hiw)⟩

private lemma orIn_input {n : ℕ} {C : Circuit} (i : Fin n) :
    orIn n C i.val = {i} := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
    · exact Fin.ext hu
    · omega
  · rintro rfl
    exact Or.inl rfl

private lemma orIn_ge {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {w : ℕ}
    (hw : n + C.gates.length ≤ w) :
    orIn n C w = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hwk, _, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hwk
    rcases hwk with ⟨j, hj, rfl, _⟩
    omega

private lemma orIn_and {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hjk, hkop, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hjk
    rcases hjk with ⟨j', _, heq, hcase⟩
    have hjj' : j' = j := by omega
    subst hjj'
    rcases hcase with rfl | ⟨hor, _⟩
    · rw [hop] at hkop; cases hkop
    · rw [hop] at hor; cases hor

private lemma mem_orIn_or {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin n) :
    u ∈ orIn n C (n + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ orIn n C w := by
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
    · omega
    · rw [orReaches_iff hRB] at hjk
      rcases hjk with ⟨j', _, heq, hcase⟩
      have hjj' : j' = j := by omega
      subst hjj'
      rcases hcase with rfl | ⟨_, w, hw, hwk⟩
      · exact ⟨u.val, huk, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr ⟨k, hk, hwk, hkop, huk⟩⟩
  · rintro ⟨w, hw, hEq | ⟨k, hk, hwk, hkop, huk⟩⟩
    · right
      refine ⟨j, hj, orReaches_self hRB hj, hop, ?_⟩
      rwa [hEq]
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hRB (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, w, hw, hwk⟩⟩

private lemma orIn_subset_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {w g : ℕ} (hwg : OrReaches n C w g) :
    orIn n C (n + g) ⊆ orIn n C w := by
  intro u hu
  unfold orIn at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
  · omega
  · exact Or.inr ⟨k, hk, orReaches_trans hRB w g k hwg hgk, hkop, huk⟩

private lemma wires_true_of_mem_orIn {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {w : ℕ} {i : Fin n}
    (hi : i ∈ orIn n C w) (hit : inp.getD i.val false = true) :
    (C.wires inp).getD w false = true := by
  unfold orIn at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with rfl | ⟨k, hk, hwk, hkop, hik⟩
  · rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit
  · apply wires_true_of_orReaches hRB inp hlen w k hwk
    rw [wires_getD_gate hRB inp hlen hk, hkop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    refine ⟨i.val, hik, ?_⟩
    rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit

private lemma wires_true_decomp {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (C.wires inp).getD w false = true →
      (∃ i ∈ orIn n C w, inp.getD i.val false = true) ∨
      (∃ g : ℕ, (gateAt C g).op = GateOp.and ∧ OrReaches n C w g ∧
        (C.wires inp).getD (n + g) false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwt
    by_cases hlt : w < n
    · left
      refine ⟨⟨w, hlt⟩, ?_, ?_⟩
      · rw [orIn_input ⟨w, hlt⟩]; exact Finset.mem_singleton_self _
      · rwa [wires_getD_input C inp (hlen.symm ▸ hlt)] at hwt
    · by_cases hge : n + C.gates.length ≤ w
      · exfalso
        have hf : (C.wires inp).getD w false = false :=
          wires_getD_ge C inp (by omega)
        rw [hf] at hwt
        cases hwt
      · set j := w - n
        have hwj : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        rw [hwj] at hwt ⊢
        rcases gateOp_and_or hMono hj with hand | hor
        · exact Or.inr ⟨j, hand, orReaches_self hRB hj, hwt⟩
        · rw [wires_getD_gate hRB inp hlen hj, hor] at hwt
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hwt
          rcases hwt with ⟨u, hu, hut⟩
          have hult : u < w := by
            have := hRB j hj u hu
            omega
          rcases ih u hult hut with ⟨i, hi, hit⟩ | ⟨g, hgop, hug, hgt⟩
          · exact Or.inl ⟨i, (mem_orIn_or hRB hj hor i).mpr ⟨u, hu, hi⟩, hit⟩
          · exact Or.inr ⟨g, hgop, (orReaches_iff hRB (n + j) g).mpr
              ⟨j, hj, rfl, Or.inr ⟨hor, u, hu, hug⟩⟩, hgt⟩

private lemma wires_iff_orIn_inCone {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (w < n ∨ (n ≤ w ∧ InCone n C (w - n) g)) →
      ((C.wires inp).getD w false = true ↔ ∃ i ∈ orIn n C w, inp.getD i.val false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    rcases hw with hlt | ⟨hnw, hcone⟩
    · rw [wires_getD_input C inp (hlen.symm ▸ hlt)]
      have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
      rw [heq]
      simp
    · set k := w - n
      have hwk : w = n + k := by omega
      have hkt := inCone_lt hRB g k hcone
      have hk : k < C.gates.length := by omega
      have hkop : (gateAt C k).op = GateOp.or := by
        rcases gateOp_and_or hMono hk with hand | hor
        · exfalso
          exact hNoAnd ⟨k, g, hand, hgop, hcone⟩
        · exact hor
      rw [hwk, wires_getD_gate hRB inp hlen hk, hkop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨u, hu, hut⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        rcases (ih u hult hucond).mp hut with ⟨i, hi, hit⟩
        exact ⟨i, (mem_orIn_or hRB hk hkop i).mpr ⟨u, hu, hi⟩, hit⟩
      · rintro ⟨i, hi, hit⟩
        rcases (mem_orIn_or hRB hk hkop i).mp hi with ⟨u, hu, hui⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        exact ⟨u, hu, (ih u hult hucond).mpr ⟨i, hui, hit⟩⟩

private lemma and_gate_eval_iff {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    (C.wires inp).getD (n + g) false = true ↔
      ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn n C w, inp.getD i.val false = true := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  rw [wires_getD_gate hRB inp hlen hg, hgop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mp (h w hw)
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mpr (h w hw)

private def inputSet {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn fun i : Fin n => decide (i ∈ S)

private lemma get_inputSet {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (inputSet S).getD i.val false = true ↔ i ∈ S := by
  simp [inputSet,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt]

theorem shallow_small_witness {n : ℕ} {C : Circuit}
    (hm : Monotone2 C) (rb : ReadsBack n C)
    (flat : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧ InCone n C i j)
    {w : ℕ} {S : Finset (Fin n)} (hit : (C.wires (inputSet S)).getD w false = true) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ (C.wires (inputSet T)).getD w false = true := by
  classical
  have len (T : Finset (Fin n)) : (inputSet T).length = n := by simp [inputSet]
  rcases wires_true_decomp hm rb (inputSet S) (len S) w hit with ⟨i,hi,ai⟩ | ⟨g,ga,path,ag⟩
  · refine ⟨{i},Finset.singleton_subset_iff.mpr ((get_inputSet S i).mp ai),by simp,?_⟩
    exact wires_true_of_mem_orIn rb _ (len {i}) hi ((get_inputSet {i} i).mpr (by simp))
  · let L := (gateAt C g).inputs
    have pick (u : ℕ) (hu : u ∈ L) : ∃ i ∈ orIn n C u, i ∈ S := by
      obtain ⟨i,hi,ai⟩ := (and_gate_eval_iff hm rb flat ga _ (len S)).mp ag u hu
      exact ⟨i,hi,(get_inputSet S i).mp ai⟩
    let v (u : {j // j ∈ L}) : Fin n := Classical.choose (pick u.val u.property)
    have hv (u : {j // j ∈ L}) : v u ∈ orIn n C u.val ∧ v u ∈ S :=
      Classical.choose_spec (pick u.val u.property)
    let T := (L.attach.map v).toFinset
    have inT (u : {j // j ∈ L}) : v u ∈ T := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨u,by simp,rfl⟩
    refine ⟨T,?_,?_,?_⟩
    · intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact (hv u).2
    · have bound := List.toFinset_card_le (L.attach.map v)
      have len2 : L.length ≤ 2 := gate_inputs_len_le hm (lt_gates_of_and ga)
      simpa [T] using (bound.trans (by simpa using len2))
    · apply wires_true_of_orReaches rb _ (len T) w g path
      apply (and_gate_eval_iff hm rb flat ga _ (len T)).mpr
      intro u hu
      let a : {j // j ∈ L} := ⟨u,hu⟩
      exact ⟨v a,(hv a).1,(get_inputSet T _).mpr (inT a)⟩

end PEqualNP.Outside.L_meta_18950.SmallWitness

namespace PEqualNP.Outside.L_meta_18950.SmallWitness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership Promise17245 TerminalStars6530 Short18950

private def bits (x : X) : Finset W := Finset.univ.filter fun i => x i=true

theorem omittedInSmall {C a b} (hm : Monotone2 C) (ex : exactPair C a b) {x : X}
    (free : ¬hasEdge x) (on : wire C b x=true) (small : (bits x).card ≤ 3) {v : W}
    (ign : Ignores C a v) : v ∈ bits x := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases off : x v with
  | true => rfl
  | false =>
    have rays := fourActive hm ex ign off free on
    have sub : activeTwo v x ⊆ bits x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    have le := Finset.card_le_card sub
    omega

theorem addressFromSmall {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26 ≤ a) (valid : a < 26+C.size) {x : X}
    (free : ¬hasEdge x) (on : wire C b x=true) (small : (bits x).card ≤ 3) :
    50 ≤ a + (bits x).card := by
  obtain ⟨I,price,omitted⟩ := omittedAt hm internal valid
  have sub : I ⊆ bits x := fun v hv => omittedInSmall hm ex free on small (omitted v hv)
  have le := Finset.card_le_card sub
  omega

theorem flatAddress48 {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26 ≤ a) (valid : a < 26+C.size)
    (rb : ReadsBack 26 C) (flat : ¬∃ i j, (gateAt C i).op = GateOp.and ∧
      (gateAt C j).op = GateOp.and ∧ InCone 26 C i j)
    (dirty : ∃ x : X, ¬hasEdge x ∧ wire C b x=true) : 48 ≤ a := by
  classical
  obtain ⟨x,free,on⟩ := dirty
  have eq : inputSet (bits x) = List.ofFn x := by
    apply congrArg List.ofFn
    funext i
    cases e : x i <;> simp [bits,e]
  have hp : (C.wires (inputSet (bits x))).getD b false = true := by rw [eq]; exact on
  obtain ⟨T,sub,price,onT⟩ := shallow_small_witness hm rb flat hp
  let y : X := fun i => decide (i∈T)
  have byT : bits y = T := by ext i; simp [bits,y]
  have small : (bits y).card ≤ 2 := by rwa [byT]
  have fT : ¬hasEdge y := by
    rintro ⟨p,l,ed,ap,al⟩
    exact free ⟨p,l,ed,(Finset.mem_filter.mp (sub (of_decide_eq_true ap))).2,
      (Finset.mem_filter.mp (sub (of_decide_eq_true al))).2⟩
  have yes : wire C b y = true := onT
  have bound := addressFromSmall hm ex internal valid fT yes (by omega)
  omega

end PEqualNP.Outside.L_meta_18950.SmallWitness
