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

namespace JointFaces18950
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TerminalStars6530 Promise17245 Short18950

def active (x : X) : Finset W := Finset.univ.filter fun i => x i = true
def maxNegative (x : X) : Prop := ¬hasEdge x ∧ ∀ v, x v=false → hasEdge (boost x v)

/-- Every zero coordinate of an opposite accepted maximal negative is pivotal at that same row. -/
theorem allPivotal {C a b} (ex : exactPair C a b) {x : X} (hx : maxNegative x)
    (opposite : wire C b x=true) {v : W} (off : x v=false) :
    wire C a x=false ∧ wire C a (boost x v)=true := by
  have lo : wire C a x≠true := fun h => hx.1 ((decode ex x).mp ⟨h,opposite⟩)
  refine ⟨?_,((decode ex _).mpr (hx.2 v off)).1⟩
  cases h : wire C a x <;> simp_all

theorem missedInside {C a b} (ex : exactPair C a b) {x : X} (hx : maxNegative x)
    (opposite : wire C b x=true) {v : W} (ignore : Ignores C a v) : v ∈ active x := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases off : x v with
  | true => rfl
  | false =>
    have h := allPivotal ex hx opposite off
    have eq := ignore x (boost x v) (by intro i hi; simp [boost,hi])
    rw [h.1,h.2] at eq
    contradiction

/-- A single set of omitted physical inputs must be present on every opposite accepted maximal row. -/
theorem jointFaceSupport {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (valid : a<26+C.size) :
    ∃ I : Finset W, 50≤a+I.card ∧ ∀ x, maxNegative x → wire C b x=true → I ⊆ active x := by
  obtain ⟨I,price,omitAll⟩ := omittedAt hm internal valid
  exact ⟨I,price,fun x hx hb v hv => missedInside ex hx hb (omitAll v hv)⟩

theorem rejectedShortFace {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (valid : a<26+C.size) {x : X} (hx : maxNegative x)
    (short : a + (active x).card < 50) : wire C b x=false := by
  obtain ⟨I,price,inside⟩ := jointFaceSupport hm ex internal valid
  cases h : wire C b x with
  | false => rfl
  | true =>
    have bound := Finset.card_le_card (inside x hx h)
    omega

end JointFaces18950

namespace PEqualNP.Outside.L_meta_18950.FlatShort
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm
  PEqualNP.HeptadCover PEqualNP.GenericRejection

private def pgD : Finset (Fin 13) := {0, 1, 3, 9}

private def pgPairInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

private def pgQuadInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ q ∈ Q, q + x ∉ pgD)

private def templates : Array (Finset (Fin 13)) := #[{0,1,4,6},{0,1,2,5},{0,1,2,6},{0,1,4,8},{0,2,3,4},{0,3,5,6},{1,2,5,7},{1,2,3,6},{1,2,3,7},{1,2,5,9},{1,3,4,5},{1,4,6,7},{2,3,6,8},{2,3,4,7},{2,3,4,8},{2,3,6,10},{2,4,5,6},{2,5,7,8},{3,4,7,9},{3,4,5,8},{3,4,5,9},{3,4,7,11},{3,5,6,7},{3,6,8,9},{4,5,8,10},{4,5,6,9},{4,5,6,10},{4,5,8,12},{4,6,7,8},{4,7,9,10},{5,6,9,11},{5,6,7,10},{5,6,7,11},{0,5,6,9},{5,7,8,9},{5,8,10,11},{6,7,10,12},{6,7,8,11},{6,7,8,12},{1,6,7,10},{6,8,9,10},{6,9,11,12},{0,7,8,11},{7,8,9,12},{0,7,8,9},{2,7,8,11},{7,9,10,11},{0,7,10,12},{1,8,9,12},{0,8,9,10},{1,8,9,10},{3,8,9,12},{8,10,11,12},{0,1,8,11},{0,2,9,10},{1,9,10,11},{2,9,10,11},{0,4,9,10},{0,9,11,12},{1,2,9,12},{1,3,10,11},{2,10,11,12},{3,10,11,12},{1,5,10,11},{0,1,10,12},{0,2,3,10},{2,4,11,12},{0,3,11,12},{0,4,11,12},{2,6,11,12},{0,1,2,11},{1,3,4,11},{0,3,5,12},{0,1,4,12},{0,1,5,12},{0,3,7,12},{1,2,3,12},{2,4,5,12}]
private def quad (k : Fin 78) : Finset (Fin 13) := templates[k.val]?.getD ∅
private def isQuad (Q : Finset (Fin 13)) := ∃ k, Q = quad k
private abbrev missesLine (Q : Finset (Fin 13)) (l : Fin 13) := ∀ q ∈ Q, q+l ∉ pgD
private lemma pg_edges_card :
    (Finset.univ.filter fun e : Fin 13 × Fin 13 => e.1 + e.2 ∈ pgD).card = 52 := by
  decide

private lemma pg_no_c4 :
    ∀ p1 p2 l1 l2 : Fin 13, p1 ≠ p2 → l1 ≠ l2 →
      ¬ (p1 + l1 ∈ pgD ∧ p1 + l2 ∈ pgD ∧ p2 + l1 ∈ pgD ∧ p2 + l2 ∈ pgD) := by
  decide

private lemma pg_zero_mem_D : (0 : Fin 13) ∈ pgD := by
  decide

private lemma pg_one_mem_D : (1 : Fin 13) ∈ pgD := by
  decide

private lemma quad_has_pt (p : Fin 13) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q := by
  obtain ⟨k,hk⟩ := (by decide +kernel : ∀ p : Fin 13, ∃ k : Fin 78, p ∈ quad k) p
  exact ⟨quad k,⟨k,rfl⟩,hk⟩
private lemma quad_misses_line (l : Fin 13) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l := by
  obtain ⟨k,hk⟩ := (by decide +kernel : ∀ l : Fin 13, ∃ k : Fin 78, missesLine (quad k) l) l
  exact ⟨quad k,⟨k,rfl⟩,hk⟩
private lemma quad_has_two_pts {p1 p2 : Fin 13} (hne : p1≠p2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p1 ∈ Q ∧ p2 ∈ Q := by
  obtain ⟨k,hk⟩ := (by decide +kernel : ∀ p1 p2 : Fin 13, p1≠p2 → ∃ k : Fin 78, p1 ∈ quad k ∧ p2 ∈ quad k) p1 p2 hne
  exact ⟨quad k,⟨k,rfl⟩,hk⟩
private lemma quad_misses_two_lines {l1 l2 : Fin 13} (hne : l1≠l2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l1 ∧ missesLine Q l2 := by
  obtain ⟨k,hk⟩ := (by decide +kernel : ∀ l1 l2 : Fin 13, l1≠l2 → ∃ k : Fin 78, missesLine (quad k) l1 ∧ missesLine (quad k) l2) l1 l2 hne
  exact ⟨quad k,⟨k,rfl⟩,hk⟩
private lemma quad_noninc {p l : Fin 13} (hne : p+l ∉ pgD) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q ∧ missesLine Q l := by
  obtain ⟨k,hk⟩ := (by decide +kernel : ∀ p l : Fin 13, p+l ∉ pgD → ∃ k : Fin 78, p ∈ quad k ∧ missesLine (quad k) l) p l hne
  exact ⟨quad k,⟨k,rfl⟩,hk⟩
private lemma pgPairInput_length (p l : Fin 13) : (pgPairInput p l).length = 26 := by
  unfold pgPairInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgQuadInput_length (Q : Finset (Fin 13)) : (pgQuadInput Q).length = 26 := by
  unfold pgQuadInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgPairInput_getD_pt (p l x : Fin 13) :
    (pgPairInput p l).getD x.val false = Decidable.decide (x = p) := by
  unfold pgPairInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgPairInput_getD_ln (p l x : Fin 13) :
    (pgPairInput p l).getD (13 + x.val) false = Decidable.decide (x = l) := by
  unfold pgPairInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = l)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_pt (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD x.val false = Decidable.decide (x ∈ Q) := by
  unfold pgQuadInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_ln (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD (13 + x.val) false = Decidable.decide (∀ q ∈ Q, q + x ∉ pgD) := by
  unfold pgQuadInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (∀ q ∈ Q, q + y ∉ pgD)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma quad_on_bit (i : Fin 26) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ (pgQuadInput Q).getD i.val false = true := by
  by_cases hi : i.val < 13
  · rcases quad_has_pt ⟨i.val, hi⟩ with ⟨Q, hQ, hp⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_pt Q ⟨i.val, hi⟩
    simpa [hp] using hget
  · have hl : i.val - 13 < 13 := by omega
    rcases quad_misses_line ⟨i.val - 13, hl⟩ with ⟨Q, hQ, hm⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_ln Q ⟨i.val - 13, hl⟩
    have heq : 13 + (i.val - 13) = i.val := by omega
    rw [heq] at hget
    rw [hget]
    exact decide_eq_true hm

private def toPt (p : Fin 13) : Fin 26 := Fin.castAdd 13 p

private def toLn (l : Fin 13) : Fin 26 := Fin.natAdd 13 l

private def adj26 (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, p + l ∈ pgD ∧ ((u = toPt p ∧ v = toLn l) ∨ (u = toLn l ∧ v = toPt p))

private lemma toPt_val (p : Fin 13) : (toPt p).val = p.val := rfl

private lemma toLn_val (l : Fin 13) : (toLn l).val = 13 + l.val := by
  simp [toLn]
  omega

private lemma toPt_ne_toLn (p l : Fin 13) : toPt p ≠ toLn l := by
  intro h
  have hv := congrArg Fin.val h
  rw [toPt_val, toLn_val] at hv
  omega

private lemma toPt_inj {p1 p2 : Fin 13} (h : toPt p1 = toPt p2) : p1 = p2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [toPt_val] using hv

private lemma toLn_inj {l1 l2 : Fin 13} (h : toLn l1 = toLn l2) : l1 = l2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [toLn_val, toLn_val] at hv
  omega

private lemma adj26_no_c4 {c1 c2 u1 u2 : Fin 26} (hc : c1 ≠ c2) (hu : u1 ≠ u2)
    (h11 : adj26 c1 u1) (h12 : adj26 c1 u2) (h21 : adj26 c2 u1) (h22 : adj26 c2 u2) : False := by
  rcases h11 with ⟨p11, l11, hd11, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases h12 with ⟨p12, l12, hd12, ⟨hp1, rfl⟩ | ⟨hbad, _⟩⟩
    · have hp : p11 = p12 := toPt_inj hp1
      subst hp
      rcases h21 with ⟨p21, l21, hd21, ⟨rfl, hl1⟩ | ⟨_, hbad⟩⟩
      · have hl : l11 = l21 := toLn_inj hl1
        subst hl
        rcases h22 with ⟨p22, l22, hd22, ⟨hp2, hl2⟩ | ⟨hbad, _⟩⟩
        · have hp' : p21 = p22 := toPt_inj hp2
          have hl' : l12 = l22 := toLn_inj hl2
          subst hp'; subst hl'
          exact pg_no_c4 p11 p21 l11 l12 (fun h => hc (congrArg toPt h))
            (fun h => hu (congrArg toLn h)) ⟨hd11, hd12, hd21, hd22⟩
        · exact toPt_ne_toLn p21 l22 hbad
      · exact toPt_ne_toLn p21 l11 hbad.symm
    · exact toPt_ne_toLn p11 l12 hbad
  · rcases h12 with ⟨p12, l12, hd12, ⟨hbad, _⟩ | ⟨hl1, rfl⟩⟩
    · exact toPt_ne_toLn p12 l11 hbad.symm
    · have hl : l11 = l12 := toLn_inj hl1
      subst hl
      rcases h21 with ⟨p21, l21, hd21, ⟨_, hbad⟩ | ⟨rfl, hp1⟩⟩
      · exact toPt_ne_toLn p11 l21 hbad
      · have hp : p11 = p21 := toPt_inj hp1
        subst hp
        rcases h22 with ⟨p22, l22, hd22, ⟨hbad, _⟩ | ⟨hl2, hp2⟩⟩
        · exact toPt_ne_toLn p22 l21 hbad.symm
        · have hl' : l21 = l22 := toLn_inj hl2
          have hp' : p12 = p22 := toPt_inj hp2
          subst hl'; subst hp'
          exact pg_no_c4 p11 p12 l11 l21 (fun h => hu (congrArg toPt h))
            (fun h => hc (congrArg toLn h)) ⟨hd11, hd21, hd12, hd22⟩

private def mkEdge (c u : Fin 26) : Fin 13 × Fin 13 :=
  if h : c.val < 13 then
    (⟨c.val, h⟩, ⟨u.val % 13, Nat.mod_lt _ (by decide)⟩)
  else
    (⟨u.val % 13, Nat.mod_lt _ (by decide)⟩, ⟨c.val % 13, Nat.mod_lt _ (by decide)⟩)

private lemma mkEdge_pt_ln (p l : Fin 13) : mkEdge (toPt p) (toLn l) = (p, l) := by
  unfold mkEdge
  have hp : (toPt p).val < 13 := p.isLt
  simp only [hp, ↓reduceDIte]
  apply Prod.ext
  · exact Fin.ext rfl
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma mkEdge_ln_pt (l p : Fin 13) : mkEdge (toLn l) (toPt p) = (p, l) := by
  unfold mkEdge
  have hl : ¬ (toLn l).val < 13 := by rw [toLn_val]; omega
  simp only [hl, ↓reduceDIte]
  apply Prod.ext
  · apply Fin.ext
    change p.val % 13 = p.val
    exact Nat.mod_eq_of_lt p.isLt
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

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

open Classical in
private noncomputable def bigOrReach (n : ℕ) (C : Circuit) (W : Finset ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun g =>
    (gateAt C g).op = GateOp.or ∧ 2 ≤ (orIn n C (n + g)).card ∧ ∃ w ∈ W, OrReaches n C w g

private lemma leaf_count_bound {n : ℕ} {C : Circuit} (hMono : Monotone2 C) (hRB : ReadsBack n C) :
    ∀ k : ℕ, ∀ W : Finset ℕ, (bigOrReach n C W).card = k →
      (W.biUnion (orIn n C)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk
    by_cases hne : (bigOrReach n C W).Nonempty
    · set M := bigOrReach n C W
      set m := M.max' hne
      have hmM : m ∈ M := Finset.max'_mem M hne
      have hm_props : m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
          2 ≤ (orIn n C (n + m)).card ∧ ∃ w ∈ W, OrReaches n C w m := by
        simpa [M, bigOrReach, Finset.mem_filter, Finset.mem_range] using hmM
      have hmax_unique : ∀ w ∈ W, OrReaches n C w m → w = n + m := by
        intro w hw hwm
        have hle := orReaches_le hRB w m hwm
        rw [orReaches_iff hRB] at hwm
        rcases hwm with ⟨j, hj, rfl, hcase⟩
        by_contra hne_w
        have hmj : m ≠ j := fun h => hne_w (by omega)
        rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
        · exact hmj hEq
        · have hjM : j ∈ M := by
            simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj, hjop, ?_, n + j, hw, orReaches_self hRB hj⟩
            have hsub : orIn n C (n + m) ⊆ orIn n C (n + j) :=
              orIn_subset_of_orReaches hRB
                ((orReaches_iff hRB (n + j) m).mpr ⟨j, hj, rfl, Or.inr ⟨hjop, u, hu, hug⟩⟩)
            exact le_trans hm_props.2.2.1 (Finset.card_le_card hsub)
          have hjle : j ≤ m := Finset.le_max' M j hjM
          omega
      have hnmW : n + m ∈ W := by
        rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
        rwa [hmax_unique w hw hwm] at hw
      set W' : Finset ℕ := (gateAt C m).inputs.toFinset ∪ (W.erase (n + m))
      have hbi : W.biUnion (orIn n C) ⊆ W'.biUnion (orIn n C) := by
        intro u hu
        rw [Finset.mem_biUnion] at hu ⊢
        rcases hu with ⟨w, hw, huw⟩
        by_cases hwm : w = n + m
        · subst hwm
          rcases (mem_orIn_or hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
          exact ⟨v, Finset.mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
        · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwm, hw⟩), huw⟩
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (gateAt C m).inputs.toFinset.card + (W.erase (n + m)).card :=
          Finset.card_union_le _ _
        have h2 : (gateAt C m).inputs.toFinset.card ≤ (gateAt C m).inputs.length :=
          List.toFinset_card_le _
        have h3 : (gateAt C m).inputs.length ≤ 2 := gate_inputs_len_le hMono hm_props.1
        have h4 : (W.erase (n + m)).card + 1 = W.card := Finset.card_erase_add_one hnmW
        omega
      have hM'sub : bigOrReach n C W' ⊆ M.erase m := by
        intro g hg
        simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
        rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
        rw [Finset.mem_erase]
        have hgM : g ∈ M := by
          simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
          refine ⟨hglt, hgop, hgcard, ?_⟩
          rw [Finset.mem_union] at hw'
          rcases hw' with hmem | herase
          · rw [List.mem_toFinset] at hmem
            exact ⟨n + m, hnmW,
              (orReaches_iff hRB (n + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, w', hmem, hw'g⟩⟩⟩
          · exact ⟨w', (Finset.mem_erase.mp herase).2, hw'g⟩
        refine ⟨?_, hgM⟩
        intro hgm
        subst hgm
        rw [Finset.mem_union] at hw'
        rcases hw' with hmem | herase
        · rw [List.mem_toFinset] at hmem
          have hle := (orReaches_le hRB _ _ hw'g).1
          have hlt := hRB m hm_props.1 w' hmem
          omega
        · rcases Finset.mem_erase.mp herase with ⟨hne', hw'W⟩
          exact hne' (hmax_unique w' hw'W hw'g)
      have hM'card_le : (bigOrReach n C W').card ≤ (M.erase m).card :=
        Finset.card_le_card hM'sub
      have hMerase : (M.erase m).card + 1 = k := by
        rw [Finset.card_erase_add_one hmM, hk]
      have hM'lt : (bigOrReach n C W').card < k := by omega
      have hrec := ih _ hM'lt W' rfl
      have hbi_card : (W.biUnion (orIn n C)).card ≤ (W'.biUnion (orIn n C)).card :=
        Finset.card_le_card hbi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle1 : ∀ w ∈ W, (orIn n C w).card ≤ 1 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ (orIn n C w).card := hgt
        by_cases hlt : w < n
        · have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
          rw [heq, Finset.card_singleton] at hge2
          omega
        · by_cases hge : n + C.gates.length ≤ w
          · rw [orIn_ge hRB hge, Finset.card_empty] at hge2
            omega
          · set j := w - n
            have hwEq : w = n + j := by omega
            have hj : j < C.gates.length := by omega
            rw [hwEq] at hge2 hw
            rcases gateOp_and_or hMono hj with hop | hop
            · rw [orIn_and hRB hj hop, Finset.card_empty] at hge2
              omega
            · have hjM : j ∈ bigOrReach n C W := by
                simp only [bigOrReach, Finset.mem_filter, Finset.mem_range]
                exact ⟨hj, hop, hge2, n + j, hw, orReaches_self hRB hj⟩
              rw [hne] at hjM
              simp at hjM
      have hbi : (W.biUnion (orIn n C)).card ≤ ∑ w ∈ W, (orIn n C w).card :=
        Finset.card_biUnion_le
      have hsum : ∑ w ∈ W, (orIn n C w).card ≤ ∑ _w ∈ W, 1 :=
        Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega

private lemma clean_and_structure {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack 26 C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 26 C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (hquad : ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false)
    (hpos : ∃ p l : Fin 13, p + l ∈ pgD ∧ (C.wires (pgPairInput p l)).getD (26 + g) false = true) :
    ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (c = toPt p ∧ toLn l ∈ orIn 26 C w) ∨ (c = toLn l ∧ toPt p ∈ orIn 26 C w)) := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  have hlen : (gateAt C g).inputs.length ≤ 2 := gate_inputs_len_le hMono hg
  have eval_quad_false : ∀ Q : Finset (Fin 13), isQuad Q →
      ¬ ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn 26 C w, (pgQuadInput Q).getD i.val false = true := by
    intro Q hQ hall
    have ht := (and_gate_eval_iff hMono hRB hNoAnd hgop (pgQuadInput Q) (pgQuadInput_length Q)).mpr hall
    have hf := hquad Q hQ
    rw [ht] at hf
    cases hf
  rcases h : (gateAt C g).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exfalso
    apply eval_quad_false (quad 0) ⟨0,rfl⟩
    intro w hw
    rw [h] at hw
    cases hw
  · exfalso
    rcases hpos with ⟨p0, l0, _, hpt⟩
    have ha := (and_gate_eval_iff hMono hRB hNoAnd hgop (pgPairInput p0 l0) (pgPairInput_length p0 l0)).mp hpt
    rw [h] at ha
    rcases ha a (List.mem_singleton_self a) with ⟨i, hi, _⟩
    rcases quad_on_bit i with ⟨Q, hQ, hQi⟩
    apply eval_quad_false Q hQ
    intro w hw
    rw [h, List.mem_singleton] at hw
    subst hw
    exact ⟨i, hi, hQi⟩
  · have hpair_ab : ∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true ↔
        (∃ i ∈ orIn 26 C a, (pgPairInput p l).getD i.val false = true) ∧
        (∃ j ∈ orIn 26 C b, (pgPairInput p l).getD j.val false = true) := by
      intro p l
      rw [and_gate_eval_iff hMono hRB hNoAnd hgop (pgPairInput p l) (pgPairInput_length p l), h]
      simp
    have hquad_ab : ∀ Q : Finset (Fin 13), isQuad Q →
        ¬ ((∃ i ∈ orIn 26 C a, (pgQuadInput Q).getD i.val false = true) ∧
           (∃ j ∈ orIn 26 C b, (pgQuadInput Q).getD j.val false = true)) := by
      intro Q hQ ⟨hi, hj⟩
      apply eval_quad_false Q hQ
      intro w hw
      rw [h] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hi
      · exact hj
    have hne : (orIn 26 C a).Nonempty ∧ (orIn 26 C b).Nonempty := by
      rcases hpos with ⟨p0, l0, _, hpt⟩
      rcases (hpair_ab p0 l0).mp hpt with ⟨⟨i, hi, _⟩, ⟨j, hj, _⟩⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hno_two_pts : ∀ p1 p2 : Fin 13, toPt p1 ∈ orIn 26 C a → toPt p2 ∈ orIn 26 C b → False := by
      intro p1 p2 hp1 hp2
      by_cases heq : p1 = p2
      · subst heq
        rcases quad_has_pt p1 with ⟨Q, hQ, hmem⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
        exact ⟨⟨toPt p1, hp1, hv⟩, ⟨toPt p1, hp2, hv⟩⟩
      · rcases quad_has_two_pts heq with ⟨Q, hQ, hmem1, hmem2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem1
        have hv2 : (pgQuadInput Q).getD (toPt p2).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem2
        exact ⟨⟨toPt p1, hp1, hv1⟩, ⟨toPt p2, hp2, hv2⟩⟩
    have hno_two_lns : ∀ l1 l2 : Fin 13, toLn l1 ∈ orIn 26 C a → toLn l2 ∈ orIn 26 C b → False := by
      intro l1 l2 hl1 hl2
      by_cases heq : l1 = l2
      · subst heq
        rcases quad_misses_line l1 with ⟨Q, hQ, hm⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
        exact ⟨⟨toLn l1, hl1, hv⟩, ⟨toLn l1, hl2, hv⟩⟩
      · rcases quad_misses_two_lines heq with ⟨Q, hQ, hm1, hm2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm1
        have hv2 : (pgQuadInput Q).getD (toLn l2).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm2
        exact ⟨⟨toLn l1, hl1, hv1⟩, ⟨toLn l2, hl2, hv2⟩⟩
    have hcross_adj : ∀ i ∈ orIn 26 C a, ∀ j ∈ orIn 26 C b, adj26 i j := by
      intro i hi j hj
      by_cases h1 : i.val < 13
      · have hiEq : i = toPt ⟨i.val, h1⟩ := Fin.ext rfl
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj
          exact False.elim (hno_two_pts _ _ hi hj)
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj ⊢
          have hinc : ⟨i.val, h1⟩ + ⟨j.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toPt ⟨i.val, h1⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            have hv2 : (pgQuadInput Q).getD (toLn ⟨j.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            exact ⟨⟨toPt ⟨i.val, h1⟩, hi, hv1⟩, ⟨toLn ⟨j.val - 13, by omega⟩, hj, hv2⟩⟩
          exact ⟨⟨i.val, h1⟩, ⟨j.val - 13, by omega⟩, hinc, Or.inl ⟨rfl, rfl⟩⟩
      · have hiEq : i = toLn ⟨i.val - 13, by omega⟩ := by
          apply Fin.ext; rw [toLn_val]; dsimp; omega
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj ⊢
          have hinc : ⟨j.val, h2⟩ + ⟨i.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toLn ⟨i.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            have hv2 : (pgQuadInput Q).getD (toPt ⟨j.val, h2⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            exact ⟨⟨toLn ⟨i.val - 13, by omega⟩, hi, hv1⟩, ⟨toPt ⟨j.val, h2⟩, hj, hv2⟩⟩
          exact ⟨⟨j.val, h2⟩, ⟨i.val - 13, by omega⟩, hinc, Or.inr ⟨rfl, rfl⟩⟩
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj
          exact False.elim (hno_two_lns _ _ hi hj)
    have hcard_one : (orIn 26 C a).card = 1 ∨ (orIn 26 C b).card = 1 := by
      by_contra hboth
      push Not at hboth
      have h1a : 1 < (orIn 26 C a).card := by
        have hposa := Finset.card_pos.mpr hne.1
        omega
      have h1b : 1 < (orIn 26 C b).card := by
        have hposb := Finset.card_pos.mpr hne.2
        omega
      rcases Finset.one_lt_card.mp h1a with ⟨u1, hu1, u2, hu2, hune⟩
      rcases Finset.one_lt_card.mp h1b with ⟨v1, hv1, v2, hv2, hvne⟩
      exact adj26_no_c4 hune hvne (hcross_adj u1 hu1 v1 hv1) (hcross_adj u1 hu1 v2 hv2)
        (hcross_adj u2 hu2 v1 hv1) (hcross_adj u2 hu2 v2 hv2)
    have hpair_getD : ∀ (p l : Fin 13) (i : Fin 26),
        (pgPairInput p l).getD i.val false = true → i = toPt p ∨ i = toLn l := by
      intro p l i hi
      by_cases hlt : i.val < 13
      · left
        have hget := pgPairInput_getD_pt p l ⟨i.val, hlt⟩
        rw [hi] at hget
        have heq : (⟨i.val, hlt⟩ : Fin 13) = p := of_decide_eq_true hget.symm
        have hval : i.val = p.val := congrArg Fin.val heq
        exact Fin.ext hval
      · right
        have hget := pgPairInput_getD_ln p l ⟨i.val - 13, by omega⟩
        have heqv : 13 + (i.val - 13) = i.val := by omega
        rw [heqv, hi] at hget
        have heq : (⟨i.val - 13, by omega⟩ : Fin 13) = l := of_decide_eq_true hget.symm
        apply Fin.ext
        rw [toLn_val]
        have := congrArg Fin.val heq
        dsimp at this
        omega
    rcases hcard_one with ha1 | hb1
    · rcases Finset.card_eq_one.mp ha1 with ⟨c, hc⟩
      refine ⟨c, b, by simp, ?_, ?_⟩
      · intro u hu
        exact hcross_adj c (by rw [hc]; exact Finset.mem_singleton_self c) u hu
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hi
        rcases hi with rfl
        have hci : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        have hjj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        rcases hci with hpt | hln <;> rcases hjj with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p (by rw [hc]; exact Finset.mem_singleton_self _) hj
        · exact Or.inl ⟨hpt, hj⟩
        · exact Or.inr ⟨hln, hj⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l (by rw [hc]; exact Finset.mem_singleton_self _) hj
    · rcases Finset.card_eq_one.mp hb1 with ⟨c, hc⟩
      refine ⟨c, a, by simp, ?_, ?_⟩
      · intro u hu
        have hadj := hcross_adj u hu c (by rw [hc]; exact Finset.mem_singleton_self c)
        rcases hadj with ⟨p, l, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inl ⟨rfl, rfl⟩⟩
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hj
        rcases hj with rfl
        have hcj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        have hii : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        rcases hcj with hpt | hln <;> rcases hii with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p hi (by rw [hc]; exact Finset.mem_singleton_self _)
        · exact Or.inl ⟨hpt, hi⟩
        · exact Or.inr ⟨hln, hi⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l hi (by rw [hc]; exact Finset.mem_singleton_self _)
  · simp [h] at hlen

private lemma main_bound (C : Circuit)
    (hMono : Monotone2 C) (hRB : ReadsBack 26 C)
    (hPos : ∀ p l : Fin 13, p+l ∈ pgD → C.eval (pgPairInput p l) = true)
    (hQuad' : ∀ Q : Finset (Fin 13), isQuad Q → C.eval (pgQuadInput Q) = false)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 26 C i j) :
    64 ≤ C.size := by
  classical
  have hNoOrIn : ∀ i : Fin 26, i ∉ orIn 26 C C.output := by
    intro i hi
    rcases quad_on_bit i with ⟨Q, hQ, hQi⟩
    have ht : C.eval (pgQuadInput Q) = true :=
      wires_true_of_mem_orIn hRB (pgQuadInput Q) (pgQuadInput_length Q) hi hQi
    have hf : C.eval (pgQuadInput Q) = false := hQuad' Q hQ
    rw [ht] at hf
    cases hf
  have hCov : ∀ p l : Fin 13, p + l ∈ pgD → ∃ g : ℕ,
      ((gateAt C g).op = GateOp.and ∧
        OrReaches 26 C C.output g ∧
        ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false) ∧
      (C.wires (pgPairInput p l)).getD (26 + g) false = true := by
    intro p l hinc
    have hpt : (C.wires (pgPairInput p l)).getD C.output false = true := by
      change C.eval (pgPairInput p l) = true
      exact hPos p l hinc
    rcases wires_true_decomp hMono hRB (pgPairInput p l) (pgPairInput_length p l) C.output hpt with
      ⟨i, hi, _⟩ | ⟨g, hgop, hreach, hgt⟩
    · exact False.elim (hNoOrIn i hi)
    · refine ⟨g, ⟨hgop, hreach, fun Q hQ => ?_⟩, hgt⟩
      cases hval : (C.wires (pgQuadInput Q)).getD (26 + g) false
      · rfl
      · exfalso
        have ht : C.eval (pgQuadInput Q) = true :=
          wires_true_of_orReaches hRB (pgQuadInput Q) (pgQuadInput_length Q) C.output g hreach hval
        have hf : C.eval (pgQuadInput Q) = false := hQuad' Q hQ
        rw [ht] at hf
        cases hf
  let good : ℕ → Prop := fun g =>
    (gateAt C g).op = GateOp.and ∧
    OrReaches 26 C C.output g ∧
    (∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false) ∧
    (∃ p l : Fin 13, p + l ∈ pgD ∧ (C.wires (pgPairInput p l)).getD (26 + g) false = true)
  let A : Finset ℕ := (Finset.range C.gates.length).filter good
  let OrTop : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    OrReaches 26 C C.output h ∧
    ∃ g ∈ A, OrReaches 26 C (26 + h) g
  let OrBot : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    ∃ g ∈ A, InCone 26 C h g
  have hA_prop : ∀ g ∈ A, g < C.gates.length ∧ good g := by
    intro g hg
    simpa [A, Finset.mem_filter, Finset.mem_range] using hg
  have hA_struct : ∀ g ∈ A, ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (c = toPt p ∧ toLn l ∈ orIn 26 C w) ∨ (c = toLn l ∧ toPt p ∈ orIn 26 C w)) := by
    intro g hg
    rcases hA_prop g hg with ⟨_, hgop, _, hquad, hpos⟩
    exact clean_and_structure hMono hRB hNoAnd hgop hquad hpos
  let ctr : ℕ → Fin 26 := fun g =>
    if h : g ∈ A then (hA_struct g h).choose else 0
  let leafOpnd : ℕ → ℕ := fun g =>
    if h : g ∈ A then (hA_struct g h).choose_spec.choose else 0
  have hspec : ∀ g (hg : g ∈ A),
      leafOpnd g ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C (leafOpnd g), adj26 (ctr g) u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (ctr g = toPt p ∧ toLn l ∈ orIn 26 C (leafOpnd g)) ∨
        (ctr g = toLn l ∧ toPt p ∈ orIn 26 C (leafOpnd g))) := by
    intro g hg
    simpa [ctr, leafOpnd, hg] using (hA_struct g hg).choose_spec.choose_spec
  have hdisj_A_Top : Disjoint A OrTop := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_A_Bot : Disjoint A OrBot := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_Top_Bot : Disjoint OrTop OrBot := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have htop := (Finset.mem_filter.mp h1).2
    have hbot := (Finset.mem_filter.mp h2).2
    rcases htop.2.2 with ⟨g1, hg1, hreach⟩
    rcases hbot.2 with ⟨g2, hg2, hcone2⟩
    have hg1op := (hA_prop g1 hg1).2.1
    have hg2op := (hA_prop g2 hg2).2.1
    have hne : g1 ≠ h := by
      intro heq
      subst heq
      rw [hg1op] at htop
      cases htop.1
    have hcone1 : InCone 26 C g1 h := inCone_of_orReaches_ne hRB h g1 hreach hne
    exact hNoAnd ⟨g1, g2, hg1op, hg2op, inCone_trans hRB g2 g1 h hcone1 hcone2⟩
  have htotal : A.card + OrTop.card + OrBot.card ≤ C.gates.length := by
    have hdisj1 : Disjoint (A ∪ OrTop) OrBot :=
      Finset.disjoint_union_left.mpr ⟨hdisj_A_Bot, hdisj_Top_Bot⟩
    rw [← Finset.card_union_of_disjoint hdisj_A_Top, ← Finset.card_union_of_disjoint hdisj1]
    calc (A ∪ OrTop ∪ OrBot).card
        ≤ (Finset.range C.gates.length).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with (hx | hx) | hx
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
      _ = C.gates.length := Finset.card_range _
  have h13_le_A : 13 ≤ A.card := by
    let S : Finset (Fin 26) := A.image ctr
    have hcover : ∀ i : Fin 13, toPt i ∈ S ∨ toLn (-i) ∈ S := by
      intro i
      have hiD : i + (-i) ∈ pgD := by simpa using pg_zero_mem_D
      rcases hCov i (-i) hiD with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨i, -i, hiD, hval⟩⟩
      rcases (hspec g hgA).2.2 i (-i) hval with ⟨hctr, _⟩ | ⟨hctr, _⟩
      · left; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
      · right; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
    let f : Fin 13 → Fin 26 := fun i => if toPt i ∈ S then toPt i else toLn (-i)
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with h1 h2 h2
      · exact toPt_inj hij
      · exact False.elim (toPt_ne_toLn i (-j) hij)
      · exact False.elim (toPt_ne_toLn j (-i) hij.symm)
      · exact neg_inj.mp (toLn_inj hij)
    have hfmem : (Finset.univ : Finset (Fin 13)).image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      dsimp only [f]
      split_ifs with h1
      · exact h1
      · rcases hcover i with hpt | hln
        · exact absurd hpt h1
        · exact hln
    calc 13 = (Finset.univ : Finset (Fin 13)).card := by simp
      _ = ((Finset.univ : Finset (Fin 13)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ S.card := Finset.card_le_card hfmem
      _ ≤ A.card := Finset.card_image_le
  have hA_le_Top : A.card ≤ OrTop.card + 1 := by
    let U : Finset ℕ := (A ∪ OrTop).image (fun j => 26 + j)
    let U' : Finset ℕ := U.erase C.output
    have hUcard : U.card = A.card + OrTop.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      exact Finset.card_union_of_disjoint hdisj_A_Top
    have hU'card : U.card ≤ U'.card + 1 := by
      by_cases hm : C.output ∈ U
      · rw [Finset.card_erase_add_one hm]
      · simp only [U', Finset.erase_eq_of_notMem hm]; omega
    have hU'sub : U' ⊆ OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset) := by
      intro u hu
      have huOut : u ≠ C.output := (Finset.mem_erase.mp hu).1
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      rcases Finset.mem_image.mp huU with ⟨j, hj, rfl⟩
      have hreach_top : OrReaches 26 C C.output j := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact (hA_prop j hjA).2.2.1
        · exact (Finset.mem_filter.mp hjT).2.2.1
      have hreach_A : ∃ g ∈ A, OrReaches 26 C (26 + j) g := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact ⟨j, hjA, orReaches_self hRB (hA_prop j hjA).1⟩
        · exact (Finset.mem_filter.mp hjT).2.2.2
      rcases hreach_A with ⟨g, hgA, hjg⟩
      rcases orReaches_parent hRB C.output j hreach_top with hEq | ⟨h, hh, hhop, hrh, hmem⟩
      · exact absurd hEq.symm huOut
      · rw [Finset.mem_biUnion]
        refine ⟨h, ?_, List.mem_toFinset.mpr hmem⟩
        simp only [OrTop, Finset.mem_filter, Finset.mem_range]
        exact ⟨hh, hhop, hrh, g, hgA,
          (orReaches_iff hRB (26 + h) g).mpr ⟨h, hh, rfl, Or.inr ⟨hhop, 26 + j, hmem, hjg⟩⟩⟩
    have hU'le : U'.card ≤ 2 * OrTop.card := by
      calc U'.card
          ≤ (OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset)).card := Finset.card_le_card hU'sub
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.length :=
            Finset.sum_le_sum fun h _ => List.toFinset_card_le _
        _ ≤ ∑ _h ∈ OrTop, 2 :=
            Finset.sum_le_sum fun h hh =>
              gate_inputs_len_le hMono (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
        _ = OrTop.card * 2 := by simp
        _ = 2 * OrTop.card := Nat.mul_comm _ _
    omega
  have h52_le_AB : 52 ≤ A.card + OrBot.card := by
    let Kc : Fin 26 → Finset ℕ := fun c => A.filter fun g => ctr g = c
    let Wc : Fin 26 → Finset ℕ := fun c => (Kc c).image leafOpnd
    let Lc : Fin 26 → Finset (Fin 26) := fun c => (Wc c).biUnion (orIn 26 C)
    let Mc : Fin 26 → Finset ℕ := fun c => bigOrReach 26 C (Wc c)
    let Eall : Finset (Fin 13 × Fin 13) := Finset.univ.filter fun e => e.1 + e.2 ∈ pgD
    let E : Finset (Fin 13 × Fin 13) := Eall
    let F : Finset (Fin 13 × Fin 13) :=
      (Finset.univ : Finset (Fin 26)).biUnion fun c => (Lc c).image (mkEdge c)
    have hEF : E ⊆ F := by
      intro e he
      have hinc := (Finset.mem_filter.mp he).2
      rcases hCov e.1 e.2 hinc with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨e.1, e.2, hinc, hval⟩⟩
      have hgK : g ∈ Kc (ctr g) := Finset.mem_filter.mpr ⟨hgA, rfl⟩
      have hwW : leafOpnd g ∈ Wc (ctr g) := Finset.mem_image.mpr ⟨g, hgK, rfl⟩
      rcases (hspec g hgA).2.2 e.1 e.2 hval with ⟨hctr, hleaf⟩ | ⟨hctr, hleaf⟩
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toLn e.2, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_pt_ln]
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toPt e.1, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_ln_pt]
    have h52_F : 52 ≤ F.card := by
      have hEall : E.card = 52 := pg_edges_card
      simpa only [hEall] using Finset.card_le_card hEF
    have hF_le : F.card ≤ ∑ c : Fin 26, (Lc c).card := by
      calc F.card ≤ ∑ c : Fin 26, ((Lc c).image (mkEdge c)).card := Finset.card_biUnion_le
        _ ≤ ∑ c : Fin 26, (Lc c).card := Finset.sum_le_sum fun c _ => Finset.card_image_le
    have hLc_le : ∀ c : Fin 26, (Lc c).card ≤ (Kc c).card + (Mc c).card := by
      intro c
      have h1 := leaf_count_bound hMono hRB (Mc c).card (Wc c) rfl
      have h2 : (Wc c).card ≤ (Kc c).card := Finset.card_image_le
      exact le_trans h1 (Nat.add_le_add_right h2 _)
    have hsum_L : ∑ c : Fin 26, (Lc c).card ≤
        (∑ c : Fin 26, (Kc c).card) + ∑ c : Fin 26, (Mc c).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => hLc_le c
    have hK_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Kc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Kc c1) (Kc c2)
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have h1 := (Finset.mem_filter.mp hg1).2
      have h2 := (Finset.mem_filter.mp hg2).2
      exact hcne (h1.symm.trans h2)
    have hsum_K : ∑ c : Fin 26, (Kc c).card ≤ A.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hK_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨c, _, hgc⟩
      exact (Finset.mem_filter.mp hgc).1
    have hM_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Mc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Mc c1) (Mc c2)
      rw [Finset.disjoint_left]
      intro h hh1 hh2
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hh1 hh2
      rcases hh1 with ⟨_, _, hhcard, w1, hw1, hw1h⟩
      rcases hh2 with ⟨_, _, _, w2, hw2, hw2h⟩
      rcases Finset.mem_image.mp hw1 with ⟨g1, hg1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨g2, hg2, rfl⟩
      rcases Finset.mem_filter.mp hg1 with ⟨hg1A, hctr1⟩
      rcases Finset.mem_filter.mp hg2 with ⟨hg2A, hctr2⟩
      have hlt : 1 < (orIn 26 C (26 + h)).card := by omega
      rcases Finset.one_lt_card.mp hlt with ⟨u1, hu1, u2, hu2, hune⟩
      have hsub1 : orIn 26 C (26 + h) ⊆ orIn 26 C (leafOpnd g1) :=
        orIn_subset_of_orReaches hRB hw1h
      have hsub2 : orIn 26 C (26 + h) ⊆ orIn 26 C (leafOpnd g2) :=
        orIn_subset_of_orReaches hRB hw2h
      have ha11 := (hspec g1 hg1A).2.1 u1 (hsub1 hu1)
      have ha12 := (hspec g1 hg1A).2.1 u2 (hsub1 hu2)
      have ha21 := (hspec g2 hg2A).2.1 u1 (hsub2 hu1)
      have ha22 := (hspec g2 hg2A).2.1 u2 (hsub2 hu2)
      rw [hctr1] at ha11 ha12
      rw [hctr2] at ha21 ha22
      exact adj26_no_c4 hcne hune ha11 ha12 ha21 ha22
    have hsum_M : ∑ c : Fin 26, (Mc c).card ≤ OrBot.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hM_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro h hh
      rcases Finset.mem_biUnion.mp hh with ⟨c, _, hhc⟩
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hhc
      rcases hhc with ⟨hhlt, hhop, _, w, hw, hwh⟩
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      rcases Finset.mem_filter.mp hg with ⟨hgA, _⟩
      simp only [OrBot, Finset.mem_filter, Finset.mem_range]
      exact ⟨hhlt, hhop, g, hgA,
        inCone_of_input_orReaches hRB (hA_prop g hgA).1 (hspec g hgA).1 hwh⟩
    omega
  change 64 ≤ C.gates.length
  omega


open TerminalStars6530 Promise17245 JointFaces18950
private def masks : Array Nat := #[17432659,9175079,917575,17957139,2261021,33849449,8716454,4587598,458894,8978982,1130554,16924882,4358476,2293916,229660,4490316,565364,8462756,2179736,1147192,115256,2246808,33833192,37782344,1090864,574064,58480,1126704,16916944,18892432,34097760,287968,33581280,34112097,42009504,9448736,17052864,33696192,50344384,17056962,21006144,38279744,42076545,50402176,58721153,8530308,10505856,19141761,21041922,25200385,29361922,37819144,5258496,9570563,10520069,12602882,14683652,18908689,36182529,4788742,5262346,6306820,7347208,9456674,18093059,2393101,2635796,36706313,3676177,4732996,9046023,1198106,34869289,18354195,1839139,35917961,4526094,602164]
private def qr (k : Fin 78) (i : Fin 26) : Bool := (masks[k.val]?.getD 0).testBit i.val
private theorem qrows : ∀ k : Fin 78, pgQuadInput (quad k) = List.ofFn (qr k) ∧
    (active (qr k)).card = 7 ∧ (¬hasEdge (qr k)) ∧
    ∀ v, qr k v=false → hasEdge (boost (qr k) v) := by
  unfold hasEdge
  decide +kernel

private theorem prows : ∀ p l : Fin 13,
    pgPairInput p l = List.ofFn (pair (toPt p) (toLn l)) ∧
    (p+l ∈ pgD → hasEdge (pair (toPt p) (toLn l))) := by
  unfold hasEdge
  decide +kernel

theorem shortFlat64 {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26 ≤ a) (valid : a < 26+C.size) (short : a ≤ 42)
    (rb : ReadsBack 26 C) (flat : ¬∃ i j, (gateAt C i).op = GateOp.and ∧
      (gateAt C j).op = GateOp.and ∧ InCone 26 C i j) : 64 ≤ C.size := by
  let B : Circuit := ⟨C.gates,b⟩
  apply main_bound B hm rb _ _ flat
  · intro p l he
    rw [(prows p l).1]
    exact ((decode ex _).mpr ((prows p l).2 he)).2
  · rintro Q ⟨k,rfl⟩
    obtain ⟨hr,sz,free,maxim⟩ := qrows k
    rw [hr]
    exact rejectedShortFace hm ex internal valid ⟨free,maxim⟩ (by omega)

end PEqualNP.Outside.L_meta_18950.FlatShort
