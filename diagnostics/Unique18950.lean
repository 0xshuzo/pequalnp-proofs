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
namespace JointFaces18950
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TerminalStars6530 Promise17245 Short18950

private theorem separatedRays : ∀ v w : W, ∃ i j,
    adj v i=true ∧ adj w j=true ∧ adj i j=false := by decide +kernel

/-- At least one of the two wires depends semantically on every raw input. -/
theorem oneFull {C a b} (hm : Monotone2 C) (ex : exactPair C a b) :
    (∀ v, ¬Ignores C a v) ∨ (∀ w, ¬Ignores C b w) := by
  classical
  by_contra! h
  obtain ⟨⟨v,hv⟩,w,hw⟩ := h
  obtain ⟨i,j,hi,hj,free⟩ := separatedRays v w
  have pos := cross hm ex i (omittedNeighbors ex hv i hi) j
    (omittedNeighbors (flipPair ex) hw j hj)
  rw [free] at pos
  contradiction

private theorem fullPrice {C : Circuit} {a : ℕ} (hm : Monotone2 C)
    (lo : 26 ≤ a) (hi : a < 26+C.size) (full : ∀ v, ¬Ignores C a v) : 50 ≤ a := by
  obtain ⟨I,price,om⟩ := omittedAt hm lo hi
  have empty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => full v (om v hv))
  simpa [empty] using price

theorem oneAddress50 {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (la : 26 ≤ a) (lb : 26 ≤ b) (ha : a < 26+C.size) (hb : b < 26+C.size) :
    50 ≤ a ∨ 50 ≤ b := (oneFull hm ex).imp (fullPrice hm la ha) (fullPrice hm lb hb)

private def slot (v : W) : Fin 13 :=
  if v.val<13 then Fin.ofNat 13 v.val else -(Fin.ofNat 13 v.val)
private theorem paired : ∀ u v : W, u≠v → slot u=slot v → adj u v=true := by decide +kernel

theorem independentSize {x : X} (free : ¬hasEdge x) : (active x).card ≤ 13 := by
  classical
  have inj : Set.InjOn slot (↑(active x) : Set W) := by
    intro u hu v hv eq
    by_contra ne
    obtain ⟨p,l,inc,hp,hl⟩ := (pairEdge u v).mpr (paired u v ne eq)
    have sub (i : W) (bit : pair u v i=true) : x i=true := by
      rcases (of_decide_eq_true bit : i=u ∨ i=v) with rfl|rfl
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hv).2
    exact free ⟨p,l,inc,sub _ hp,sub _ hl⟩
  have uni := Finset.card_le_univ ((active x).image slot)
  rw [Finset.card_image_of_injOn inj] at uni
  simpa using uni

theorem strictAddress37 {C : Circuit} {a b : ℕ} (hm : Monotone2 C) (ex : exactPair C a b)
    (lo : 26 ≤ a) (hi : a < 26+C.size) {x : X} (maxim : maxNegative x)
    (on : wire C b x=true) : 37 ≤ a := by
  obtain ⟨I,price,sub⟩ := jointFaceSupport hm ex lo hi
  have h₁ := Finset.card_le_card (sub x maxim on)
  have h₂ := independentSize maxim.1
  omega
end JointFaces18950
namespace Grant18950.Short
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TerminalStars6530 Promise17245 Short18950 JointFaces18950
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def words : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60103457208008760543210000,0x73100452608000876054321000,0x0,0x31200567408008007650432100,0x0,0x0,0x0,0x0,0x0,0x1204367508008765403002100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7310045260808760543210000,0x0,0x1530726480000087605432100,0x0,0x0,0x0,0x0,0x0,0x1230467500808765040032100,0x0,0x0,0x0,0x1320457600808706543201000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x153072648000876054321000,0x0,0x0,0x0,0x0,0x0,0x231065478008760500432010,0x0,0x0,0x0,0x243056708018076543020010,0x103045278068706543201000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60013005274808760543210000,0x0,0x0,0x0,0x0,0x0,0x20031506407808706005430210,0x0,0x0,0x0,0x10035406708200876540300210,0x20045306701808076543020010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3004260751808070065403210,0x0,0x0,0x0,0x1003540670828765403002100,0x3001240678500876540300210,0x0,0x1002350674808706543201000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20400637058010800765043210,0x0,0x0,0x0,0x60300125074808765040032100,0x10200364070858765403002100,0x0,0x10200356074808076543020010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1040063705828007650432100,0x0,0x0,0x0,0x32040057601808760500432010,0x61030027504808765040032100,0x0,0x23040075608010876540300210,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x12305006480070087605432100,0x0,0x0,0x0,0x24301007650808706005430210,0x37201005460808760500432010,0x0,0x1304007560828765403002100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1230500748060876054321000,0x0,0x0,0x0,0x23540600708018070065403210,0x12340500678008706005430210,0x0,0x12300400678058765040032100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x60123050074808760543210000,0x0,0x0,0x0,0x23461070058000800765043210,0x23541070006808070065403210,0x0,0x67234050001808760500432010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2346107005808007650432100,0x2345607008010800765043210,0x0,0x2345607001808706005430210,0x0,0x0,0x0,0x0,0x0,0x7125306004808706543201000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30204560800170087605432100,0x346150700828007650432100,0x0,0x10365270400808070065403210,0x0,0x0,0x0,0x0,0x0,0x10245370600808076543020010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1034572080060876054321000,0x32045167080000087605432100,0x0,0x12045637080000800765043210,0x0,0x0,0x0,0x0,0x0,0x12003475080060876540300210,0x0,0x0,0x60103457208008760543210000,0x7310045260808760543210000,0x0,0x60013005274808760543210000,0x0,0x0,0x0,0x0,0x0,0x60123050074808760543210000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x73100452608000876054321000,0x0,0x153072648000876054321000,0x0,0x0,0x0,0x0,0x0,0x1230500748060876054321000,0x0,0x0,0x0,0x1034572080060876054321000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1530726480000087605432100,0x0,0x0,0x0,0x0,0x0,0x12305006480070087605432100,0x0,0x0,0x0,0x30204560800170087605432100,0x32045167080000087605432100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x31200567408008007650432100,0x0,0x0,0x0,0x0,0x0,0x1040063705828007650432100,0x0,0x0,0x0,0x2346107005808007650432100,0x346150700828007650432100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20400637058010800765043210,0x0,0x0,0x0,0x23461070058000800765043210,0x2345607008010800765043210,0x0,0x12045637080000800765043210,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3004260751808070065403210,0x0,0x0,0x0,0x23540600708018070065403210,0x23541070006808070065403210,0x0,0x10365270400808070065403210,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20031506407808706005430210,0x0,0x0,0x0,0x24301007650808706005430210,0x12340500678008706005430210,0x0,0x2345607001808706005430210,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x231065478008760500432010,0x0,0x0,0x0,0x32040057601808760500432010,0x37201005460808760500432010,0x0,0x67234050001808760500432010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1230467500808765040032100,0x0,0x0,0x0,0x60300125074808765040032100,0x61030027504808765040032100,0x0,0x12300400678058765040032100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1204367508008765403002100,0x0,0x0,0x0,0x1003540670828765403002100,0x10200364070858765403002100,0x0,0x1304007560828765403002100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10035406708200876540300210,0x3001240678500876540300210,0x0,0x23040075608010876540300210,0x0,0x0,0x0,0x0,0x0,0x12003475080060876540300210,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x243056708018076543020010,0x20045306701808076543020010,0x0,0x10200356074808076543020010,0x0,0x0,0x0,0x0,0x0,0x10245370600808076543020010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1320457600808706543201000,0x103045278068706543201000,0x0,0x1002350674808706543201000,0x0,0x0,0x0,0x0,0x0,0x7125306004808706543201000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def key (a b z : W) : Fin 9 := Fin.ofNat 9 (((words[a.val*26+b.val]?).getD 0 >>> (z.val*4))%16)
def good (a : W) := ∀b : W,adj a b=true → ∀x∈coreVertices a b,∀y∈coreVertices a b,
  key a b x=key a b y → x=y ∨ adj x y=true
instance (a : W) : Decidable (good a) := by unfold good;infer_instance
theorem good0 : good 0 := by decide +kernel
theorem good1 : good 1 := by decide +kernel
theorem good2 : good 2 := by decide +kernel
theorem good3 : good 3 := by decide +kernel
theorem good4 : good 4 := by decide +kernel
theorem good5 : good 5 := by decide +kernel
theorem good6 : good 6 := by decide +kernel
theorem good7 : good 7 := by decide +kernel
theorem good8 : good 8 := by decide +kernel
theorem good9 : good 9 := by decide +kernel
theorem good10 : good 10 := by decide +kernel
theorem good11 : good 11 := by decide +kernel
theorem good12 : good 12 := by decide +kernel
theorem good13 : good 13 := by decide +kernel
theorem good14 : good 14 := by decide +kernel
theorem good15 : good 15 := by decide +kernel
theorem good16 : good 16 := by decide +kernel
theorem good17 : good 17 := by decide +kernel
theorem good18 : good 18 := by decide +kernel
theorem good19 : good 19 := by decide +kernel
theorem good20 : good 20 := by decide +kernel
theorem good21 : good 21 := by decide +kernel
theorem good22 : good 22 := by decide +kernel
theorem good23 : good 23 := by decide +kernel
theorem good24 : good 24 := by decide +kernel
theorem good25 : good 25 := by decide +kernel
theorem verified (a : W) : good a := by
  fin_cases a
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
theorem independentActive {x : X} (free : ¬hasEdge x) {u v : W}
    (hu : x u=true) (hv : x v=true) : adj u v=false := by
  cases h : adj u v with
  | false => rfl
  | true =>
    obtain ⟨p,l,f,hp,hl⟩:=(pairEdge u v).mpr h
    have sup (i : W) (yes : pair u v i=true) : x i=true := by
      rcases (of_decide_eq_true yes : i=u ∨ i=v) with rfl|rfl <;> assumption
    exact (free ⟨p,l,f,sup _ hp,sup _ hl⟩).elim

theorem nine {v w : W} (ed : adj v w=true) (x : X) (free : ¬hasEdge x)
    (I : Finset W) (inside : I⊆active x) (core : I⊆coreVertices v w) : I.card≤9 := by
  have inj : Set.InjOn (key v w) (↑I : Set W) := by
    intro a ha b hb eq
    rcases verified v w ed a (core ha) b (core hb) eq with same|edge
    · exact same
    have no:=independentActive free (Finset.mem_filter.mp (inside ha)).2 (Finset.mem_filter.mp (inside hb)).2
    rw [edge] at no
    contradiction
  have cap:=Finset.card_le_univ (I.image (key v w))
  rw [Finset.card_image_of_injOn inj] at cap
  simpa using cap

theorem outsideNeighbor {x : X} (maxim : maxNegative x) (I : Finset W) (inside : I⊆active x) (big : 10≤I.card)
    (v : W) (off : x v=false) : ∃i∈I,adj i v=true := by
  by_contra! none
  obtain ⟨w,hw,ed⟩ : ∃w,x w=true ∧ adj v w=true := by
    by_contra! bad
    exact maxim.1 (boostEdge v x (fun w hw=>by simpa using bad w hw) (maxim.2 v off))
  have sub : I⊆coreVertices v w := by
    intro i hi
    have nv : adj v i=false := by rw [symm v i];simpa using none i hi
    have nw:=independentActive maxim.1 hw (Finset.mem_filter.mp (inside hi)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv,nw⟩
  have cnt:=nine ed x maxim.1 I inside sub
  omega

/-- On every input, a proper early tap is precisely the OR off its partner's maximal error. -/
theorem clause40 {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (valid : a<26+C.size) (early : a≤40)
    {x : X} (maxim : maxNegative x) (partner : wire C b x=true) (y : X) :
    wire C a y=true ↔ ∃v,x v=false ∧ y v=true := by
  obtain ⟨I,price,om⟩:=omittedAt hm internal valid
  have sub : I⊆active x := fun v hv=>missedInside ex maxim partner (om v hv)
  have size : 10≤I.card := by omega
  constructor
  · intro ya
    by_contra! no
    have le : y≤x := by
      intro v
      apply Bool.le_iff_imp.mpr
      intro hv
      cases h : x v with
      | true => rfl
      | false => have := no v h; simp_all
    have both:=Bool.le_iff_imp.mp (monotoneWire C hm a le) ya
    exact maxim.1 ((decode ex x).mp ⟨both,partner⟩)
  · rintro ⟨v,hv,vy⟩
    obtain ⟨i,hi,e⟩:=outsideNeighbor maxim I sub size v hv
    have lit:=(Finset.mem_filter.mp (omittedNeighbors ex (om i hi) v e)).2
    have le : singletonInput v≤y := by
      intro j
      apply Bool.le_iff_imp.mpr
      intro jh
      rw [show j=v from of_decide_eq_true jh]
      exact vy
    exact Bool.le_iff_imp.mp (monotoneWire C hm a le) lit

/-- The opposite tap agrees with incidence throughout the complement of the one exceptional down-set. -/
theorem partnerCorrect {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (valid : a<26+C.size) (early : a≤40)
    {x : X} (maxim : maxNegative x) (partner : wire C b x=true) {y : X}
    (outside : ∃ v, x v=false ∧ y v=true) : wire C b y=true ↔ hasEdge y := by
  have ha := (clause40 hm ex internal valid early maxim partner y).mpr outside
  exact ⟨fun hb=>(decode ex y).mp ⟨ha,hb⟩,fun ed=>((decode ex y).mpr ed).2⟩

theorem uniquePartnerError {C : Circuit} {a b : Nat} (hm : Monotone2 C) (ex : exactPair C a b)
    (internal : 26≤a) (valid : a<26+C.size) (early : a≤40)
    {x y : X} (hx : maxNegative x) (bx : wire C b x=true)
    (hy : maxNegative y) (byy : wire C b y=true) : x=y := by
  funext v
  cases h : x v <;> cases k : y v
  · rfl
  · exact (hy.1 ((partnerCorrect hm ex internal valid early hx bx ⟨v,h,k⟩).mp byy)).elim
  · exact (hx.1 ((partnerCorrect hm ex internal valid early hy byy ⟨v,k,h⟩).mp bx)).elim
  · rfl

end Grant18950.Short
