import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17661.Fixt
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev V := Fin 26
abbrev lines := singerLines3
def low (v : V) : I := ⟨v.val%13,Nat.mod_lt _ (by decide)⟩
def rel (p l : V) : Prop := p.val<13 ∧ 13≤l.val ∧ low p∈lines (low l)
def G : SimpleGraph V := SimpleGraph.fromRel rel
instance graphDec : DecidableRel G.Adj := by unfold G rel; infer_instance
def pointOf (u v : V) : I := low (min u v)
def lineOf (u v : V) : I := low (max u v)
def bits (u v : V) : V → Bool := fun i => decide (i=u ∨ i=v)
def selQ : Fin 31 → Finset I := ![{0,1,2,5},
{3,4,7,9},
{6,8,10,12},
{0,3,8,11},
{0,4,6,9},
{1,9,10,11},
{2,4,5,8},
{2,3,10,12},
{5,6,7,11},
{1,4,5,12},
{0,1,6,7},
{0,9,11,12},
{0,3,5,10},
{1,2,7,8},
{2,4,6,11},
{0,5,8,9},
{4,7,10,12},
{1,3,6,7},
{0,1,8,10},
{0,2,3,4},
{1,2,9,12},
{3,5,7,12},
{1,3,8,11},
{1,4,5,11},
{1,4,7,9},
{2,5,7,10},
{3,6,8,9},
{4,10,11,12},
{0,2,7,10},
{0,6,7,8},
{3,4,5,9}]
def sel : V → V → Fin 31 := ![![0, 0, 0, 3, 4, 0, 4, 10, 3, 4, 12, 3, 11, 0, 3, 4, 0, 0, 11, 3, 0, 0, 3, 0, 4, 0],
![0, 0, 0, 17, 9, 0, 10, 10, 13, 5, 5, 5, 9, 0, 0, 10, 0, 5, 0, 9, 0, 0, 10, 9, 0, 5],
![0, 0, 0, 7, 6, 0, 14, 13, 6, 20, 7, 14, 7, 6, 0, 0, 0, 7, 7, 0, 0, 0, 13, 6, 6, 0],
![3, 17, 7, 1, 1, 12, 17, 1, 3, 1, 7, 3, 7, 0, 3, 0, 0, 7, 1, 3, 0, 7, 3, 1, 12, 1],
![4, 9, 6, 1, 1, 6, 4, 1, 6, 1, 16, 14, 9, 6, 0, 4, 0, 0, 1, 9, 4, 0, 14, 1, 4, 1],
![0, 0, 0, 12, 6, 0, 8, 8, 6, 15, 12, 8, 9, 6, 8, 0, 0, 0, 0, 9, 0, 0, 0, 6, 6, 8],
![4, 10, 14, 17, 4, 8, 2, 8, 2, 4, 2, 8, 2, 2, 8, 2, 0, 2, 0, 0, 4, 10, 10, 0, 4, 8],
![10, 10, 13, 1, 1, 8, 8, 1, 13, 1, 16, 8, 16, 8, 8, 10, 13, 0, 1, 0, 0, 10, 10, 1, 0, 1],
![3, 13, 6, 3, 6, 6, 2, 13, 2, 15, 2, 3, 2, 2, 3, 2, 13, 2, 0, 3, 0, 0, 3, 6, 6, 0],
![4, 5, 20, 1, 1, 15, 4, 1, 15, 1, 5, 5, 11, 0, 11, 4, 5, 5, 1, 0, 4, 0, 0, 1, 4, 1],
![12, 5, 7, 7, 16, 12, 2, 16, 2, 5, 2, 5, 2, 2, 0, 2, 5, 2, 7, 12, 0, 7, 0, 0, 12, 5],
![3, 5, 14, 3, 14, 8, 8, 8, 3, 5, 5, 3, 11, 8, 3, 0, 5, 5, 11, 3, 11, 0, 3, 0, 0, 5],
![11, 9, 7, 7, 9, 9, 2, 16, 2, 11, 2, 11, 2, 2, 11, 2, 0, 2, 7, 9, 9, 7, 0, 9, 0, 0],
![0, 0, 6, 0, 6, 6, 2, 8, 2, 0, 2, 8, 2, 2, 8, 2, 25, 2, 16, 27, 14, 25, 14, 6, 6, 8],
![3, 0, 0, 3, 0, 8, 8, 8, 3, 11, 0, 3, 11, 8, 3, 29, 15, 26, 11, 3, 11, 21, 3, 21, 15, 8],
![4, 10, 0, 0, 4, 0, 2, 10, 2, 4, 2, 0, 2, 2, 29, 2, 18, 2, 16, 18, 4, 10, 10, 24, 4, 24],
![0, 0, 0, 0, 0, 0, 0, 13, 13, 5, 5, 5, 0, 25, 15, 18, 0, 5, 28, 18, 0, 0, 13, 13, 15, 5],
![0, 5, 7, 7, 0, 0, 2, 0, 2, 5, 2, 5, 2, 2, 26, 2, 5, 2, 7, 22, 20, 7, 22, 20, 26, 5],
![11, 0, 7, 1, 1, 0, 0, 1, 0, 1, 7, 11, 7, 16, 11, 16, 28, 7, 1, 27, 11, 7, 19, 1, 19, 1],
![3, 9, 0, 3, 9, 9, 0, 0, 3, 0, 12, 3, 9, 27, 3, 18, 18, 22, 27, 3, 9, 12, 3, 9, 12, 23],
![0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 0, 11, 9, 14, 11, 4, 0, 20, 11, 9, 0, 0, 14, 9, 4, 23],
![0, 0, 0, 7, 0, 0, 10, 10, 0, 0, 7, 0, 7, 25, 21, 10, 0, 7, 7, 12, 0, 0, 10, 21, 12, 17],
![3, 10, 13, 3, 14, 0, 10, 10, 3, 0, 0, 3, 0, 14, 3, 10, 13, 22, 19, 3, 14, 10, 3, 13, 19, 17],
![0, 9, 6, 1, 1, 6, 0, 1, 6, 1, 0, 0, 9, 6, 21, 24, 13, 20, 1, 9, 9, 21, 13, 1, 6, 1],
![4, 0, 6, 12, 4, 6, 4, 0, 6, 4, 12, 0, 0, 6, 15, 4, 15, 26, 19, 12, 4, 12, 19, 6, 4, 30],
![0, 5, 0, 1, 1, 8, 8, 1, 0, 1, 5, 5, 0, 8, 8, 24, 5, 5, 1, 23, 23, 17, 17, 1, 30, 1]]
def on (q : Finset I) : V → Bool := Fin.append (fun p => decide (p∈q)) (fun l => decide (l∈missLines lines q))
theorem on_row (q : Finset I) : List.ofFn (on q) = incidenceInput q (missLines lines q) := by
  unfold on incidenceInput; rw [List.ofFn_fin_append]
theorem rowsValid (k : Fin 31) : selQ k∈quadrangles lines := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · exact (show ∀ i : Fin 31, (selQ i).card=4 by decide +kernel) k
  · exact (show ∀ (i : Fin 31) (l : I), (selQ i∩lines l).card≤2 by decide +kernel) k
theorem pairCovered : ∀ u v : V, ¬G.Adj u v →
    on (selQ (sel u v)) u=true ∧ on (selQ (sel u v)) v=true := by decide +kernel
theorem pairEdge : ∀ u v : V, G.Adj u v → pointOf u v∈lines (lineOf u v) ∧
    List.ofFn (bits u v)=incidenceInput {pointOf u v} {lineOf u v} := by decide +kernel
theorem ecard : G.edgeFinset.card=52 := by decide +kernel
theorem cross : ∀ a b : V, a≠b → (Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card≤1 := by decide +kernel
theorem four (a b c d : V) (ac : a≠c) (bd : b≠d) : ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
  rintro ⟨e,f,g,h⟩
  have sub : ({b,d} : Finset V) ⊆ Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj c w) := by
    intro w hw
    rcases (show w=b ∨ w=d by simpa only [Finset.mem_insert,Finset.mem_singleton] using hw) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,f.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm,g⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_pair bd] at count
  have := cross a c ac
  omega
def left (i : I) : V := Fin.castAdd 13 i
def right (i : I) : V := Fin.natAdd 13 i
theorem matching : ∀ i : I, G.Adj (left i) (right i) := by decide
theorem labels : ∀ i : I, low (left i)=i ∧ low (right i)=i := by decide
theorem coverFloor (T : Finset V) (h : ∀ u v, G.Adj u v → u∈T ∨ v∈T) : 13≤T.card := by
  classical
  have sub : (Finset.univ : Finset I) ⊆ T.image low := by
    intro i _
    rcases h _ _ (matching i) with x|y
    · exact Finset.mem_image.mpr ⟨_,x,(labels i).1⟩
    · exact Finset.mem_image.mpr ⟨_,y,(labels i).2⟩
  have s := Finset.card_le_card sub
  exact (show 13≤(T.image low).card by simpa using s).trans (Finset.card_image_le)
end PEqualNP.Outside.L_meta_17661.Fixt
namespace PEqualNP.Outside.L_meta_17661.Counting

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

def pairBits {n : ℕ} (u v : Fin n) : Fin n → Bool := fun z => decide (z = u ∨ z = v)

def binaryOps (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2


lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l++[b]).getD l.length false=b := by simp
end PEqualNP.Outside.L_meta_17661.Counting

namespace PEqualNP.Outside.L_meta_17661.Patch
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev Flag := { e : I × I // e.1 ∈ singerLines3 e.2 }
abbrev Row := {q : Finset I // IsQuadrangle singerLines3 q}
def positive (e : Flag) := incidenceInput {e.val.1} {e.val.2}
def negative (q : Row) := incidenceInput q.val (missLines singerLines3 q.val)
def marks : Finset ℕ := Finset.Ico 13 26
def initialDeg : List ℕ := (List.range 26).map (fun i => if i ∈ marks then 1 else 0)
def value (g : Gate) (A : List Bool) := g.op.eval (g.inputs.map (fun i => A.getD i false))
def clipped : Option Flag → Gate
  | none => ⟨.or, []⟩
  | some e => ⟨.and, [e.val.1.val, 13+e.val.2.val]⟩
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem clip_legal (o : Option Flag) : legal (clipped o) := by
  cases o <;> simp [clipped, legal]

theorem clip_prefix (o : Option Flag) (A t : List Bool) (h : A.length=26) :
    value (clipped o) (A ++ t) = value (clipped o) A := by
  cases o with
  | none => rfl
  | some e =>
    have hi : e.val.1.val < A.length := by rw [h]; have := e.val.1.isLt; omega
    have hj : 13+e.val.2.val < A.length := by rw [h]; have := e.val.2.isLt; omega
    simp only [clipped, value, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

theorem clip_positive (o : Option Flag) (f : Flag) :
    value (clipped o) (positive f) = decide (o = some f) := by
  revert f o
  decide +kernel

private theorem rawOfFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) : (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

theorem clip_negative (o : Option Flag) (q : Row) :
    value (clipped o) (negative q) = false := by
  cases o with
  | none => rfl
  | some e =>
    obtain ⟨⟨p,l⟩,hp⟩ := e
    have hi : p.val < (List.ofFn (fun i : I => decide (i ∈ q.val))).length := by simpa using p.isLt
    have hj : (List.ofFn (fun i : I => decide (i ∈ q.val))).length ≤ 13+l.val := by simp
    have eq : 13+l.val - (List.ofFn (fun i : I => decide (i ∈ q.val))).length = l.val := by simp
    simp only [clipped, value, negative, incidenceInput, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append_right _ _ _ _ hj, eq, GateOp.eval]
    by_cases h : p ∈ q.val
    · have off : l ∉ missLines singerLines3 q.val := by
        intro hl
        have hd := (Finset.mem_filter.mp hl).2
        exact Finset.disjoint_left.mp hd hp h
      rw [rawOfFn _ p, rawOfFn _ l]
      simp [h,off]
    · rw [rawOfFn _ p]
      simp [h]

def leB (a b : Bool) : Prop := a=true → b=true

private theorem rel_read {r : α → α → Prop} {xs ys : List α} (h : List.Forall₂ r xs ys)
    (z : α) (hz : r z z) (i : ℕ) : r (xs.getD i z) (ys.getD i z) := by
  induction h generalizing i with
  | nil => simp [hz]
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i

private theorem rel_snoc {r : α → α → Prop} {xs ys : List α} (h : List.Forall₂ r xs ys)
    {a b : α} (hab : r a b) : List.Forall₂ r (xs++[a]) (ys++[b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

private theorem legal_mono {g : Gate} (hg : legal g) {a b : List Bool}
    (h : List.Forall₂ leB a b) : leB (value g a) (value g b) := by
  have hr (i : ℕ) := rel_read h false (fun z => z) i
  rcases hg.1 with e | e
  · simp only [leB, value, e, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro ha c hc
    obtain ⟨i,hi,rfl⟩ := hc
    exact hr i (ha _ ⟨i,hi,rfl⟩)
  · simp only [leB, value, e, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨c,⟨i,hi,rfl⟩,hc⟩
    exact ⟨_,⟨i,hi,rfl⟩,hr i hc⟩

open PEqualNP.Outside.L_meta_17661.Counting (wiresFrom wiresFrom_append wiresFrom_ext length_wiresFrom
  getD_wiresFrom_lt pairBits binaryOps)
open PEqualNP.Outside.L_meta_17661.Fixt (V G)

def testPair (u v : V) := List.ofFn (pairBits u v)
def adverse (x : List Bool) : Prop := (∃ q : Row, x=negative q) ∨ ∃ u v : V, ¬G.Adj u v ∧ x=testPair u v
def seq (xs : List Gate) (x : List Bool) := wiresFrom xs x
def leak (pre : List Gate) (g : Gate) : Prop :=
  ∃ u v : V, ¬G.Adj u v ∧ value g (seq pre (testPair u v))=true
def one (pre : List Gate) (g : Gate) := ∀ e f : Flag,
  value g (seq pre (positive e))=true → value g (seq pre (positive f))=true → e=f
def substituteOr (pre : List Gate) (g : Gate) := ∃ ins : List Nat, ins.length≤2 ∧
  (∀ e : Flag, value ⟨.or,ins⟩ (seq pre (positive e))=value g (seq pre (positive e))) ∧
  ∀ x, adverse x → leB (value ⟨.or,ins⟩ (seq pre x)) (value g (seq pre x))
def eligible (gs : List Gate) := ∀ pre g tail, gs = pre ++ g::tail →
  g.op=GateOp.and → leak pre g → one pre g ∨ substituteOr pre g
def sound (gs : List Gate) := ∀ (j : Fin gs.length), (gs.get j).op=.and →
  ∀ u v : V, ¬G.Adj u v → (seq gs (testPair u v)).getD (26+j.val) false=false

theorem seq_snoc (xs : List Gate) (g : Gate) (x : List Bool) :
  seq (xs++[g]) x=seq xs x++[value g (seq xs x)] := by rw [seq,wiresFrom_append]; rfl

private theorem pair_flag : ∀ (p l : I) (u v : V), p∈singerLines3 l → ¬G.Adj u v →
  ¬ (pairBits u v (Fin.castAdd 13 p)=true ∧ pairBits u v (Fin.natAdd 13 l)=true) := by decide +kernel

theorem clip_adverse (o : Option Flag) {x} (h : adverse x) :
    value (clipped o) x=false := by
  rcases h with ⟨q,rfl⟩|⟨u,v,uv,rfl⟩
  · exact clip_negative o q
  · cases o with
    | none => rfl
    | some e =>
      obtain ⟨⟨p,l⟩,pl⟩ := e
      let a : V := Fin.castAdd 13 p
      let b : V := Fin.natAdd 13 l
      change GateOp.and.eval [(List.ofFn (pairBits u v)).getD a.val false,(List.ofFn (pairBits u v)).getD b.val false]=false
      rw [rawOfFn,rawOfFn]
      apply Bool.eq_false_iff.mpr
      intro h
      apply pair_flag p l u v pl uv
      simpa [GateOp.eval,a,b] using h

theorem adv_len {x} (h : adverse x) : x.length=26 := by
  rcases h with ⟨q,rfl⟩|⟨u,v,_,rfl⟩
  · simp [negative,incidenceInput]
  · simp [testPair]

theorem sound_snoc {zs : List Gate} (s : sound zs) {g : Gate} (localRule : g.op=.and → ¬leak zs g) :
    sound (zs++[g]) := by
  intro j op u v non
  let x := testPair u v
  change (seq (zs++[g]) x).getD (26+j.val) false=false
  rw [seq_snoc]
  have len : (seq zs x).length=26+zs.length := by simp [seq,length_wiresFrom,x,testPair]
  have jb := j.isLt
  simp only [List.length_append,List.length_cons,List.length_nil] at jb
  by_cases old : j.val<zs.length
  · rw [List.getD_append _ _ _ _ (by omega)]
    apply s ⟨j.val,old⟩ _ u v non
    change ((zs++[g])[j.val]'j.isLt).op=.and at op
    rw [List.get_eq_getElem]
    simpa only [List.getElem_append_left old] using op
  · have last : j.val=zs.length := by omega
    have gate : g.op=.and := by
      change ((zs++[g])[j.val]'j.isLt).op=.and at op
      simpa [List.getElem_append_right (Nat.le_of_not_lt old),last] using op
    rw [last,←len,Counting.getD_snoc_eq]
    exact Bool.eq_false_iff.mpr (fun hit => localRule gate ⟨u,v,non,hit⟩)

structure Fit (gs zs : List Gate) : Prop where
  len : zs.length=gs.length
  legalZ : ∀ g∈zs, legal g
  clean : sound zs
  pos : ∀ e : Flag, seq zs (positive e)=seq gs (positive e)
  neg : ∀ x, adverse x → List.Forall₂ leB (seq zs x) (seq gs x)

theorem repairPair (gs : List Gate) (hg : ∀ g∈gs, legal g) (sp : eligible gs) :
    ∃ zs, Fit gs zs := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[],rfl,by simp,?_,fun _ => rfl,?_⟩
    · intro j; exact j.elim0
    · intro x hx
      clear hx
      change List.Forall₂ leB x x
      induction x with
      | nil => exact .nil
      | cons a t ih => exact .cons (fun h => h) ih
  | append_singleton gs g ih =>
    have old : eligible gs := fun p f tail eq => sp p f (tail++[g]) (by simp [eq,List.append_assoc])
    obtain ⟨zs,fit⟩ := ih (fun f hf => hg f (List.mem_append_left _ hf)) old
    have lg := hg g (by simp)
    have stepFit (w : Gate) (lgw : legal w) (safeW : w.op=.and → ¬leak zs w)
        (posW : ∀ e, value w (seq zs (positive e))=value g (seq gs (positive e)))
        (negW : ∀ x, adverse x → leB (value w (seq zs x)) (value g (seq gs x))) :
        Fit (gs++[g]) (zs++[w]) := by
      refine ⟨by simp [fit.len],?_,sound_snoc fit.clean safeW,?_,?_⟩
      · intro f hf
        rcases List.mem_append.mp hf with h|h
        · exact fit.legalZ f h
        · simpa only [List.mem_singleton.mp h] using lgw
      · intro e
        rw [seq_snoc,seq_snoc,posW,fit.pos]
      · intro x hx
        rw [seq_snoc,seq_snoc]
        exact rel_snoc (fit.neg x hx) (negW x hx)
    by_cases bad : g.op=.and ∧ leak gs g
    · rcases sp gs g [] rfl bad.1 bad.2 with uniq | alt
      · have name : ∃ o : Option Flag, ∀ e, value g (seq gs (positive e))=decide (o=some e) := by
          by_cases has : ∃ e, value g (seq gs (positive e))=true
          · obtain ⟨f,hf⟩ := has
            refine ⟨some f,?_⟩
            intro e
            by_cases eq : e=f
            · subst e; simp [hf]
            · have no := Bool.eq_false_iff.mpr (fun h => eq (uniq e f h hf))
              simp [no,Ne.symm eq]
          · refine ⟨none,?_⟩
            intro e; simpa using Bool.eq_false_iff.mpr (fun h => has ⟨e,h⟩)
        obtain ⟨o,on⟩ := name
        have base (x : List Bool) (hl : x.length=26) :
            value (clipped o) (seq zs x)=value (clipped o) x := by
          obtain ⟨t,ht,_⟩ := wiresFrom_ext zs x
          change value (clipped o) (wiresFrom zs x)=_
          rw [ht,clip_prefix o x t hl]
        refine ⟨_,stepFit (clipped o) (clip_legal o) ?_ ?_ ?_⟩
        · rintro _ ⟨u,v,non,h⟩
          have nx : adverse (testPair u v) := Or.inr ⟨u,v,non,rfl⟩
          rw [base _ (adv_len nx),clip_adverse _ nx] at h
          contradiction
        · intro e
          rw [base _ (by simp [positive,incidenceInput]),clip_positive,on]
        · intro x hx h
          rw [base _ (adv_len hx),clip_adverse _ hx] at h
          contradiction
      · obtain ⟨ins,len,good,down⟩ := alt
        let z : Gate := ⟨.or,ins⟩
        have legalOr : legal z := ⟨Or.inr rfl,len⟩
        refine ⟨_,stepFit z legalOr (by intro impossible; cases impossible) ?_ ?_⟩
        · intro e; rw [fit.pos]; exact good e
        · intro x hx hit; exact down x hx (legal_mono legalOr (fit.neg x hx) hit)
    · refine ⟨_,stepFit g lg ?_ (fun e => congrArg (value g) (fit.pos e)) (fun x hx => legal_mono lg (fit.neg x hx))⟩
      rintro op ⟨u,v,non,hit⟩
      exact bad ⟨op,u,v,non,legal_mono lg (fit.neg _ (Or.inr ⟨u,v,non,rfl⟩)) hit⟩


end PEqualNP.Outside.L_meta_17661.Patch
