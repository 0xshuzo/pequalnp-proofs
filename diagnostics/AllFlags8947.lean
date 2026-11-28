import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8947
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def evalFrom {α : Type} (d : α) (op : GateOp → List α → α) (gates : List Gate) (xs : List α) :
    List α :=
  gates.foldl (fun u g => u ++ [op g.op (g.inputs.map fun i => u.getD i d)]) xs

private lemma evalFrom_cons {α : Type} (d : α) (op : GateOp → List α → α) (g : Gate) (gs : List Gate)
    (xs : List α) :
    evalFrom d op (g :: gs) xs = evalFrom d op gs
      (xs ++ [op g.op (g.inputs.map fun i => xs.getD i d)]) := rfl

private lemma evalFrom_length {α : Type} (d : α) (op : GateOp → List α → α) (gs : List Gate)
    (xs : List α) : (evalFrom d op gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [evalFrom]
  | cons g gs ih => rw [evalFrom_cons, ih]; simp; omega

private lemma evalFrom_input {α : Type} (d : α) (op : GateOp → List α → α) (gs : List Gate)
    (xs : List α) (i : ℕ) (hi : i < xs.length) :
    (evalFrom d op gs xs).getD i d = xs.getD i d := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [evalFrom_cons, ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

private def circuitValue {n : ℕ} (C : Circuit) (z : Fin n → Bool) (w : ℕ) : Bool :=
  (evalFrom false GateOp.eval C.gates (List.ofFn z)).getD w false

private lemma value_input {n : ℕ} (C : Circuit) (z : Fin n → Bool) {w : ℕ} (hw : w < n) :
    circuitValue C z w = z ⟨w, hw⟩ := by
  have hi : w < (List.ofFn z).length := by simpa using hw
  unfold circuitValue
  rw [evalFrom_input _ _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
  simp

private def addGate (n : ℕ) (C : Circuit) (op : GateOp) (a b : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨op,[a,b]⟩], n + C.size⟩

private lemma addSize (n : ℕ) (C : Circuit) (op : GateOp) (a b : ℕ) :
    (addGate n C op a b).size = C.size + 1 := by simp [Circuit.size, addGate]

private lemma addAO {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C)
    {op : GateOp} (hop : op = .and ∨ op = .or) {a b : ℕ} (ha : a < n+C.size) (hb : b < n+C.size) :
    PEqualNP.TopForm.IsAO2 n (addGate n C op a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h.1 g hg
    · obtain rfl := List.mem_singleton.mp hg
      exact hop
  · intro j hj i hi
    change j < (C.gates ++ [_]).length at hj
    change i ∈ ((C.gates ++ [_]).getD j _).inputs at hi
    by_cases hj' : j < C.gates.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact h.2.1 j hj' i hi
    · simp only [List.length_append, List.length_singleton] at hj
      obtain rfl : j = C.gates.length := by omega
      rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
      simp at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h.2.2 g hg
    · obtain rfl := List.mem_singleton.mp hg
      rfl

private lemma evalLast {α : Type} (d : α) (f : GateOp → List α → α) (xs : List α)
    {n : ℕ} (hx : xs.length = n) (C : Circuit) (op : GateOp) (a b i : ℕ) :
    (evalFrom d f (addGate n C op a b).gates xs).getD i d =
    if i = n+C.size then f op [(evalFrom d f C.gates xs).getD a d,(evalFrom d f C.gates xs).getD b d]
    else (evalFrom d f C.gates xs).getD i d := by
  let w := evalFrom d f C.gates xs
  have hl : w.length = n+C.size := by simp [w,evalFrom_length,hx,Circuit.size]
  change (evalFrom d f (C.gates ++ [_]) xs).getD i d = _
  simp only [evalFrom,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil]
  change (w ++ [f op [w.getD a d,w.getD b d]]).getD i d = if i = n+C.size then _ else w.getD i d
  rcases lt_trichotomy i (n+C.size) with hi | rfl | hi
  · rw [if_neg hi.ne,List.getD_append _ _ _ _ (by omega)]
  · rw [if_pos rfl,List.getD_append_right _ _ _ _ (by omega)]
    simp [hl] <;> rfl
  · rw [if_neg hi.ne',List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

private lemma boolLast {n : ℕ} (C : Circuit) (z : Fin n → Bool) (op : GateOp) (a b i : ℕ) :
    circuitValue (addGate n C op a b) z i = if i = n+C.size then
      op.eval [circuitValue C z a,circuitValue C z b] else circuitValue C z i :=
  evalLast _ _ _ List.length_ofFn _ _ _ _ _


inductive Term (n : ℕ) where
  | vari : Fin n → Term n
  | bin : Bool → Term n → Term n → Term n

def combine (d a b : Bool) := bif d then a || b else a && b
def kind (d : Bool) : GateOp := bif d then .or else .and

def Term.val {n} : Term n → (Fin n → Bool) → Bool
  | .vari i, z => z i
  | .bin d a b, z => combine d (a.val z) (b.val z)

lemma kind_eval (d a b : Bool) : (kind d).eval [a,b] = combine d a b := by
  cases d <;> cases a <;> cases b <;> rfl
lemma combine_poison (d a b c : Bool) :
    combine d (a || c) (b || c) = (combine d a b || c) := by
  cases d <;> cases a <;> cases b <;> cases c <;> rfl

def Ext (n : ℕ) (C D : Circuit) : Prop := C.size ≤ D.size ∧
  ∀ (z : Fin n → Bool) (w : ℕ), w < n + C.size → circuitValue D z w = circuitValue C z w
def Lit {n : ℕ} (C D : Circuit) (p : Fin n) : Prop :=
  ∀ (z : Fin n → Bool), z p = true → ∀ j, C.size ≤ j → j < D.size → circuitValue D z (n+j) = true

lemma Ext.trans' {n C D E} (h : Ext n C D) (k : Ext n D E) : Ext n C E := by
  refine ⟨le_trans h.1 k.1, ?_⟩
  intro z w hw
  rw [k.2 z w (by have := h.1; omega), h.2 z w hw]

lemma Lit.trans' {n C D E} {g : Fin n} (h : Lit C D g) (k : Lit D E g)
    (keep : Ext n D E) : Lit C E g := by
  intro z hz j lo hi
  by_cases hd : j < D.size
  · rw [keep.2 z (n+j) (by omega)]
    exact h z hz j lo hd
  · exact k z hz j (by omega) hi

lemma stepExt (n : ℕ) (C : Circuit) (op : GateOp) (a b : ℕ) :
    Ext n C (addGate n C op a b) := by
  refine ⟨by rw [addSize]; omega, ?_⟩
  intro z w hw
  rw [boolLast, if_neg (Nat.ne_of_lt hw)]

lemma stepLit {n : ℕ} (p : Fin n) (C : Circuit) (op : GateOp) (a b : ℕ)
    (on : ∀ z : Fin n → Bool, z p = true →
      op.eval [circuitValue C z a,circuitValue C z b] = true) :
    Lit C (addGate n C op a b) p := by
  intro z hz j lo hi
  rw [addSize] at hi
  have eq : j=C.size := by omega
  rw [eq,boolLast,if_pos rfl]
  exact on z hz

theorem poisonBuild {n : ℕ} (p : Fin n) (t : Term n) :
    ∀ C : Circuit, PEqualNP.TopForm.IsAO2 n C → ∃ D : Circuit,
      PEqualNP.TopForm.IsAO2 n D ∧ Ext n C D ∧ Lit C D p ∧
      D.output < n+D.size ∧ ∀ z : Fin n → Bool, circuitValue D z D.output = (t.val z || z p) := by
  induction t with
  | vari i =>
    intro C ao
    let D := addGate n C .or i.val p.val
    have valid : PEqualNP.TopForm.IsAO2 n D := addAO ao (Or.inr rfl) (by have := i.isLt; omega) (by have := p.isLt; omega)
    have ev (z : Fin n → Bool) : circuitValue D z D.output = (z i || z p) := by
      change circuitValue (addGate n C .or i.val p.val) z (n+C.size) = _
      rw [boolLast, if_pos rfl, value_input C z i.isLt, value_input C z p.isLt]
      simp [GateOp.eval]
    refine ⟨D,valid,stepExt _ _ _ _ _,?_,?_,ev⟩
    · apply stepLit
      intro z hz
      rw [value_input C z p.isLt]
      simp [GateOp.eval,hz]
    · change n+C.size < n+(addGate n C .or i.val p.val).size
      rw [addSize]; omega
  | bin d a b ia ib =>
    intro C ao
    obtain ⟨D,ad,cd,ld,od,ed⟩ := ia C ao
    obtain ⟨E,ae,de,le,oe,ee⟩ := ib D ad
    let F := addGate n E (kind d) D.output E.output
    have od' : D.output < n+E.size := by have := de.1; omega
    have good : kind d = .and ∨ kind d = .or := by cases d <;> simp [kind]
    have ef := stepExt n E (kind d) D.output E.output
    have ev (z : Fin n → Bool) : circuitValue F z F.output =
        (combine d (a.val z) (b.val z) || z p) := by
      change circuitValue (addGate n E (kind d) D.output E.output) z (n+E.size) = _
      rw [boolLast,if_pos rfl,kind_eval,de.2 z _ od,ed,ee,combine_poison]
    refine ⟨F,addAO ae good od' oe,(cd.trans' de).trans' ef,?_,?_,ev⟩
    · apply (ld.trans' le de).trans' _ ef
      apply stepLit
      intro z hz
      rw [kind_eval,de.2 z _ od,ed,ee,hz]
      cases d <;> simp [combine]
    · change n+E.size < n+(addGate n E (kind d) D.output E.output).size
      rw [addSize]; omega


theorem noBirthBeforeJoin {n : ℕ} (p l : Fin n) (t : Term n)
    (edge : ∀ z : Fin n → Bool, z p = true → z l = true → t.val z = true) :
    ∃ (F : Circuit) (k m : ℕ), PEqualNP.TopForm.IsAO2 n F ∧ F.size = k+2 ∧
      F.output=n+k+1 ∧ F.gates[k]? = some ⟨.and,
        [PEqualNP.TopForm.opnd F k 0, PEqualNP.TopForm.opnd F k 1]⟩ ∧
      (∀ z : Fin n → Bool, circuitValue F z (n+k) = t.val z ∧
        circuitValue F z F.output = t.val z) ∧ m ≤ k ∧
      (∀ z : Fin n → Bool, z p = true → ∀ j < m, circuitValue F z (n+j) = true) ∧
      (∀ z : Fin n → Bool, z l = true → ∀ j, m ≤ j → j < k → circuitValue F z (n+j) = true) := by
  let C : Circuit := ⟨[],0⟩
  have zc : C.size=0 := rfl
  have a : PEqualNP.TopForm.IsAO2 n C := by
    refine ⟨?_,?_,?_⟩
    · intro g hg; cases hg
    · intro j hj; simp [C] at hj
    · intro g hg; cases hg
  obtain ⟨D,ad,cd,ld,od,ed⟩ := poisonBuild p t C a
  obtain ⟨E,ae,de,le,oe,ee⟩ := poisonBuild l t D ad
  let G := addGate n E .and D.output E.output
  have ag : PEqualNP.TopForm.IsAO2 n G := addAO ae (Or.inl rfl) (by have := de.1; omega) oe
  have kg : G.size = E.size+1 := addSize ..
  have og : G.output = n+E.size := rfl
  let F := addGate n G .or G.output G.output
  have fg : G.output<n+G.size := by omega
  have af : PEqualNP.TopForm.IsAO2 n F := addAO ag (Or.inr rfl) fg fg
  have kf : F.size = G.size+1 := addSize ..
  have of' : F.output = n+G.size := rfl
  have ef : Ext n E F := (stepExt n E .and D.output E.output).trans' (stepExt n G .or G.output G.output)
  have gf : Ext n G F := stepExt n G .or G.output G.output
  have ge (z : Fin n → Bool) : circuitValue G z G.output = t.val z := by
    change circuitValue (addGate n E .and D.output E.output) z (n+E.size) = _
    rw [boolLast,if_pos rfl,de.2 z _ od,ed,ee]
    have h := edge z
    cases h1 : t.val z <;> cases h2 : z p <;> cases h3 : z l <;> simp_all [GateOp.eval]
  refine ⟨F,E.size,D.size,af,by omega,by omega,?_,?_,de.1,?_,?_⟩
  · have get : F.gates[E.size]? = some ⟨.and,[D.output,E.output]⟩ := by
      change ((E.gates++[_])++[_])[E.gates.length]? = _
      rw [List.getElem?_append_left (by simp)]
      simp
    have gat : PEqualNP.MetaComplexity.NestedCover.gateAt F E.size = ⟨.and,[D.output,E.output]⟩ := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD,get]
      rfl
    simpa [PEqualNP.TopForm.opnd,gat] using get
  · intro z
    have keep : circuitValue F z (n+E.size) = t.val z := by
      rw [gf.2 z _ (by omega), ← og, ge]
    refine ⟨keep,?_⟩
    change circuitValue (addGate n G .or G.output G.output) z (n+G.size) = _
    rw [boolLast,if_pos rfl,ge]
    cases t.val z <;> rfl
  · intro z hp j hj
    rw [ef.2 z _ (by have := de.1; omega),de.2 z _ (by omega)]
    exact ld z hp j (by omega) hj
  · intro z hl j hj hj'
    rw [ef.2 z _ (by omega)]
    exact le z hl j hj hj'


def edgeTerm {N : ℕ} (e : Fin N × Fin N) : Term (N+N) :=
  .bin false (.vari (Fin.castAdd N e.1)) (.vari (Fin.natAdd N e.2))

def allEdges {N : ℕ} (seed : Fin N × Fin N) : List (Fin N × Fin N) → Term (N+N)
  | [] => edgeTerm seed
  | e :: es => .bin true (edgeTerm e) (allEdges seed es)

lemma allEdges_spec {N : ℕ} (seed : Fin N × Fin N) (es : List (Fin N × Fin N)) (z : Fin (N+N) → Bool) :
    (allEdges seed es).val z = true ↔
      ∃ e, (e = seed ∨ e ∈ es) ∧ z (Fin.castAdd N e.1)=true ∧ z (Fin.natAdd N e.2)=true := by
  induction es with
  | nil => simp [allEdges,edgeTerm,Term.val,combine]
  | cons e es ih =>
    simp only [allEdges,Term.val,combine,edgeTerm,Bool.or_eq_true,Bool.and_eq_true,List.mem_cons]
    rw [ih]
    constructor
    · rintro (⟨h1,h2⟩|⟨a,ha,h1,h2⟩)
      · exact ⟨e,Or.inr (Or.inl rfl),h1,h2⟩
      · exact ⟨a,ha.elim Or.inl (fun h => Or.inr (Or.inr h)),h1,h2⟩
    · rintro ⟨a,h,h1,h2⟩
      rcases h with hs | he | hr
      · exact Or.inr ⟨a,Or.inl hs,h1,h2⟩
      · subst a; exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨a,Or.inr hr,h1,h2⟩

theorem allFlagsFirst {N : ℕ} (S : Fin N → Finset (Fin N)) (p l : Fin N) (pl : p∈S l) :
    ∃ (F : Circuit) (k m : ℕ), PEqualNP.TopForm.IsAO2 (N+N) F ∧ F.size=k+2 ∧
      F.output=N+N+k+1 ∧ F.gates[k]? = some ⟨.and,
        [TopForm.opnd F k 0, TopForm.opnd F k 1]⟩ ∧
      (∀ z : Fin (N+N) → Bool, (circuitValue F z (N+N+k)=true ↔
        ∃ a b : Fin N, a∈S b ∧ z (Fin.castAdd N a)=true ∧ z (Fin.natAdd N b)=true) ∧
        circuitValue F z F.output = circuitValue F z (N+N+k)) ∧ m≤k ∧
      (∀ z : Fin (N+N) → Bool, z (Fin.castAdd N p)=true → ∀ j<m, circuitValue F z (N+N+j)=true) ∧
      (∀ z : Fin (N+N) → Bool, z (Fin.natAdd N l)=true → ∀ j, m≤j → j<k → circuitValue F z (N+N+j)=true) := by
  classical
  let E := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1∈S e.2)
  let t := allEdges (p,l) E.toList
  have spec (z : Fin (N+N) → Bool) :
      t.val z=true ↔ ∃ a b : Fin N, a∈S b ∧ z (Fin.castAdd N a)=true ∧ z (Fin.natAdd N b)=true := by
    rw [show t.val z=true ↔ _ from allEdges_spec (p,l) E.toList z]
    constructor
    · rintro ⟨⟨a,b⟩,h,h1,h2⟩
      refine ⟨a,b,?_,h1,h2⟩
      rcases h with h|h
      · cases h; exact pl
      · simpa [E] using h
    · rintro ⟨a,b,hab,h1,h2⟩
      exact ⟨(a,b),Or.inr (by simpa [E] using hab),h1,h2⟩
  obtain ⟨F,k,m,ao,sz,ou,op,ev,le,low,high⟩ :=
    noBirthBeforeJoin (Fin.castAdd N p) (Fin.natAdd N l) t
      (fun z hp hl => (spec z).mpr ⟨p,l,pl,hp,hl⟩)
  refine ⟨F,k,m,ao,sz,ou,op,?_,le,low,high⟩
  intro z
  exact ⟨by rw [(ev z).1]; exact spec z,(ev z).2.trans (ev z).1.symm⟩

end PEqualNP.Outside.L_meta_8947
