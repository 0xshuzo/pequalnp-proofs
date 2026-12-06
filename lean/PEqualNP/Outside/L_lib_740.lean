import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_740_aux

open PEqualNP.CircuitLowerBounds

def bcount (G : List Gate) := G.countP (fun g => g.inputs.length == 2)

def admitted (g : Gate) :=
  g.inputs.length ≤ 2 ∧ (g.op = .and ∨ g.op = .or ∨ g.op = .not ∨ g.op = .mod 2)

def safe (m : ℕ) (G : List Gate) :=
  ∀ j < G.length, ∀ i ∈ (G.getD j ⟨.or, []⟩).inputs, i < m+j

def readWire (W : List Bool) (k : ℕ) := W.getD k false

def step (W : List Bool) (g : Gate) := W ++ [g.op.eval (g.inputs.map (readWire W))]

def run (G : List Gate) (W : List Bool) := G.foldl step W

lemma run_append (G H : List Gate) (W : List Bool) : run (G ++ H) W = run H (run G W) := by
  simp [run, List.foldl_append]

lemma run_snoc (G : List Gate) (g : Gate) (W : List Bool) : run (G ++ [g]) W = step (run G W) g := by
  rw [run_append]
  rfl

lemma run_length (G : List Gate) (W : List Bool) : (run G W).length = W.length+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton G g ih => simp only [run_snoc, step, List.length_append, List.length_singleton, ih, Nat.add_assoc]

lemma run_preserve (G : List Gate) (W : List Bool) (i : ℕ) (hi : i < W.length) :
    readWire (run G W) i = readWire W i := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih =>
    rw [run_snoc, readWire, step, List.getD_append]
    · exact ih
    · rw [run_length]; omega

lemma read_snoc_at (W : List Bool) (b : Bool) :
    readWire (W ++ [b]) W.length = b := by
  rw [readWire, List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma read_snoc_other (W : List Bool) (b : Bool) {i : ℕ} (hi : i ≠ W.length) :
    readWire (W ++ [b]) i = readWire W i := by
  by_cases h : i<W.length
  · exact List.getD_append _ _ _ _ h
  · unfold readWire
    rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_singleton]; omega),
      List.getD_eq_default _ _ (by omega)]

lemma bcount_append (G H : List Gate) : bcount (G ++ H) = bcount G + bcount H := by
  exact List.countP_append

lemma safe_single (m : ℕ) (g : Gate) :
    safe m [g] ↔ ∀ i ∈ g.inputs, i < m := by
  constructor
  · intro h i hi
    simpa using h 0 (by simp) i (by simpa using hi)
  · intro h j hj i hi
    have hj0 : j=0 := by simpa using hj
    subst j
    simpa using h i (by simpa using hi)

lemma safe_append {m : ℕ} {G H : List Gate} (hG : safe m G) (hH : safe (m+G.length) H) :
    safe m (G ++ H) := by
  intro j hj i hi
  by_cases h : j < G.length
  · apply hG j h i
    simpa only [List.getD_append _ _ _ _ h] using hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    have hjH : j - G.length < H.length := by simp only [List.length_append] at hj; omega
    have := hH _ hjH i hi
    omega

abbrev Lit := Option ℕ × Bool

def validLit (m : ℕ) (l : Lit) : Prop := ∀ i, l.1 = some i → i < m

def litValue (W : List Bool) (l : Lit) : Bool :=
  match l.1 with
  | none => l.2
  | some i => Bool.xor (readWire W i) l.2

def constLit (b : Bool) : Lit := (none,b)

def changeSign (l : Lit) (q : Bool) : Lit := (l.1,Bool.xor l.2 q)

lemma const_valid (m : ℕ) (b : Bool) : validLit m (constLit b) := by
  simp [validLit,constLit]

lemma lit_mono {m t : ℕ} {l : Lit} (h : validLit m l) (hk : m ≤ t) : validLit t l :=
  fun i hi => (h i hi).trans_le hk

lemma lit_preserve (G : List Gate) (W : List Bool) (l : Lit) (h : validLit W.length l) :
    litValue (run G W) l = litValue W l := by
  cases e : l.1 with
  | none => simp [litValue,e]
  | some i => simp [litValue,e,run_preserve G W i (h i e)]

lemma sign_value (w : List Bool) (l : Lit) (q : Bool) :
    litValue w (changeSign l q) = Bool.xor (litValue w l) q := by
  rcases l with ⟨a,b⟩
  cases a with
  | none => rfl
  | some i =>
    change Bool.xor (readWire w i) (Bool.xor b q) = Bool.xor (Bool.xor (readWire w i) b) q
    cases readWire w i <;> cases b <;> cases q <;> rfl

-- A literal needs at most one extra gate at the point where it is read.
def emit (m : ℕ) (l : Lit) : List Gate × ℕ :=
  match l.1, l.2 with
  | none, false => ([⟨.or,[]⟩],m)
  | none, true => ([⟨.and,[]⟩],m)
  | some i, false => ([],i)
  | some i, true => ([⟨.not,[i]⟩],m)

lemma emit_shape {m : ℕ} {l : Lit} (h : validLit m l) :
    let E := emit m l
    E.1.length ≤ 1 ∧ bcount E.1 = 0 ∧ safe m E.1 ∧
    (∀ g ∈ E.1, admitted g) ∧ E.2 < m+E.1.length := by
  rcases l with ⟨a,b⟩
  cases a with
  | none => cases b <;> simp [emit, bcount, safe_single, admitted]
  | some i =>
    have hi : i < m := h i rfl
    cases b <;> simp [emit, bcount, safe_single, safe, admitted, hi]

lemma emit_value {m : ℕ} {l : Lit} (W : List Bool) (hw : W.length=m) :
    let E := emit m l
    readWire (run E.1 W) E.2 = litValue W l := by
  subst m
  rcases l with ⟨a,b⟩
  cases a with
  | none => cases b <;> simp [emit, run, step, read_snoc_at, GateOp.eval, litValue]
  | some i =>
    cases b
    · change readWire W i = Bool.xor (readWire W i) false
      cases readWire W i <;> rfl
    · change readWire (W ++ [!(readWire W i)]) W.length = _
      rw [read_snoc_at]
      change (! (readWire W i)) = Bool.xor (readWire W i) true
      cases readWire W i <;> rfl

abbrev Plan := Bool ⊕ ((ℕ × Bool) ⊕ (Fin 3 × ℕ × ℕ × Bool))

def opcode (b : Fin 3) : GateOp := ![GateOp.and, GateOp.or, GateOp.mod 2] b

lemma opcode_ok (b : Fin 3) : opcode b = .and ∨ opcode b = .or ∨ opcode b = .not ∨ opcode b = .mod 2 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

def constant (b : Bool) : Plan := .inl b
def refPlan (i : ℕ) (b : Bool) : Plan := .inr (.inl (i,b))
def binary (b : Fin 3) (i j : ℕ) (q : Bool) : Plan := .inr (.inr (b,i,j,q))

def planValue (f : ℕ → Bool) : Plan → Bool
  | .inl b => b
  | .inr (.inl (i,q)) => Bool.xor (f i) q
  | .inr (.inr (b,i,j,q)) => Bool.xor ((opcode b).eval [f i, f j]) q

def deps : Plan → Finset ℕ
  | .inl _ => ∅
  | .inr (.inl (i,_)) => {i}
  | .inr (.inr (_,i,j,_)) => {i,j}

def planCount : Plan → ℕ
  | .inr (.inr _) => 1
  | _ => 0

lemma deps_card (P : Plan) : (deps P).card ≤ planCount P + 1 := by
  rcases P with q | (⟨i,q⟩ | ⟨b,i,j,q⟩)
  · simp [deps, planCount]
  · simp [deps, planCount]
  · change (insert i ({j} : Finset ℕ)).card ≤ 2
    exact (Finset.card_insert_le _ _).trans (by simp)

lemma plan_congr (P : Plan) (f g : ℕ → Bool) (h : ∀ i ∈ deps P, f i=g i) :
    planValue f P = planValue g P := by
  rcases P with q | (⟨i,q⟩ | ⟨b,i,j,q⟩)
  · rfl
  · simp only [planValue, h i (by simp [deps])]
  · simp only [planValue, h i (by simp [deps]), h j (by simp [deps])]

def unaryPlan (op : GateOp) (i : ℕ) : Plan :=
  if op.eval [false] = op.eval [true] then constant (op.eval [false]) else refPlan i (op.eval [false])

def twoPlan (op : GateOp) (i j : ℕ) : Plan :=
  match op with
  | .and => binary 0 i j false
  | .or => binary 1 i j false
  | .not => refPlan i true
  | .maj => binary 1 i j false
  | .mod 1 => constant true
  | .mod 2 => binary 2 i j false
  | .mod _ => binary 1 i j true

def normalize (g : Gate) : Plan :=
  match g.inputs with
  | [] => constant (g.op.eval [])
  | [i] => unaryPlan g.op i
  | i :: j :: _ => twoPlan g.op i j

lemma unary_value (op : GateOp) (i : ℕ) (f : ℕ → Bool) :
    planValue f (unaryPlan op i) = op.eval [f i] := by
  cases hf : f i <;> cases h0 : op.eval [false] <;> cases h1 : op.eval [true] <;>
    simp [unaryPlan,constant,refPlan,planValue,hf,h0,h1]

lemma two_value (op : GateOp) (i j : ℕ) (f : ℕ → Bool) :
    planValue f (twoPlan op i j) = op.eval [f i,f j] := by
  cases op with
  | mod m =>
    rcases m with _ | _ | _ | m <;> cases hi : f i <;> cases hj : f j <;>
      simp [twoPlan,binary,constant,planValue,opcode,GateOp.eval,hi,hj,List.count_cons,Nat.mod_eq_of_lt]
  | _ =>
    cases hi : f i <;> cases hj : f j <;>
      simp [twoPlan,binary,refPlan,planValue,opcode,GateOp.eval,hi,hj]

lemma normalize_value (g : Gate) (hn : g.inputs.length≤2) (f : ℕ → Bool) :
    planValue f (normalize g) = g.op.eval (g.inputs.map f) := by
  rcases g with ⟨op, inp⟩
  rcases inp with _ | ⟨i, _ | ⟨j, _ | ⟨k,rest⟩⟩⟩
  · rfl
  · exact unary_value _ _ _
  · exact two_value _ _ _ _
  · simp at hn

lemma normalize_count (g : Gate) (hn : g.inputs.length≤2) :
    planCount (normalize g) ≤ bcount [g] := by
  rcases g with ⟨op, inp⟩
  rcases inp with _ | ⟨i, _ | ⟨j, _ | ⟨k,rest⟩⟩⟩
  · simp [normalize,planCount,constant,bcount]
  · simp [normalize,unaryPlan,bcount]; split <;> simp [planCount,constant,refPlan]
  · cases op with
    | mod m => rcases m with _ | _ | _ | m <;>
        simp [normalize,twoPlan,binary,constant,planCount,bcount]
    | _ => simp [normalize,twoPlan,binary,refPlan,planCount,bcount]
  · simp at hn

def lower (k : ℕ) (f : ℕ → Lit) : Plan → List Gate × Lit
  | .inl b => ([],constLit b)
  | .inr (.inl (i,q)) => ([],changeSign (f i) q)
  | .inr (.inr (b,i,j,q)) =>
    let A := emit k (f i)
    let B := emit (k + A.1.length) (f j)
    ((A.1 ++ B.1) ++ [⟨opcode b,[A.2,B.2]⟩], (some (k+A.1.length+B.1.length),q))

set_option maxHeartbeats 1000000 in
lemma lower_shape (k : ℕ) (f : ℕ → Lit) (P : Plan) (hv : ∀ i ∈ deps P, validLit k (f i)) :
    let R := lower k f P
    bcount R.1 = planCount P ∧ R.1.length ≤ 3 * planCount P ∧
      safe k R.1 ∧ (∀ g ∈ R.1, admitted g) ∧ validLit (k+R.1.length) R.2 := by
  rcases P with c | (⟨i,q⟩ | ⟨b,i,j,q⟩)
  · simp [lower,planCount,const_valid,safe,bcount]
  · have hi := hv i (by simp [deps])
    simpa [lower,planCount,safe,bcount,changeSign,validLit] using hi
  let A := emit k (f i)
  let B := emit (k+A.1.length) (f j)
  let T : Gate := ⟨opcode b,[A.2,B.2]⟩
  have hi : validLit k (f i) := hv i (by simp [deps])
  have hj : validLit (k+A.1.length) (f j) := lit_mono (hv j (by simp [deps])) (by omega)
  obtain ⟨la,ca,sa,oa,ia⟩ := emit_shape hi
  obtain ⟨lb,cb,sb,ob,ib⟩ := emit_shape hj
  change A.1.length ≤ 1 at la
  change B.1.length ≤ 1 at lb
  change bcount A.1 = 0 at ca
  change bcount B.1 = 0 at cb
  change A.2 < k+A.1.length at ia
  change B.2 < k+A.1.length+B.1.length at ib
  have sAB : safe k (A.1 ++ B.1) := safe_append sa sb
  have sT : safe (k+(A.1 ++ B.1).length) [T] := by
    apply (safe_single _ _).2
    intro w hw
    change w ∈ [A.2,B.2] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_append] at *
    rcases hw with rfl | rfl <;> omega
  have bT : bcount [T] = 1 := rfl
  have oT : admitted T := ⟨Nat.le_refl 2, opcode_ok b⟩
  change bcount ((A.1++B.1)++[T]) = 1 ∧ ((A.1++B.1)++[T]).length ≤ 3*1 ∧
    safe k ((A.1++B.1)++[T]) ∧ (∀ g ∈ (A.1++B.1)++[T], admitted g) ∧
      validLit (k+((A.1++B.1)++[T]).length) (some (k+A.1.length+B.1.length),q)
  refine ⟨by simp only [bcount_append, ca,cb,bT,Nat.zero_add], ?_,
    safe_append sAB sT, ?_, ?_⟩
  · simp only [List.length_append,List.length_singleton]
    omega
  · intro g hg
    simp only [List.mem_append,List.mem_singleton] at hg
    rcases hg with (h|h) | rfl
    · exact oa _ h
    · exact ob _ h
    · exact oT
  · intro w hw
    simp only [Option.some.injEq] at hw
    simp only [List.length_append,List.length_singleton]
    omega

set_option maxHeartbeats 1000000 in
lemma lower_value (k : ℕ) (f : ℕ → Lit) (P : Plan) (hv : ∀ i ∈ deps P, validLit k (f i))
    (W : List Bool) (hW : W.length=k) :
    let R := lower k f P
    litValue (run R.1 W) R.2 = planValue (fun i => litValue W (f i)) P := by
  rcases P with c | (⟨i,q⟩ | ⟨b,i,j,q⟩)
  · rfl
  · exact sign_value _ _ _
  let A := emit k (f i)
  let B := emit (k+A.1.length) (f j)
  let T : Gate := ⟨opcode b,[A.2,B.2]⟩
  let W₁ := run A.1 W
  let W₂ := run B.1 W₁
  have l₁ : W₁.length = k+A.1.length := by simp [W₁,run_length,hW]
  have l₂ : W₂.length = k+A.1.length+B.1.length := by simp [W₂,run_length,l₁]
  have ev₁ : readWire W₁ A.2 = litValue W (f i) := emit_value W hW
  have ev₂ : readWire W₂ B.2 = litValue W₁ (f j) := emit_value W₁ l₁
  have ha : A.2 < W₁.length := by
    rw [l₁]
    exact (emit_shape (hv i (by simp [deps]))).2.2.2.2
  have ha' : readWire W₂ A.2 = readWire W₁ A.2 := run_preserve _ _ _ ha
  have hj : litValue W₁ (f j) = litValue W (f j) :=
    lit_preserve _ _ _ (by rw [hW]; exact hv j (by simp [deps]))
  change litValue (run ((A.1++B.1)++[T]) W) (some (k+A.1.length+B.1.length),q) = _
  rw [run_snoc,run_append]
  change Bool.xor (readWire (step W₂ T) (k+A.1.length+B.1.length)) q = _
  rw [← l₂, step, read_snoc_at]
  simp [T,planValue,ha',ev₁,ev₂,hj]

def input {n p : ℕ} (x : Fin n → Bool) (y : Fin p → Bool) :=
  List.ofFn x ++ List.ofFn y

lemma input_len {n p : ℕ} (x : Fin n → Bool) (y : Fin p → Bool) : (input x y).length=n+p := by
  simp [input]

lemma input_left {n p : ℕ} (x : Fin n → Bool) (y : Fin p → Bool) {i : ℕ} (hi : i<n) :
    readWire (input x y) i = x ⟨i,hi⟩ := by
  unfold input readWire
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma input_right {n p : ℕ} (x : Fin n → Bool) (y : Fin p → Bool) (j : Fin p) :
    readWire (input x y) (n+j.val) = y j := by
  unfold input readWire
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.length_ofFn, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp

set_option maxHeartbeats 1000000 in
lemma select_inputs (n p : ℕ) (S : Finset ℕ) :
    ∃ (t : ℕ) (feat : Fin t ↪ Fin p) (f : ℕ → Lit),
      t ≤ S.card ∧ ∀ i ∈ S, validLit (n+t) (f i) ∧
        ∀ (x : Fin n → Bool) (y : Fin p → Bool),
          litValue (input x (fun j : Fin t => y (feat j))) (f i) = readWire (input x y) i := by
  classical
  let F := (Finset.univ : Finset (Fin p)).filter (fun j => n+j.val ∈ S)
  let e : Fin F.card ≃o ↥F := F.orderIsoOfFin rfl
  let feat : Fin F.card ↪ Fin p := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let lift : Fin p ↪ ℕ := ⟨fun j => n+j.val, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
  have ht : F.card ≤ S.card := by
    have hh : F.map lift ⊆ S := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      exact (Finset.mem_filter.mp hj).2
    simpa using Finset.card_le_card hh
  have H (i : ℕ) : ∃ l : Lit, i ∈ S → validLit (n+F.card) l ∧
      ∀ (x : Fin n → Bool) (y : Fin p → Bool),
        litValue (input x (fun j => y (feat j))) l = readWire (input x y) i := by
    by_cases hi : i∈S
    · by_cases hn : i<n
      · refine ⟨(some i,false), fun _ => ⟨?_,?_⟩⟩
        · intro j hj
          change (some i : Option ℕ) = some j at hj
          simp only [Option.some.injEq] at hj
          omega
        · intro x y
          simp [litValue,input_left x _ hn]
      by_cases hnp : i<n+p
      · let j : Fin p := ⟨i-n, by omega⟩
        have hni : n+j.val=i := by dsimp [j]; omega
        have hj : j∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hni] using hi⟩
        let z := e.symm ⟨j,hj⟩
        have hfeat : feat z=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
        refine ⟨(some (n+z.val),false), fun _ => ⟨?_,?_⟩⟩
        · intro r hr
          change some (n+z.val)=some r at hr
          have := z.isLt
          simp only [Option.some.injEq] at hr
          omega
        · intro x y
          change Bool.xor (readWire (input x (fun w => y (feat w))) (n+z.val)) false =
            readWire (input x y) i
          rw [input_right, ← hni, input_right, hfeat]
          cases y j <;> rfl
      · refine ⟨constLit false, fun _ => ⟨const_valid _ _, ?_⟩⟩
        intro x y
        change false = (input x y).getD i false
        symm
        exact List.getD_eq_default _ _ (by rw [input_len]; omega)
    · exact ⟨constLit false, fun hik => (hi hik).elim⟩
  choose f hf using H
  exact ⟨F.card,feat,f,ht,hf⟩

-- A backward pass tracks demanded wires. One binary gate grows the demand by at most one.
set_option maxHeartbeats 2000000 in
lemma compile_list (n p : ℕ) (G : List Gate) (hLen : ∀ g ∈ G, g.inputs.length ≤ 2)
    (S : Finset ℕ) :
    ∃ (t : ℕ) (feat : Fin t ↪ Fin p) (D : List Gate) (f : ℕ → Lit),
      bcount D ≤ bcount G ∧ t ≤ bcount D + S.card ∧
      D.length ≤ 3*bcount D ∧ safe (n+t) D ∧
      (∀ g ∈ D, admitted g) ∧ (∀ j ∈ S, validLit (n+t+D.length) (f j)) ∧
      ∀ (x : Fin n → Bool) (y : Fin p → Bool) (j : ℕ), j ∈ S →
        litValue (run D (input x (fun i : Fin t => y (feat i)))) (f j) =
          readWire (run G (input x y)) j := by
  classical
  induction G using List.reverseRecOn generalizing S with
  | nil =>
    obtain ⟨t,feat,f,hT,hf⟩ := select_inputs n p S
    refine ⟨t,feat,[],f,le_rfl,by simpa [bcount] using hT,by simp,by simp [safe],
      by simp,?_,?_⟩
    · intro j hj
      simpa using (hf j hj).1
    · intro x y j hj
      exact (hf j hj).2 x y
  | append_singleton G g ih =>
    have hG : ∀ i ∈ G, i.inputs.length ≤ 2 :=
      fun i hi => hLen i (List.mem_append_left _ hi)
    have hg : g.inputs.length ≤ 2 := hLen g (by simp)
    let last := n+p+G.length
    have old_len (x : Fin n → Bool) (y : Fin p → Bool) :
        (run G (input x y)).length = last := by rw [run_length,input_len]
    by_cases hlast : last ∈ S
    · let P := normalize g
      let Store := S.erase last ∪ deps P
      have hStore : Store.card ≤ S.card+planCount P := by
        have hun := Finset.card_union_le (S.erase last) (deps P)
        have hd := deps_card P
        have he := Finset.card_erase_of_mem hlast
        have hp := Finset.card_pos.mpr ⟨last,hlast⟩
        change (S.erase last ∪ deps P).card ≤ _
        omega
      obtain ⟨t,feat,D,f,dc,dt,dl,ds,do_,dv,dx⟩ := ih hG Store
      let k := n+t+D.length
      let R := lower k f P
      have depmem (i : ℕ) (hi : i∈deps P) : i ∈ Store := Finset.mem_union_right _ hi
      have keepmem (i : ℕ) (hi : i∈S) (hne : i≠last) : i ∈ Store :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hi⟩)
      have hdep (i : ℕ) (hi : i∈deps P) : validLit k (f i) := dv _ (depmem i hi)
      obtain ⟨rc,rl,rs,ro,rv⟩ := lower_shape k f P hdep
      change bcount R.1 = planCount P at rc
      change R.1.length ≤ 3 * planCount P at rl
      change validLit (k+R.1.length) R.2 at rv
      have gc : planCount P ≤ bcount [g] := normalize_count g hg
      let ff (j : ℕ) := if j=last then R.2 else f j
      refine ⟨t,feat,D++R.1,ff,?_,?_,?_,safe_append ds rs,?_,?_,?_⟩
      · rw [bcount_append,bcount_append,rc]
        omega
      · rw [bcount_append,rc]
        omega
      · rw [List.length_append,bcount_append,rc]
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact do_ _ ha
        · exact ro _ ha
      · intro a ha
        by_cases ea : a=last
        · simp only [ff,if_pos ea,List.length_append]
          simpa only [k,Nat.add_assoc] using rv
        · simp only [ff,if_neg ea,List.length_append]
          exact lit_mono (dv a (keepmem a ha ea)) (by omega)
      · intro x y j hj
        let W := run G (input x y)
        let W' := run D (input x (fun i : Fin t => y (feat i)))
        have hW : W.length = last := old_len x y
        have hW' : W'.length = k := by simp [W',k,run_length,input_len]
        have hcomp : litValue (run R.1 W') R.2 = g.op.eval (g.inputs.map (readWire W)) := by
          calc
            _ = planValue (fun i => litValue W' (f i)) P := lower_value k f P hdep W' hW'
            _ = planValue (readWire W) P :=
              plan_congr P _ _ (fun i hi => dx x y i (depmem i hi))
            _ = _ := normalize_value g hg _
        rw [run_append,run_snoc]
        change litValue (run R.1 W') (ff j) = readWire (step W g) j
        by_cases jj : j=last
        · subst j
          simp only [ff,if_pos rfl,step]
          rw [← hW, read_snoc_at]
          exact hcomp
        · simp only [ff,if_neg jj,step]
          rw [read_snoc_other _ _ (by rw [hW]; exact jj)]
          rw [lit_preserve _ _ _ (by rw [hW']; exact dv j (keepmem j hj jj))]
          exact dx x y j (keepmem j hj jj)
    · obtain ⟨t,feat,D,f,dc,dt,dl,ds,do_,dv,dx⟩ := ih hG S
      refine ⟨t,feat,D,f,?_,dt,dl,ds,do_,dv,?_⟩
      · rw [bcount_append]
        omega
      · intro x y j hj
        have hne : j ≠ last := fun eq => hlast (eq ▸ hj)
        rw [run_snoc,step,read_snoc_other _ _ (by rw [old_len x y]; exact hne)]
        exact dx x y j hj

set_option maxHeartbeats 1000000 in
lemma compile_circuit (n p : ℕ) (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ (t : ℕ) (feat : Fin t ↪ Fin p) (D : Circuit),
      bcount D.gates ≤ bcount C.gates ∧ t ≤ bcount D.gates+1 ∧
      D.size ≤ 3*bcount D.gates+1 ∧ D.output < n+t+D.size ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+t) D ∧
      (∀ g ∈ D.gates, admitted g) ∧ ∀ (x : Fin n → Bool) (y : Fin p → Bool),
        C.eval (input x y) = D.eval (input x (fun i : Fin t => y (feat i))) := by
  obtain ⟨t,feat,G,f,hc,ht,hg,hs,ho,hv,he⟩ := compile_list n p C.gates hC {C.output}
  let k := n+t+G.length
  let l := f C.output
  let E := emit k l
  have valid : validLit k l := hv _ (Finset.mem_singleton_self _)
  obtain ⟨elen,ec,es,eo,ev⟩ := emit_shape valid
  change E.1.length ≤ 1 at elen
  change bcount E.1 = 0 at ec
  change E.2 < k+E.1.length at ev
  let D : Circuit := ⟨G++E.1,E.2⟩
  have count : bcount D.gates = bcount G := by
    change bcount (G++E.1) = _
    rw [bcount_append,ec,Nat.add_zero]
  refine ⟨t,feat,D,by rwa [count],by simpa only [count,Finset.card_singleton] using ht,?_,?_,
    safe_append hs es,?_,?_⟩
  · rw [count]
    change (G++E.1).length ≤ _
    rw [List.length_append]
    omega
  · change E.2 < n+t+(G++E.1).length
    simpa only [k,List.length_append,Nat.add_assoc] using ev
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ho _ ha
    · exact eo _ ha
  · intro x y
    let W := run G (input x (fun i : Fin t => y (feat i)))
    have hw : W.length=k := by simp [W,k,run_length,input_len]
    have hR := he x y C.output (Finset.mem_singleton_self _)
    change readWire (run C.gates (input x y)) C.output =
      readWire (run (G++E.1) (input x (fun i : Fin t => y (feat i)))) E.2
    rw [run_append]
    exact hR.symm.trans (emit_value (l := l) W hw).symm

end PEqualNP.Outside.L_lib_740_aux

theorem PEqualNP.Outside.L_lib_740 :
    ∀ (n p : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
  let b := C.gates.countP (fun g => g.inputs.length == 2)
  ∃ (t : ℕ) (feat : Fin t ↪ Fin p) (D : PEqualNP.CircuitLowerBounds.Circuit),
    let a := D.gates.countP (fun g => g.inputs.length == 2)
    a ≤ b ∧ t ≤ a+1 ∧ D.size ≤ 3*a+1 ∧ D.output < n+t+D.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+t) D ∧
    (∀ g ∈ D.gates, g.inputs.length ≤ 2 ∧
      (g.op = .and ∨ g.op = .or ∨ g.op = .not ∨ g.op = .mod 2)) ∧
    ∀ (x : Fin n → Bool) (y : Fin p → Bool),
      C.eval (List.ofFn x ++ List.ofFn y) =
        D.eval (List.ofFn x ++ List.ofFn (fun i : Fin t => y (feat i))) := by
  intro n p C h
  dsimp only
  simpa only [PEqualNP.Outside.L_lib_740_aux.bcount, PEqualNP.Outside.L_lib_740_aux.input,
    PEqualNP.Outside.L_lib_740_aux.admitted] using
    PEqualNP.Outside.L_lib_740_aux.compile_circuit n p C h
