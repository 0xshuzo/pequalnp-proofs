import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681
namespace GridCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩

theorem good_append {n} {a b : List Gate} (ha : Good n a) (hb : Good (n+a.length) b) : Good n (a++b) := by
  intro j hj
  by_cases h : j<a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have hy : j-a.length < b.length := by simp at hj; omega
    have h1 := hb (j-a.length) hy
    rw [show n+a.length+(j-a.length)=n+j by omega] at h1
    simpa only [List.getElem_append_right (by omega : a.length≤j)] using h1

def name {n m} (f : Fin n → Fin m) (base i : ℕ) :=
  if hi : i<n then (f ⟨i,hi⟩).val else base+(i-n)
def renameG {n m} (f : Fin n → Fin m) (base : ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (name f base)⟩
theorem name_lt {n m} (f : Fin n → Fin m) {base j i : ℕ} (hb : m≤base) (hi : i<n+j) :
    name f base i < base+j := by
  unfold name
  split
  next h => have := (f ⟨i,h⟩).isLt; omega
  next => omega

theorem good_rename {n m base gs} (f : Fin n → Fin m) (hb : m≤base) (h : Good n gs) :
    Good base (gs.map (renameG f base)) := by
  intro j hj
  have hj' : j<gs.length := by simpa using hj
  simp only [List.getElem_map,renameG,List.length_map]
  obtain ⟨ho,hl,hi⟩ := h j hj'
  refine ⟨ho,hl,?_⟩
  intro k hk
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
  exact name_lt f hb (hi i hi')

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem old (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k<w.length) : (run gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD k false = _
    rw [ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hk

theorem lookup {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m ≤ W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (z : List Bool) (i : Nat) :
    (W++z).getD (name f W.length i) false = (List.ofFn x++z).getD i false := by
  unfold name
  split
  next hi =>
    rw [List.getD_append _ _ _ _ (by have := (f ⟨i,hi⟩).isLt; omega),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD,hi] using ag ⟨i,hi⟩
  next hi =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : W.length ≤ W.length+(i-n)),
      List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ i),List.length_ofFn,Nat.add_sub_cancel_left]

theorem sim {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (gs : List Gate) (z : List Bool) :
    ∃ endBits, run gs (List.ofFn x ++ z) = List.ofFn x ++ endBits ∧
      run (gs.map (renameG f W.length)) (W++z) = W++endBits := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ z).getD i false)
    obtain ⟨t,h1,h2⟩ := ih (z++[bit])
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (W++z) (renameG f W.length g) = W++(z++[bit]) := by
        simp only [step,renameG,List.map_map,Function.comp_def,lookup f W hw x ag,List.append_assoc,bit]
      change run _ (step (W++z) (renameG f W.length g)) = _
      rw [hstep];exact h2

theorem copy_val {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (C : Circuit) :
    (run (C.gates.map (renameG f W.length)) W).getD (name f W.length C.output) false = circuitFun n C x := by
  obtain ⟨z,h1,h2⟩ := sim f W hw x ag C.gates []
  simp only [List.append_nil] at h1 h2
  change _ = (run C.gates (List.ofFn x)).getD C.output false
  rw [h1,h2,lookup _ _ hw x ag]

def Gadget {n} (f : (Fin n → Bool) → Bool) (k : ℕ) := ∃ C : Circuit, IsAO2 n C ∧
  C.output < n + C.gates.length ∧ C.size = k ∧ circuitFun n C = f

theorem output_valid {n} (C : Circuit) (yes : ∃ x, circuitFun n C x = true) :
    C.output<n+C.gates.length := by
  by_contra! h
  obtain ⟨x,hx⟩ := yes
  change (run C.gates (List.ofFn x)).getD C.output false = true at hx
  rw [List.getD_eq_default _ _ (by simpa [len] using h)] at hx;contradiction

theorem relabel {n m} (C : Circuit) (ok : IsAO2 n C) (valid : C.output<n+C.gates.length)
    (f : Fin n → Fin m) :
    Gadget (fun x => circuitFun n C (x ∘ f)) C.size := by
  let D : Circuit := ⟨C.gates.map (renameG f m),name f m C.output⟩
  refine ⟨D,(good_iff m D).mp (good_rename f le_rfl ((good_iff n C).mpr ok)),?_,?_,?_⟩
  · simpa only [D,List.length_map] using name_lt f le_rfl valid
  · simp [Circuit.size,D]
  · funext x
    have h := copy_val f (List.ofFn x) (by simp) (x ∘ f) (fun i => by simp [List.getD]) C
    change (run (C.gates.map (renameG f m)) (List.ofFn x)).getD (name f m C.output) false = _
    simpa only [List.length_ofFn] using h

def op (b : Bool) : GateOp := if b then .and else .or
def bop (b p q : Bool) : Bool := if b then p && q else p || q

theorem last_ok (base i j) (b : Bool) (hi : i<base) (hj : j<base) :
    Good base [⟨op b,[i,j]⟩] := by
  intro k hk
  have eq : k=0 := by simp at hk;omega
  subst k; cases b <;> simp [op,hi,hj]

theorem last_eval (g : Gate) (W : List Bool) : (run [g] W).getD W.length false =
    g.op.eval (g.inputs.map fun i => W.getD i false) := by simp [run,step,List.getD]

theorem append_run (a b : List Gate) (w : List Bool) : run (a++b) w = run b (run a w) := List.foldl_append

def merged {n : ℕ} (u v : Fin n) (x : Fin n → Bool) (i : Fin n) : Bool :=
  if i=u then x u || x v else x i

theorem one_or {n : ℕ} (C : Circuit) (h : Monotone2 C) (u v : Fin n) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=C.size+1 ∧
      ∀ x, circuitFun n D x = circuitFun n C (merged u v x) := by
  let f (i : Fin n) : Fin (n+1) := if i=u then Fin.last n else i.castSucc
  let g : Gate := ⟨.or,[u.val,v.val]⟩
  let D : Circuit := ⟨[g]++C.gates.map (renameG f (n+1)),name f (n+1) C.output⟩
  refine ⟨D,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · have e := List.mem_singleton.mp hj
      subst j
      exact ⟨Or.inr rfl,by simp [g]⟩
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact ⟨(h k hk).1,by simpa [renameG] using (h k hk).2⟩
  · simp [D,Circuit.size,Nat.add_comm]
  · intro x
    let W := run [g] (List.ofFn x)
    have wl : W.length=n+1 := by simp [W,len]
    have atlast : W.getD n false = (x u || x v) := by
      simpa [W,g,GateOp.eval,List.getD] using (last_eval g (List.ofFn x))
    have val (i : Fin n) : W.getD (f i).val false=merged u v x i := by
      by_cases ih : i=u
      · simpa [f,merged,ih] using atlast
      · change (run [g] (List.ofFn x)).getD (f i).val false=_
        simp only [f,ih,↓reduceIte,Fin.val_castSucc,merged]
        rw [old _ _ _ (by simp)]
        simp [List.getD]
    have eq := copy_val f W (by omega) (merged u v x) val C
    change (run ([g]++C.gates.map (renameG f (n+1))) (List.ofFn x)).getD (name f (n+1) C.output) false=_
    rw [append_run]
    change (run (C.gates.map (renameG f (n+1))) W).getD (name f (n+1) C.output) false=_
    simpa only [wl] using eq
end GridCircuit
end PEqualNP.Outside.L_meta_17681
namespace Twin17679
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_17681.GridCircuit (merged one_or)
abbrev Board (n m : Nat) := Finset (Fin n × Fin m)
abbrev L {n m : Nat} (a : Fin n) : Fin (n+m) := Fin.castAdd m a
abbrev R {n m : Nat} (j : Fin m) : Fin (n+m) := Fin.natAdd n j
def flags {n m} (E : Board n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (L e.1)=true ∧ x (R e.2)=true)
def inc {n m} (v : Fin (n+m)) (e : Fin n × Fin m) := L e.1=v ∨ R e.2=v
instance decInc {n m} (v : Fin (n+m)) (e : Fin n × Fin m) : Decidable (inc v e) :=
  inferInstanceAs (Decidable (L e.1=v ∨ R e.2=v))
abbrev off {n m} (E : Board n m) (v : Fin (n+m)) := E.filter (fun e => ¬inc v e)
abbrev star {n m} (E : Board n m) (v : Fin (n+m)) := E.filter (inc v)
def privateAt {n m} (E : Board n m) (p : Fin n) (j : Fin m) :=
  (p,j)∈E ∧ ∀ e∈E, e.2=j → e.1=p
def freshAt {n m} (E : Board n m) (j : Fin m) := ∀ e∈E, e.2≠j
theorem separate {n m} (p : Fin n) (j : Fin m) : L p ≠ R j := by
  intro eq
  have e := congrArg Fin.val eq
  change p.val=n+j.val at e
  omega
theorem injR {n m} : Function.Injective (@R n m) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  change n+i.val=n+j.val at e
  omega
theorem donor {n m} (E : Board n m) (p : Fin n) (j u : Fin m) (hj : privateAt E p j)
    (fu : freshAt E u) (x : Fin (n+m) → Bool) :
    flags E (merged (R j) (R u) x) = flags (insert (p,u) E) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [flags,decide_eq_true_eq]
  have readL (i : Fin n) : merged (R j) (R u) x (L i) = x (L i) := by
    simp [merged,separate]
  constructor
  · rintro ⟨e,he,ha,hb⟩
    rw [readL] at ha
    by_cases q : e.2 = j
    · have h := hj.2 e he q
      have arms (a b : Bool) : (a || b)=true → a=true ∨ b=true := by
        cases a <;> cases b <;> decide
      have hp : x (R j)=true ∨ x (R u)=true := by
        apply arms
        simpa [merged,q] using hb
      rcases hp with pos|pos
      · exact ⟨e,Finset.mem_insert_of_mem he,ha,by simpa [q] using pos⟩
      · exact ⟨(p,u),Finset.mem_insert_self _ _,by simpa [h] using ha,pos⟩
    · have ne : R (n:=n) e.2 ≠ R j := fun h => q (injR h)
      exact ⟨e,Finset.mem_insert_of_mem he,ha,by simpa [merged,ne] using hb⟩
  · rintro ⟨e,he,ha,hb⟩
    rcases Finset.mem_insert.mp he with eq|he
    · subst e
      exact ⟨(p,j),hj.1,by simpa [readL] using ha,by simp [merged,hb]⟩
    · refine ⟨e,he,by simpa [readL] using ha,?_⟩
      by_cases eq : e.2=j
      · rw [eq] at hb ⊢
        simp [merged,hb]
      · have ne : R (n:=n) e.2 ≠ R j := fun h => eq (injR h)
        simpa [merged,ne] using hb

theorem regrow {n m} (E : Board n m) (p : Fin n) (j u : Fin m) (hj : privateAt E p j)
    (fu : freshAt E u) (C : Circuit) (mono : Monotone2 C)
    (hc : circuitFun (n+m) C = flags E) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=C.size+1 ∧
      circuitFun (n+m) D=flags (insert (p,u) E) := by
  obtain ⟨D,dm,sz,ev⟩ := one_or C mono (R (n:=n) j) (R (n:=n) u)
  refine ⟨D,dm,sz,funext fun x => ?_⟩
  exact (ev x).trans ((congrFun hc _).trans (donor E p j u hj fu x))
end Twin17679
namespace Twin17679

abbrev NoSquare {n m} (E : Board n m) := ∀ a b : Fin n, ∀ j k : Fin m, a≠b → j≠k →
  ¬ ((a,j)∈E ∧ (a,k)∈E ∧ (b,j)∈E ∧ (b,k)∈E)
abbrev High {n m} (E : Board n m) := ∀ v w : Fin (n+m), v≠w → (star E v).card=1 →
  (∃ e∈E, inc v e ∧ inc w e) → 3≤(star E w).card
abbrev Remnant {n m} (E : Board n m) := ∀ v : Fin (n+m), (off E v).Nonempty

theorem noFreshEdge {n m} (E : Board n m) (u : Fin m) (fu : freshAt E u) {e}
    (he : e∈E) : ¬inc (R u) e :=
  fun h => h.elim (separate e.1 u) (fun eq => fu e he (injR eq))

theorem geometry {n m} (E : Board n m) (p : Fin n) (j k u : Fin m) (jk : j≠k)
    (hj : privateAt E p j) (hk : privateAt E p k) (fu : freshAt E u)
    (deg : 3≤(star E (L p)).card)
    (lin : NoSquare (insert (p,u) E)) (high : High (insert (p,u) E))
    (re : Remnant (insert (p,u) E)) :
    NoSquare E ∧ (∃ v, (star E v).card=1) ∧ High E ∧ Remnant E := by
  classical
  have sub {e} (h : e∈E) : e∈insert (p,u) E := Finset.mem_insert_of_mem h
  have away (v : Fin (n+m)) (h : ¬inc v (p,u)) :
      star (insert (p,u) E) v=star E v := by simp [star,Finset.filter_insert,h]
  refine ⟨fun a b x y ab xy h => lin a b x y ab xy ⟨sub h.1,sub h.2.1,sub h.2.2.1,sub h.2.2.2⟩,?_,?_,?_⟩
  · refine ⟨R j,Finset.card_eq_one.mpr ⟨(p,j),?_⟩⟩
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨he,h⟩
      rcases h with a|b
      · exact (separate e.1 j a).elim
      · have bj := injR b
        exact Prod.ext (hj.2 e he bj) bj
    · rintro rfl
      exact ⟨hj.1,Or.inr rfl⟩
  · intro v w vw leaf common
    obtain ⟨e,he,ve,we⟩ := common
    by_cases h : L (m:=m) p=w
    · simpa only [←h] using deg
    have nw : ¬inc w (p,u) := fun z => z.elim h (fun eq => noFreshEdge E u fu he (by rwa [eq]))
    have nv : ¬inc v (p,u) := by
      rintro (a|b)
      · have impossible : (3 : Nat) ≤ 1 := calc
          3 ≤ (star E (L p)).card := deg
          _ = (star E v).card := congrArg (fun z => (star E z).card) a
          _ = 1 := leaf
        exact (by decide : ¬ (3 : Nat) ≤ 1) impossible
      · exact noFreshEdge E u fu he (by rwa [b])
    rw [←away w nw]
    exact high v w vw (by rwa [away v nv]) ⟨e,sub he,ve,we⟩
  · intro v
    by_cases atHub : L (m:=m) p=v
    · have h : inc v (p,u) := Or.inl atHub
      simpa [off,Finset.filter_insert,h] using re v
    · obtain ⟨z,hz,neq⟩ : ∃ z : Fin m, privateAt E p z ∧ R z ≠ v := by
        by_cases eqv : R (n:=n) j=v
        · exact ⟨k,hk,fun h => jk (injR (eqv.trans h.symm))⟩
        · exact ⟨j,hj,eqv⟩
      exact ⟨(p,z),Finset.mem_filter.mpr ⟨hz.1,fun h => h.elim atHub neq⟩⟩
end Twin17679
