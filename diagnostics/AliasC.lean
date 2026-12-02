import PEqualNP.Defs

namespace P2631

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_inp (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (W gs x).getD i false = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih =>
    rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_len]; omega)]; exact ih

theorem W_oob (gs : List Gate) (x : List Bool) (i : ℕ) (hi : x.length + gs.length ≤ i) :
    (W gs x).getD i false = false := by
  apply List.getD_eq_default; rw [W_len]; exact hi

theorem W_spec (gs : List Gate) (x : List Bool) : ∀ (k : ℕ) (g : Gate), gs[k]? = some g →
    (W gs x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i =>
        if i < x.length + k then (W gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro k g h; simp at h
  | append_singleton gs a ih =>
    intro k g h
    rw [W_snoc]
    rcases Nat.lt_or_ge k gs.length with hk | hk
    · rw [List.getElem?_append_left hk] at h
      rw [List.getD_append _ _ _ _ (by rw [W_len]; omega), ih k g h]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < x.length + k
      · simp only [hi, if_true]
        rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
      · simp only [hi, if_false]
    · rcases Nat.lt_or_ge k (gs.length + 1) with hk1 | hk1
      · have hk2 : k = gs.length := by omega
        subst hk2
        have hag : a = g := by simpa using h
        subst hag
        rw [List.getD_append_right _ _ _ _ (by rw [W_len]), W_len]
        simp only [Nat.sub_self, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < x.length + gs.length
        · simp only [hi, if_true]
          rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
        · simp only [hi, if_false]
          exact W_oob gs x i (by omega)
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

def eff (g : Gate) : List ℕ :=
  g.inputs.take (bif g.op.eval [false] then 1 else 2)

theorem gv0 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnor : g.op ≠ GateOp.or) (q : ℕ) (hq : q ∈ eff g) :
    (g.op = GateOp.and ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = true → ρ q = true) ∨
    (g.op = GateOp.not ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = !ρ q) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    refine Or.inl ⟨rfl, ?_⟩
    intro ρ he
    have hq' : q ∈ inputs := List.mem_of_mem_take hq
    simp only [GateOp.eval] at he
    exact List.all_eq_true.mp he (ρ q) (List.mem_map.mpr ⟨q, hq', rfl⟩)
  | or => exact absurd rfl hnor
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inr ⟨rfl, fun ρ => by simp [GateOp.eval]⟩
  | mod m => simp at hop
  | maj => simp at hop



theorem congr_eff (g : Gate) (fan : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length≤2) (s t : ℕ → Bool) (h : ∀ i ∈ eff g, s i=t i) :
    g.op.eval (g.inputs.map s)=g.op.eval (g.inputs.map t) := by
  rcases fan with op|op|op
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · change g.op=.not at op
    cases gs : g.inputs with
    | nil => simp
    | cons a as =>
      have aa := h a (by simp [eff,op,GateOp.eval,gs])
      simp [op,gs,GateOp.eval,aa]

theorem critical {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) (out : C.output≠v.val)
    (x y : Fin n → Bool) (agree : ∀ w, w≠v → x w=y w) (diff : circuitFun n C x≠circuitFun n C y) :
    ∃ i g, C.gates[i]? = some g ∧ v.val∈eff g ∧
      (C.wires (List.ofFn x)).getD (n+i) false ≠ (C.wires (List.ofFn y)).getD (n+i) false := by
  classical
  by_contra! h
  let wx := W C.gates (List.ofFn x)
  let wy := W C.gates (List.ofFn y)
  have stable (j : ℕ) : j≠v.val → wx.getD j false=wy.getD j false := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro jv
      by_cases jn : j<n
      · unfold wx wy
        rw [W_inp C.gates (List.ofFn x) j (by simpa using jn), W_inp C.gates (List.ofFn y) j (by simpa using jn)]
        rw [ofFn_getD x j jn,ofFn_getD y j jn]
        exact agree ⟨j,jn⟩ (fun e => jv (congrArg Fin.val e))
      by_cases last : n+C.gates.length≤j
      · exact (W_oob C.gates (List.ofFn x) j (by simpa)).trans (W_oob C.gates (List.ofFn y) j (by simpa)).symm
      let i := j-n
      have ie : n+i=j := by dsimp [i];omega
      have il : i<C.gates.length := by omega
      let g := C.gates[i]
      have atI : C.gates[i]? = some g := List.getElem?_eq_getElem il
      by_cases read : v.val∈eff g
      · rw [←ie]
        exact h i g atI read
      have gx := W_spec C.gates (List.ofFn x) i g atI
      have gy := W_spec C.gates (List.ofFn y) i g atI
      simp only [List.length_ofFn,ie] at gx gy
      change (W C.gates (List.ofFn x)).getD j false = (W C.gates (List.ofFn y)).getD j false
      rw [gx,gy]
      apply congr_eff g (fan g (List.mem_of_getElem? atI)).1 (fan g (List.mem_of_getElem? atI)).2
      intro k hk
      by_cases lt : k<j
      · simp only [if_pos lt]
        exact ih k lt (fun eq => read (eq ▸ hk))
      · simp [lt]
  apply diff
  exact stable C.output out



end P2631

namespace Geometry7919

section Geometry
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def girthFive (G : SimpleGraph (Fin n)) := ∀ u (p : G.Walk u u), p.IsCycle → 5 ≤ p.length

lemma triangle (h : girthFive G) {u v w : Fin n} (uv : G.Adj u v) (vw : G.Adj v w)
    (wu : G.Adj w u) : False := by
  let p := Walk.cons uv (Walk.cons vw (Walk.cons wu Walk.nil))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have a := uv.ne
    have b := vw.ne
    have c := wu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  have bound := h u p hp
  simp [p] at bound

lemma square (h : girthFive G) {u a w b : Fin n} (ua : G.Adj u a) (aw : G.Adj a w)
    (wb : G.Adj w b) (bu : G.Adj b u) (uw : u ≠ w) (ab : a ≠ b) : False := by
  let p := Walk.cons ua (Walk.cons aw (Walk.cons wb (Walk.cons bu Walk.nil)))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have h1 := ua.ne
    have h2 := aw.ne
    have h3 := wb.ne
    have h4 := bu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,h1,h2,h3,h4,uw,ab,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm uw,Ne.symm ab]
  have bound := h u p hp
  simp [p] at bound

end Geometry
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def excluded (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v p : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter fun z => z=p ∨ G.Adj p z

theorem excluded_card {v p : Fin n} (wide : girthFive G) (vp : v≠p) :
    (excluded G v p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  obtain ⟨vs,bs⟩ := Finset.mem_filter.mp hs
  obtain ⟨vt,bt⟩ := Finset.mem_filter.mp ht
  have vs := (G.mem_neighborFinset v s).mp vs
  have vt := (G.mem_neighborFinset v t).mp vt
  by_contra ne
  rcases bs with rfl|ps <;> rcases bt with rfl|pt
  · exact ne rfl
  · exact triangle wide vs pt vt.symm
  · exact triangle wide vt ps vs.symm
  · exact square wide vs ps.symm pt vt.symm vp ne

theorem third_private {v p q : Fin n} (wide : girthFive G) (degree : (G.neighborSet v).ncard=3)
    (vp : v≠p) (vq : v≠q) :
    ∃ t, G.Adj v t ∧ t≠p ∧ ¬G.Adj p t ∧ t≠q ∧ ¬G.Adj q t := by
  classical
  have size : (G.neighborFinset v).card=3 := by
    change G.degree v=3
    rw [←G.ncard_neighborSet]
    exact degree
  have a := excluded_card wide vp
  have b := excluded_card wide vq
  have union := Finset.card_union_le (excluded G v p) (excluded G v q)
  have bad : ¬G.neighborFinset v ⊆ excluded G v p ∪ excluded G v q := by
    intro h
    have le := Finset.card_le_card h
    omega
  obtain ⟨t,ht,nt⟩ := Finset.not_subset.mp bad
  have pfree : t≠p ∧ ¬G.Adj p t := by
    by_contra! h
    exact nt (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,by tauto⟩))
  have qfree : t≠q ∧ ¬G.Adj q t := by
    by_contra! h
    exact nt (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,by tauto⟩))
  exact ⟨t,(G.mem_neighborFinset v t).mp ht,pfree.1,pfree.2,qfree.1,qfree.2⟩

open PEqualNP.MetaComplexity.NestedCover

theorem sensitivePattern (A : Finset (Fin n)) {v p q : Fin n} (wide : girthFive G)
    (degree : (G.neighborSet v).ncard=3) (iso : ∀ i j, G.Adj i j → i∉A)
    (po : p∉A) (qo : q∉A) (vp : v≠p) (vq : v≠q) (pq : p≠q) (a b : Bool)
    (legal : a=true → b=true → ¬G.Adj p q) :
    ∃ x : Fin n → Bool, x p=a ∧ x q=b ∧ x v=false ∧ graphFun G A x=false ∧
      graphFun G A (Function.update x v true)=true := by
  classical
  obtain ⟨t,vt,tp,pt,tq,qt⟩ := third_private wide degree vp vq
  let x : Fin n → Bool := fun i => decide (i=t ∨ (i=p ∧ a=true) ∨ (i=q ∧ b=true))
  have xp : x p=a := by cases a <;> simp [x,tp.symm,pq]
  have xq : x q=b := by cases b <;> simp [x,tq.symm,pq.symm]
  have xv : x v=false := by simp [x,vt.ne,vp,vq]
  have xon (i : Fin n) : x i=true ↔ i=t ∨ (i=p ∧ a=true) ∨ (i=q ∧ b=true) := by simp [x]
  have off : graphFun G A x=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have lifted : (∃ a∈A, x a=true) ∨ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true := by
      simpa only [graphFun,Bool.or_eq_true,decide_eq_true_eq] using (show graphFun G A x=true from yes)
    rcases lifted with ⟨i,hi,xi⟩|⟨i,j,ij,xi,xj⟩
    · rcases (xon i).mp xi with rfl|⟨rfl,_⟩|⟨rfl,_⟩
      · exact iso _ _ vt.symm hi
      · exact po hi
      · exact qo hi
    · rcases (xon i).mp xi with rfl|⟨rfl,ap⟩|⟨rfl,bq⟩ <;>
        rcases (xon j).mp xj with rfl|⟨rfl,ap'⟩|⟨rfl,bq'⟩
      · exact ij.ne rfl
      · exact pt ij.symm
      · exact qt ij.symm
      · exact pt ij
      · exact ij.ne rfl
      · exact legal ap bq' ij
      · exact qt ij
      · exact legal ap' bq ij.symm
      · exact ij.ne rfl
  refine ⟨x,xp,xq,xv,off,?_⟩
  simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨v,t,vt,by simp,by simpa [Function.update_of_ne vt.ne.symm] using (xon t).mpr (Or.inl rfl)⟩

theorem binaryShield (A : Finset (Fin n)) {v p q : Fin n} (wide : girthFive G)
    (degree : (G.neighborSet v).ncard=3) (iso : ∀ i j, G.Adj i j → i∉A)
    (po : p∉A) (qo : q∉A) (vp : v≠p) (vq : v≠q) (pq : p≠q)
    (W : Bool → Bool → Bool) (required : Bool)
    (shield : ∀ x, x v=false → graphFun G A x=false → graphFun G A (Function.update x v true)=true →
      W (x p) (x q) = required) :
    (∀ a b, W a b ≠ required → a=true ∧ b=true ∧ G.Adj p q) := by
  intro a b mismatch
  by_contra! h
  have legal : a=true → b=true → ¬G.Adj p q := by tauto
  obtain ⟨x,xp,xq,xv,off,on⟩ := sensitivePattern A wide degree iso po qo vp vq pq a b legal
  exact mismatch (by simpa [xp,xq] using shield x xv off on)

open PEqualNP.MetaComplexity.NestedCover
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631

def value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) := (W C.gates (List.ofFn x)).getD (n+i) false

def port {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i k : ℕ) :=
  if k<n+i then (W C.gates (List.ofFn x)).getD k false else false

lemma port_raw {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) (u : Fin n) :
    port C x i u.val=x u := by
  have lt : u.val<n+i := by have := u.isLt; omega
  unfold port
  rw [if_pos lt,W_inp C.gates (List.ofFn x) u.val (by simpa using u.isLt),ofFn_getD x u.val u.isLt]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631

private theorem up_lists (l : List Nat) (s t : Nat → Bool) (mono : ∀ k∈l, s k=true → t k=true) :
    ((l.map s).all id=true → (l.map t).all id=true) ∧
    ((l.map s).any id=true → (l.map t).any id=true) := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨a,b⟩ := ih (fun w hw => mono w (by simp [hw]))
    have c := mono k (by simp)
    simp only [List.map_cons,List.all_cons,List.any_cons,id_eq,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨fun h => ⟨c h.1,a h.2⟩,fun h => h.imp c b⟩

/-- If every inverter reads v, an increasing boundary edge must increase
at least one of the AND/OR raw readers of v. -/
theorem rise {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) (out : C.output≠v.val)
    (inverters : ∀ (i : ℕ) (g : Gate), C.gates[i]?=some g → g.op=.not → v.val∈eff g)
    (x : Fin n → Bool) (off : circuitFun n C x=false) (on : circuitFun n C (Function.update x v true)=true) :
    ∃ i g, C.gates[i]?=some g ∧ v.val∈eff g ∧ g.op≠.not ∧ value C x i=false ∧
      value C (Function.update x v true) i=true := by
  classical
  by_contra! no
  let y := Function.update x v true
  have stable (w : ℕ) : w≠v.val → (W C.gates (List.ofFn y)).getD w false=true →
       (W C.gates (List.ofFn x)).getD w false=true := by
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro wv pos
      by_cases raw : w<n
      · rw [W_inp _ _ _ (by simpa using raw),ofFn_getD y w raw] at pos
        rw [W_inp _ _ _ (by simpa using raw),ofFn_getD x w raw]
        simpa [y,Function.update_of_ne (show (⟨w,raw⟩ : Fin n)≠v by intro h;exact wv (congrArg Fin.val h))] using pos
      by_cases last : n+C.gates.length≤w
      · rw [W_oob _ _ _ (by simpa using last)] at pos
        contradiction
      let i := w-n
      have wi : n+i=w := by dsimp [i];omega
      have il : i<C.gates.length := by omega
      let g := C.gates[i]
      have atI : C.gates[i]?=some g := List.getElem?_eq_getElem il
      have q (z : Fin n → Bool) : (W C.gates (List.ofFn z)).getD w false = g.op.eval (g.inputs.map (port C z i)) := by
        have spec := W_spec C.gates (List.ofFn z) i g atI
        simp only [List.length_ofFn] at spec
        change (W C.gates (List.ofFn z)).getD (n+i) false = g.op.eval (g.inputs.map (port C z i)) at spec
        rw [wi] at spec
        exact spec
      by_cases neg : g.op=.not
      · have hv := inverters i g atI neg
        obtain ⟨op,_⟩|⟨_,rule⟩ := gv0 g (fan g (List.mem_of_getElem? atI)).1
            (by rw [neg];intro h;cases h) v.val hv
        · rw [neg] at op; contradiction
        · rw [q y,rule,port_raw] at pos
          simp [y] at pos
      by_cases hit : v.val∈eff g
      · by_contra! low
        have failed : value C x i=false := by simpa [value,wi] using low
        have deny := no i g atI hit neg failed
        have high : value C (Function.update x v true) i=true := by simpa [value,wi,y] using pos
        simp [high] at deny
      have ao : g.op=.and ∨ g.op=.or := by
        rcases (fan g (List.mem_of_getElem? atI)).1 with h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · contradiction
      have rawpins : eff g=g.inputs := by
        rcases ao with op|op <;> simp [eff,op,GateOp.eval,List.take_of_length_le (fan g (List.mem_of_getElem? atI)).2]
      have mono (k : ℕ) (hk : k∈g.inputs) : port C y i k=true → port C x i k=true := by
        by_cases small : k<n+i
        · simp only [port,if_pos small]
          exact ih k (by omega) (fun e => hit (by rw [rawpins,←e];exact hk))
        · simp [port,small]
      have m := up_lists g.inputs (port C y i) (port C x i) mono
      rw [q y] at pos
      rw [q x]
      rcases ao with op|op
      · rw [op,GateOp.eval] at pos ⊢;exact m.1 pos
      · rw [op,GateOp.eval] at pos ⊢;exact m.2 pos
  have final := stable C.output out on
  change circuitFun n C x=true at final
  rw [off] at final
  contradiction

/-- In particular, a two-input shield on the positive OR port can only
fire on the all-one pattern of an actual graph edge. -/
theorem one_inverter_or {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : Finset (Fin n)) (C : Circuit) (v p q : Fin n) (F : Bool → Bool → Bool)
    (wide : girthFive G) (degree : (G.neighborSet v).ncard=3)
    (iso : ∀ i j, G.Adj i j → i∉A) (po : p∉A) (qo : q∉A) (vp : v≠p) (vq : v≠q) (pq : p≠q)
    (fan : FanInTwo C) (out : C.output≠v.val) (eq : circuitFun n C=graphFun G A)
    (inverters : ∀ (i : ℕ) (g : Gate), C.gates[i]?=some g → g.op=.not → v.val∈eff g)
    (positive : ∀ (i : ℕ) (g : Gate), C.gates[i]?=some g → v.val∈eff g → g.op≠.not →
      ∀ x : Fin n → Bool, value C x i=(x v || F (x p) (x q))) :
    ∀ a b, F a b=true → a=true ∧ b=true ∧ G.Adj p q := by
  have key := binaryShield A wide degree iso po qo vp vq pq F false (by
    intro x xv off on
    obtain ⟨i,g,atI,pin,op,lo,_⟩ := rise C v fan out inverters x (by simpa only [eq] using off) (by simpa only [eq] using on)
    simpa [positive i g atI pin op,xv] using lo)
  intro a b high
  exact key a b (by simp [high])
end Geometry7919

namespace Alias7919
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631 Geometry7919
theorem m1892_getD_snoc (W : List Bool) (v : Bool) (i : ℕ) :
    (W ++ [v]).getD i false = if i = W.length then v else W.getD i false := by
  rcases lt_trichotomy i W.length with h | h | h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · subst h
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]


def jump (v z i : ℕ) := if i=v then z else i
def replaceRaw (v z : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (jump v z)⟩
def center (v b : ℕ) : Gate := ⟨.or,[v,b]⟩
def start (pre post : List Gate) (v b out : ℕ) : Circuit := ⟨pre++center v b::post,out⟩
def redirect (n : ℕ) (pre post : List Gate) (v b out : ℕ) : Circuit :=
  let z := n+pre.length
  ⟨pre++center v b::post.map (replaceRaw v z),jump v z out⟩

private theorem suffix (v z : ℕ) (post : List Gate) (old fresh : List Bool)
    (len : old.length=fresh.length) (vr : v<fresh.length) (zr : z<fresh.length)
    (agr : ∀ i,old.getD i false=fresh.getD (jump v z i) false) :
    ∀ i, (W post old).getD i false=(W (post.map (replaceRaw v z)) fresh).getD (jump v z i) false := by
  induction post generalizing old fresh with
  | nil => exact agr
  | cons g post ih =>
    let a := g.op.eval (g.inputs.map fun i => old.getD i false)
    have new : (replaceRaw v z g).op.eval ((replaceRaw v z g).inputs.map fun i => fresh.getD i false)=a := by
      change g.op.eval ((g.inputs.map _).map _) = g.op.eval _
      simp only [List.map_map]
      congr 1
      exact List.map_congr_left (fun i _ => (agr i).symm)
    change ∀ i, (W post (old++[a])).getD i false=
      (W (post.map (replaceRaw v z)) (fresh++[_])).getD (jump v z i) false
    rw [new]
    apply ih
    · simp [len]
    · simp;omega
    · simp;omega
    · intro i
      rw [m1892_getD_snoc,m1892_getD_snoc,agr,len]
      by_cases ev : i=v
      · subst i
        simp [jump,Nat.ne_of_lt vr,Nat.ne_of_lt zr]
      · simp [jump,ev]

def helper {n : ℕ} (pre : List Gate) (b : ℕ) (x : Fin n → Bool) := (W pre (List.ofFn x)).getD b false

theorem aliasEval {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ) (bv : b≠v.val)
    (fan : FanInTwo (start pre post v.val b out))
    (quiet : ∀ g∈pre, v.val∉eff g) (x : Fin n → Bool) :
    circuitFun n (redirect n pre post v.val b out) x =
      circuitFun n (start pre post v.val b out) (Function.update x v (x v || helper pre b x)) := by
  let z := n+pre.length
  let a := x v || helper pre b x
  let y := Function.update x v a
  let old := W pre (List.ofFn y)
  let fresh := W pre (List.ofFn x)
  have oldlen : old.length=z := by simp [old,W_len,z]
  have freshlen : fresh.length=z := by simp [fresh,W_len,z]
  have neq (i : ℕ) (iv : i≠v.val) : old.getD i false=fresh.getD i false := by
    let C : Circuit := ⟨pre,i⟩
    have cf : FanInTwo C := fun g hg => fan g (List.mem_append_left _ hg)
    by_contra diff
    have fc : circuitFun n C y≠circuitFun n C x := diff
    obtain ⟨j,g,pg,r,_⟩ := critical C v cf iv y x
      (fun t tv => Function.update_of_ne tv a x) fc
    exact quiet g (List.mem_of_getElem? pg) r
  have ov : old.getD v.val false=a := by
    change (W pre (List.ofFn y)).getD v.val false=a
    rw [W_inp _ _ _ (by simpa using v.isLt),ofFn_getD y v.val v.isLt]
    simp [y]
  have fv : fresh.getD v.val false=x v := by
    change (W pre (List.ofFn x)).getD v.val false=x v
    rw [W_inp _ _ _ (by simpa using v.isLt),ofFn_getD x v.val v.isLt]
  have va : (fresh.getD v.val false || fresh.getD b false)=a := by rw [fv];rfl
  have oa : (old.getD v.val false || old.getD b false)=a := by rw [ov,neq b bv];simp [a,helper,fresh,Bool.or_assoc]
  have vz : v.val<z := by dsimp [z];have := v.isLt;omega
  have agr (i : ℕ) : (old++[a]).getD i false=(fresh++[a]).getD (jump v.val z i) false := by
    rw [m1892_getD_snoc,m1892_getD_snoc,oldlen,freshlen]
    by_cases iv : i=v.val
    · subst i
      simp only [jump,if_pos rfl,if_neg (Nat.ne_of_lt vz),ov] <;> simp
    · simp only [jump,if_neg iv,neq i iv]
  have res := suffix v.val z post (old++[a]) (fresh++[a]) (by simp [oldlen,freshlen])
    (by simp [freshlen];omega) (by simp [freshlen]) agr out
  change (W (pre++center v.val b::post.map _) (List.ofFn x)).getD (jump v.val z out) false =
    (W (pre++center v.val b::post) (List.ofFn y)).getD out false
  simp only [W,List.foldl_append,List.foldl_cons,center,GateOp.eval,List.map_cons,List.map_nil,
    List.any_cons,id_eq,List.any_nil,Bool.or_false]
  change (W (post.map (replaceRaw v.val z)) (fresh++[fresh.getD v.val false || fresh.getD b false])).getD _ false =
    (W post (old++[old.getD v.val false || old.getD b false])).getD _ false
  rw [oa,va]
  exact res.symm

theorem oneReader {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ)
    (quiet : ∀ g∈pre,v.val∉eff g) :
    ((redirect n pre post v.val b out).gates.filter fun g => (eff g).contains v.val).length=1 := by
  let p := fun g : Gate => (eff g).contains v.val
  have none : pre.filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    intro yes
    exact quiet g hg (List.contains_iff_mem.mp yes)
  have after : (post.map (replaceRaw v.val (n+pre.length))).filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro h hh
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
    intro yes
    have use := List.mem_of_mem_take (List.contains_iff_mem.mp yes)
    obtain ⟨i,_,eq⟩ := List.mem_map.mp use
    by_cases iv : i=v.val
    · simp [jump,iv] at eq
      have := v.isLt
      omega
    · exact iv (by simpa [jump,iv] using eq)
  have seed : p (center v.val b)=true := by simp [p,center,eff,GateOp.eval]
  change ((pre++center v.val b::post.map _).filter p).length=1
  rw [List.filter_append,none,List.filter_cons_of_pos seed,after]
  rfl

theorem fit {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ)
    (fan : FanInTwo (start pre post v.val b out)) :
    FanInTwo (redirect n pre post v.val b out) ∧ (redirect n pre post v.val b out).size=(start pre post v.val b out).size := by
  refine ⟨?_,by simp [redirect,start,Circuit.size]⟩
  intro g mem
  change g∈pre++center v.val b::post.map _ at mem
  rcases List.mem_append.mp mem with hp|hp
  · exact fan g (List.mem_append_left _ hp)
  · rcases List.mem_cons.mp hp with rfl|m
    · exact fan _ (List.mem_append_right _ List.mem_cons_self)
    · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp m
      have hh := fan h (List.mem_append_right _ (List.mem_cons_of_mem _ hh))
      exact ⟨hh.1,by simpa [replaceRaw] using hh.2⟩

theorem same {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ) (bv : b≠v.val)
    (fan : FanInTwo (start pre post v.val b out)) (quiet : ∀ g∈pre,v.val∉eff g)
    (safe : ∀ x : Fin n → Bool,x v=false → helper pre b x=true →
      circuitFun n (start pre post v.val b out) x=circuitFun n (start pre post v.val b out) (Function.update x v true)) :
    circuitFun n (redirect n pre post v.val b out)=circuitFun n (start pre post v.val b out) := by
  funext x
  rw [aliasEval pre post v b out bv fan quiet x]
  cases xv : x v <;> cases hv : helper pre b x <;> simp only [Bool.false_or,Bool.true_or]
  · have eq : Function.update x v false=x := by rw [←xv,Function.update_eq_self]
    rw [eq]
  · exact (safe x xv hv).symm
  · have eq : Function.update x v true=x := by rw [←xv,Function.update_eq_self]
    rw [eq]
  · have eq : Function.update x v true=x := by rw [←xv,Function.update_eq_self]
    rw [eq]


theorem internalShape {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ) (internal : n≤b)
    (quiet : ∀ g∈pre,v.val∉eff g) (A : Finset (Fin n)) :
    ∀ g∈(redirect n pre post v.val b out).gates, ∀ u : Fin n,u≠v →
      g.inputs=[v.val,u.val] ∨ g.inputs=[u.val,v.val] →
      g.op≠.and ∧ (g.op=.or → u∈A) := by
  intro g mem u uv pins
  change g∈pre++center v.val b::post.map _ at mem
  rcases List.mem_append.mp mem with hp|hp
  · have no := quiet g hp
    constructor
    · intro op
      apply no
      rcases pins with hh|hh <;> simp [eff,op,hh,GateOp.eval]
    · intro op
      exfalso
      apply no
      rcases pins with hh|hh <;> simp [eff,op,hh,GateOp.eval]
  · rcases List.mem_cons.mp hp with rfl|m
    · rcases pins with hh|hh
      · change [v.val,b]=[v.val,u.val] at hh
        simp at hh
        have := u.isLt
        omega
      · change [v.val,b]=[u.val,v.val] at hh
        have z : b=v.val := (List.cons.inj (List.cons.inj hh).2).1
        have := v.isLt
        omega
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
      have use : v.val∈(replaceRaw v.val (n+pre.length) h).inputs := by
        rcases pins with hh|hh <;> rw [hh] <;> simp
      obtain ⟨i,_,eq⟩ := List.mem_map.mp use
      by_cases iv : i=v.val
      · simp [jump,iv] at eq
        have := v.isLt
        omega
      · exact (iv (by simpa [jump,iv] using eq)).elim

theorem graphInc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (v : Fin n) (x : Fin n → Bool) :
    graphFun G A x=true → graphFun G A (Function.update x v true)=true := by
  have preserve (i : Fin n) (hi : x i=true) : Function.update x v true i=true := by
    by_cases iv : i=v
    · simp [iv]
    · simpa only [Function.update_of_ne iv] using hi
  simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
  rintro (⟨a,ma,xa⟩|⟨u,w,uw,xu,xw⟩)
  · exact Or.inl ⟨a,ma,preserve a xa⟩
  · exact Or.inr ⟨u,w,uw,preserve u xu,preserve w xw⟩

theorem sameGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (pre post : List Gate) (v : Fin n) (b out : ℕ) (bv : b≠v.val) (outv : out≠v.val)
    (fan : FanInTwo (start pre post v.val b out)) (quiet : ∀ g∈pre,v.val∉eff g)
    (graph : circuitFun n (start pre post v.val b out)=graphFun G A)
    (inverters : ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → g.op=.not → v.val∈eff g)
    (positive : ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → v.val∈eff g → g.op≠.not →
      ∀ x : Fin n → Bool, Geometry7919.value (start pre post v.val b out) x i=(x v || helper pre b x)) :
    circuitFun n (redirect n pre post v.val b out)=graphFun G A := by
  rw [←graph]
  apply same pre post v b out bv fan quiet
  intro x xv on
  apply Bool.eq_iff_iff.mpr
  constructor
  · rw [graph]
    exact graphInc G A v x
  · intro raised
    by_contra! h
    obtain ⟨i,g,pg,pin,op,lo,_⟩ := rise (start pre post v.val b out) v fan outv inverters x (Bool.eq_false_iff.mpr h) raised
    simp [positive i g pg pin op,xv,on] at lo

theorem oneReaderLeast {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (pre post : List Gate) (v : Fin n) (b out : ℕ) (internal : n≤b) (outv : out≠v.val)
    (lm : IsMinimalCircuit n (start pre post v.val b out)) (quiet : ∀ g∈pre,v.val∉eff g)
    (graph : circuitFun n (start pre post v.val b out)=graphFun G A)
    (inverters : ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → g.op=.not → v.val∈eff g)
    (positive : ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → v.val∈eff g → g.op≠.not →
      ∀ x : Fin n → Bool, Geometry7919.value (start pre post v.val b out) x i=(x v || helper pre b x)) :
    ∃ D : Circuit, D.size=(start pre post v.val b out).size ∧ IsMinimalCircuit n D ∧
      circuitFun n D=graphFun G A ∧ (D.gates.filter fun g => (eff g).contains v.val).length=1 ∧
      ∀ g∈D.gates, ∀ u : Fin n,u≠v → g.inputs=[v.val,u.val] ∨ g.inputs=[u.val,v.val] →
        g.op≠.and ∧ (g.op=.or → u∈A) := by
  let D := redirect n pre post v.val b out
  have desc := fit pre post v b out lm.1
  have sameF := sameGraph G A pre post v b out (by have := v.isLt;omega) outv lm.1 quiet graph inverters positive
  refine ⟨D,desc.2,⟨desc.1,?_⟩,sameF,oneReader pre post v b out quiet,internalShape pre post v b out internal quiet A⟩
  intro E good sameE
  rw [show D.size=(start pre post v.val b out).size from desc.2]
  exact lm.2 E good (sameE.trans (sameF.trans graph.symm))


theorem positiveCenter {n : ℕ} (pre post : List Gate) (v : Fin n) (b out : ℕ)
    (quiet : ∀ g∈pre,v.val∉eff g) (later : ∀ g∈post,v.val∈eff g → g.op=.not) :
    ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → v.val∈eff g → g.op≠.not →
      ∀ x : Fin n → Bool,Geometry7919.value (start pre post v.val b out) x i=(x v || helper pre b x) := by
  intro i g pg read op x
  have pos : i=pre.length := by
    rcases lt_trichotomy i pre.length with early|eq|after
    · change (pre++_)[i]?=some g at pg
      rw [List.getElem?_append_left early] at pg
      exact (quiet g (List.mem_of_getElem? pg) read).elim
    · exact eq
    · obtain ⟨j,hj⟩ : ∃ j,i=pre.length+(j+1) := ⟨i-pre.length-1,by omega⟩
      change (pre++center v.val b::post)[i]?=some g at pg
      rw [hj,List.getElem?_append_right (by omega)] at pg
      have eq : pre.length+(j+1)-pre.length=j+1 := by omega
      rw [eq,List.getElem?_cons_succ] at pg
      exact (op (later g (List.mem_of_getElem? pg) read)).elim
  subst i
  let w := W pre (List.ofFn x)
  have size : w.length=n+pre.length := by simp [w,W_len]
  have raw : w.getD v.val false=x v := by
    change (W pre (List.ofFn x)).getD v.val false=x v
    rw [W_inp _ _ _ (by simpa using v.isLt),ofFn_getD x v.val v.isLt]
  change (W (pre++center v.val b::post) (List.ofFn x)).getD (n+pre.length) false=_
  simp only [W,List.foldl_append,List.foldl_cons,center,GateOp.eval,List.map_cons,List.map_nil,
    List.any_cons,id_eq,List.any_nil,Bool.or_false]
  change (W post (w++[w.getD v.val false || w.getD b false])).getD (n+pre.length) false=_
  rw [W_inp _ _ _ (by simp [size]),m1892_getD_snoc,if_pos size.symm,raw] <;> rfl

theorem orderedTransfer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (pre post : List Gate) (v : Fin n) (b out : ℕ) (internal : n≤b) (outv : out≠v.val)
    (lm : IsMinimalCircuit n (start pre post v.val b out)) (quiet : ∀ g∈pre,v.val∉eff g)
    (graph : circuitFun n (start pre post v.val b out)=graphFun G A)
    (inverters : ∀ (i : ℕ) (g : Gate),(start pre post v.val b out).gates[i]?=some g → g.op=.not → v.val∈eff g)
    (later : ∀ g∈post,v.val∈eff g → g.op=.not) :
    ∃ D : Circuit, D.size=(start pre post v.val b out).size ∧ IsMinimalCircuit n D ∧
      circuitFun n D=graphFun G A ∧ (D.gates.filter fun g => (eff g).contains v.val).length=1 ∧
      ∀ g∈D.gates, ∀ u : Fin n,u≠v → g.inputs=[v.val,u.val] ∨ g.inputs=[u.val,v.val] →
        g.op≠.and ∧ (g.op=.or → u∈A) :=
  oneReaderLeast G A pre post v b out internal outv lm quiet graph inverters (positiveCenter pre post v b out quiet later)

end Alias7919
