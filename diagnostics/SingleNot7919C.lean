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
