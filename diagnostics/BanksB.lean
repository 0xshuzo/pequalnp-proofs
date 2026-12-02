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
open PEqualNP.MetaComplexity.NestedCover
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def independent (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ p∈S, ∀ q∈S, ¬G.Adj p q

theorem project_sensitive (A : Finset (Fin n)) (v : Fin n) (S Z : Finset (Fin n))
    (vo : v∉A) (vS : v∉S) (away : Disjoint A S) (sz : Disjoint S Z)
    (iso : ∀ i j, G.Adj i j → i∉A) :
    (∃ x : Fin n → Bool, (∀ p∈S, x p=true) ∧ (∀ q∈Z, x q=false) ∧ x v=false ∧
      graphFun G A x=false ∧ graphFun G A (Function.update x v true)=true) ↔
    independent G S ∧ ∃ t, G.Adj v t ∧ t∉Z ∧ ∀ p∈S, ¬G.Adj p t := by
  classical
  constructor
  · rintro ⟨x,pos,neg,xv,off,on⟩
    have forbid : ¬ ((∃ a∈A, x a=true) ∨ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true) := by
      intro bad
      have yes : graphFun G A x=true := by simpa only [graphFun,Bool.or_eq_true,decide_eq_true_eq] using bad
      rw [off] at yes
      contradiction
    have indep : independent G S := fun a ha b hb e => forbid (Or.inr ⟨a,b,e,pos a ha,pos b hb⟩)
    have claim (t : Fin n) (vt : G.Adj v t) (xt : x t=true) :
        G.Adj v t ∧ t∉Z ∧ ∀ p∈S, ¬G.Adj p t :=
      ⟨vt,fun h => Bool.noConfusion ((neg t h).symm.trans xt),
        fun p hp e => forbid (Or.inr ⟨p,t,e,pos p hp,xt⟩)⟩
    refine ⟨indep,?_⟩
    simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq] at on
    rcases on with ⟨a,am,va⟩ | ⟨a,b,ab,xa,xb⟩
    · have av : a≠v := fun eq => vo (eq ▸ am)
      exact False.elim (forbid (Or.inl ⟨a,am,by simpa only [Function.update_of_ne av] using va⟩))
    · by_cases av : a=v
      · subst a
        exact ⟨b,claim _ ab (by simpa only [Function.update_of_ne ab.ne.symm] using xb)⟩
      by_cases bv : b=v
      · subst b
        exact ⟨a,claim _ ab.symm (by simpa only [Function.update_of_ne ab.ne] using xa)⟩
      exact False.elim (forbid (Or.inr ⟨a,b,ab,by simpa [Function.update_of_ne av] using xa,
        by simpa [Function.update_of_ne bv] using xb⟩))
  · rintro ⟨indep,t,vt,tz,pt⟩
    let x : Fin n → Bool := fun i => decide (i=t ∨ i∈S)
    have xt : x t=true := by simp [x]
    have xon (i : Fin n) : x i=true ↔ i=t ∨ i∈S := by simp [x]
    refine ⟨x,fun p hp => (xon p).mpr (Or.inr hp),?_,by simp [x,vt.ne,vS],?_,?_⟩
    · intro q hq
      have qt : q≠t := fun h => tz (h ▸ hq)
      have qs : q∉S := fun h => Finset.disjoint_left.mp sz h hq
      simp [x,qt,qs]
    · apply Bool.eq_false_iff.mpr
      intro yes
      have lifted : (∃ a∈A, x a=true) ∨ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true := by
        simpa only [graphFun,Bool.or_eq_true,decide_eq_true_eq] using (show graphFun G A x=true from yes)
      rcases lifted with ⟨p,ap,xp⟩|⟨p,q,pq,xp,xq⟩
      · rcases (xon p).mp xp with rfl|hp
        · exact iso _ _ vt.symm ap
        · exact Finset.disjoint_left.mp away ap hp
      · rcases (xon p).mp xp with rfl|sp <;> rcases (xon q).mp xq with rfl|sq
        · exact pq.ne rfl
        · exact pt _ sq pq.symm
        · exact pt _ sp pq
        · exact indep _ sp _ sq pq
    · simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
      exact Or.inr ⟨v,t,vt,by simp,by simpa only [Function.update_of_ne vt.ne.symm] using xt⟩

/-- If v AND (a OR b) and v OR c are the only two observable raw-reader
values, both a and b are neighbors of v, and c lies on the third branch. -/
theorem private_branch (A : Finset (Fin n)) (v a b c : Fin n) (wide : girthFive G)
    (degree : (G.neighborSet v).ncard=3) (iso : ∀ i j, G.Adj i j → i∉A)
    (vo : v∉A) (co : c∉A) (vc : v≠c) (ac : a≠c) (bc : b≠c)
    (masked : ∀ x : Fin n → Bool, x v=false → x a=false → x b=false → x c=true →
       graphFun G A x = graphFun G A (Function.update x v true)) :
    G.Adj v a ∧ G.Adj v b ∧ a≠b ∧ ¬G.Adj v c ∧
      ∃ r, G.Adj v r ∧ G.Adj c r ∧ r≠a ∧ r≠b ∧
        ∀ s, G.Adj v s → s=a ∨ s=b ∨ s=r := by
  classical
  have every (r : Fin n) (vr : G.Adj v r) (ra : r≠a) (rb : r≠b) : G.Adj c r := by
    by_contra cr
    have ex := (project_sensitive (G:=G) A v {c} {a,b} vo (by simp [vc])
      (by simpa using co) (by simp [ac.symm,bc.symm]) iso).2
      ⟨by intro i hi j hj; simp only [Finset.mem_singleton] at hi hj; subst i;subst j;exact G.loopless.irrefl _,
      r,vr,by simp [ra,rb],by simpa using cr⟩
    obtain ⟨x,xp,xz,xv,off,on⟩ := ex
    have agree := masked x xv (xz a (by simp)) (xz b (by simp)) (xp c (by simp))
    rw [off,on] at agree
    contradiction
  have count : (G.neighborFinset v).card=3 := by
    change G.degree v=3
    rw [←G.ncard_neighborSet]
    exact degree
  have outside : ¬ G.neighborFinset v ⊆ {a,b} := by
    intro h
    have hcard := Finset.card_le_card h
    have up : ({a,b} : Finset (Fin n)).card≤2  := by
      apply le_trans (Finset.card_insert_le _ _)
      simp
    omega
  obtain ⟨r,rv,rab⟩ := Finset.not_subset.mp outside
  have vr := (G.mem_neighborFinset v r).mp rv
  have ra : r≠a := fun e => rab (by simp [e])
  have rb : r≠b := fun e => rab (by simp [e])
  have cr := every r vr ra rb
  have pin (s : Fin n) (vs : G.Adj v s) : s=a ∨ s=b ∨ s=r := by
    by_cases sa : s=a
    · exact Or.inl sa
    by_cases sb : s=b
    · exact Or.inr (Or.inl sb)
    refine Or.inr (Or.inr ?_)
    by_contra sr
    exact square wide vs (every s vs sa sb).symm cr vr.symm vc sr
  have cover : G.neighborFinset v ⊆ {a,b,r} := by
    intro s hs
    simpa only [Finset.mem_insert,Finset.mem_singleton] using pin s ((G.mem_neighborFinset v s).mp hs)
  have eq : G.neighborFinset v = {a,b,r} := by
    apply Finset.eq_of_subset_of_card_le cover
    have up : ({a,b,r} : Finset (Fin n)).card≤3  := by
      have h := Finset.card_insert_le a ({b,r} : Finset (Fin n))
      have h' := Finset.card_insert_le b ({r} : Finset (Fin n))
      simp only [Finset.card_singleton] at h'
      omega
    omega
  have ab : a≠b := by
    rintro rfl
    have up : ({a,a,r} : Finset (Fin n)).card≤2  := by
      simp only [Finset.insert_idem]
      apply le_trans (Finset.card_insert_le _ _)
      simp
    rw [eq] at count
    omega
  exact ⟨(G.mem_neighborFinset v a).mp (by rw [eq];simp),
    (G.mem_neighborFinset v b).mp (by rw [eq];simp),ab,
    fun vce => triangle wide vce cr vr.symm,r,vr,cr,ra,rb,pin⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631

def value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) := (W C.gates (List.ofFn x)).getD (n+i) false

def port {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i k : ℕ) :=
  if k<n+i then (W C.gates (List.ofFn x)).getD k false else false

lemma port_raw {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) (u : Fin n) :
    port C x i u.val=x u := by
  have lt : u.val<n+i := by have := u.isLt; omega
  unfold port
  rw [if_pos lt,W_inp C.gates (List.ofFn x) u.val (by simpa using u.isLt),ofFn_getD x u.val u.isLt]

lemma port_wire {n : ℕ} (C : Circuit) (x : Fin n → Bool) {i j : ℕ} (h : j < i) :
    port C x i (n+j)=value C x j := by simp [port,value,h]

lemma two_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i p q : ℕ) (g : Gate)
    (pos : C.gates[i]?=some g) (ins : g.inputs.Perm [p,q]) :
    (g.op=.and → value C x i=(port C x i p && port C x i q)) ∧
    (g.op=.or → value C x i=(port C x i p || port C x i q)) := by
  have h := W_spec C.gates (List.ofFn x) i g pos
  simp only [List.length_ofFn] at h
  change value C x i = g.op.eval (g.inputs.map (port C x i)) at h
  rcases List.perm_pair.mp ins with eq|eq <;> constructor <;> intro op <;>
    rw [h,eq,op] <;> simp [GateOp.eval,Bool.and_comm,Bool.or_comm]

structure ForkPattern {n : ℕ} (C : Circuit) (v a b c : Fin n) (j : ℕ) : Prop where
  producer : ∃ h, C.gates[j]?=some h ∧ h.op=.or ∧ h.inputs.Perm [a.val,b.val]
  reads : ∀ (i : ℕ) (g : Gate), C.gates[i]?=some g → v.val∈eff g →
      (j < i ∧ g.op=.and ∧ g.inputs.Perm [v.val,n+j]) ∨
      (g.op=.or ∧ g.inputs.Perm [v.val,c.val])

lemma circuit_mask {n : ℕ} {C : Circuit} {v a b c : Fin n} {j : ℕ}
    (pat : ForkPattern C v a b c j) (fan : FanInTwo C) (out : C.output≠v.val)
    (av : a≠v) (bv : b≠v) (cv : c≠v)
    (x : Fin n → Bool) (xv : x v=false) (xa : x a=false) (xb : x b=false) (xc : x c=true) :
    circuitFun n C x=circuitFun n C (Function.update x v true) := by
  by_contra diff
  obtain ⟨i,g,pos,read,changeVal⟩ := critical C v fan out x (Function.update x v true)
     (fun w wv => (Function.update_of_ne wv true x).symm) diff
  change value C x i ≠ value C (Function.update x v true) i at changeVal
  apply changeVal
  obtain ⟨h,hpos,hop,hins⟩ := pat.producer
  have producer (y : Fin n → Bool) : value C y j=(y a || y b) := by
    simpa only [port_raw] using (two_value C y j _ _ h hpos hins).2 hop
  rcases pat.reads i g pos read with ⟨ji,op,ins⟩|⟨op,ins⟩
  · have eval (y : Fin n → Bool) : value C y i=(y v && (y a || y b)) := by
      simpa only [port_raw,port_wire C y ji,producer] using (two_value C y i _ _ g pos ins).1 op
    simp [eval,xv,xa,xb,Function.update_of_ne av,Function.update_of_ne bv]
  · have eval (y : Fin n → Bool) : value C y i=(y v || y c) := by
      simpa only [port_raw] using (two_value C y i _ _ g pos ins).2 op
    simp [eval,xv,xc,Function.update_of_ne cv]

structure Board {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (C : Circuit) (v a b c : Fin n) (j : ℕ) : Prop extends ForkPattern C v a b c j where
  fan : FanInTwo C
  out : C.output≠v.val
  fn : circuitFun n C=graphFun G A
  degree : (G.neighborSet v).ncard=3
  outside : v∉A ∧ c∉A
  separate : v≠a ∧ v≠b ∧ v≠c ∧ a≠c ∧ b≠c

lemma geometry {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {C : Circuit} {v a b c : Fin n} {j : ℕ} (board : Board G A C v a b c j)
    (wide : girthFive G) (iso : ∀ i j, G.Adj i j → i∉A) :
    G.Adj v a ∧ G.Adj v b ∧ a≠b ∧ ¬G.Adj v c ∧
      ∃ r, G.Adj v r ∧ G.Adj c r ∧ r≠a ∧ r≠b ∧ ∀ s, G.Adj v s → s=a ∨ s=b ∨ s=r := by
  obtain ⟨va,vb,vc,ac,bc⟩ := board.separate
  apply private_branch A v a b c wide board.degree iso board.outside.1 board.outside.2 vc ac bc
  intro x xv xa xb xc
  rw [←board.fn]
  exact circuit_mask board.toForkPattern board.fan board.out va.symm vb.symm vc.symm x xv xa xb xc

/-- Even across two different circuits, the same raw producer a OR b
cannot serve this pattern at two different witness vertices. -/
theorem unique_center {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {C D : Circuit} {v w a b c d : Fin n} {i j : ℕ} (s : Board G A C v a b c j)
    (t : Board G A D w a b d i) (wide : girthFive G) (iso : ∀ p q, G.Adj p q → p∉A) : v=w := by
  obtain ⟨va,vb,ab,_⟩ := geometry s wide iso
  obtain ⟨wa,wb,_⟩ := geometry t wide iso
  by_contra vw
  exact square wide va wa.symm wb vb.symm vw ab
/-- Distinct centers carrying the physical pattern require distinct OR
producer indices, without choosing an ordering of the two operands. -/
theorem producer_injective {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {C : Circuit} {v w a b c p q d : Fin n} {j : ℕ} (s : Board G A C v a b c j)
    (t : Board G A C w p q d j) (wide : girthFive G) (iso : ∀ i k, G.Adj i k → i∉A) : v=w := by
  obtain ⟨va,vb,ab,_⟩ := geometry s wide iso
  obtain ⟨wp,wq,_⟩ := geometry t wide iso
  obtain ⟨h,hh,_,ha⟩ := s.producer
  obtain ⟨h',hh',_,hb⟩ := t.producer
  rw [hh] at hh'
  cases hh'
  have pairs := List.perm_pair.mp (ha.symm.trans hb)
  have wa : G.Adj w a ∧ G.Adj w b := by
    rcases pairs with eq|eq
    · have ap : a=p := Fin.ext (by simpa using (List.cons.inj eq).1)
      have bq : b=q := Fin.ext (by simpa using (List.cons.inj (List.cons.inj eq).2).1)
      simpa only [ap,bq] using And.intro wp wq
    · have aq : a=q := Fin.ext (by simpa using (List.cons.inj eq).1)
      have bp : b=p := Fin.ext (by simpa using (List.cons.inj (List.cons.inj eq).2).1)
      simpa only [aq,bp] using And.intro wq wp
  by_contra vw
  exact square wide va wa.1.symm wa.2 vb.symm vw ab

theorem producer_count {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {C : Circuit} (T : Finset (Fin n)) (a b c : Fin n → Fin n) (j : Fin n → ℕ)
    (boards : ∀ v∈T, Board G A C v (a v) (b v) (c v) (j v))
    (wide : girthFive G) (iso : ∀ i k, G.Adj i k → i∉A) : (T.image j).card=T.card := by
  apply Finset.card_image_iff.mpr
  intro v hv w hw eq
  have t : Board G A C w (a w) (b w) (c w) (j v) := by simpa only [eq] using boards w hw
  exact producer_injective (boards v hv) t wide iso


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
def hot (P : Finset (Fin n)) (x : Fin n → Bool) : Bool := decide (∃ i∈P,x i=true)
def Mask (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (v : Fin n)
    (P Q : Finset (Fin n)) := ∀ x : Fin n → Bool,x v=false → hot P x=false → hot Q x=true →
      graphFun G A x=graphFun G A (Function.update x v true)

theorem hot_pin (U : Finset (Fin n)) (v : Fin n) (vu : v∉U) (x : Fin n → Bool) :
    hot U (Function.update x v true)=hot U x := by
  apply Bool.eq_iff_iff.mpr
  simp only [hot,decide_eq_true_eq]
  constructor <;> rintro ⟨i,hi,on⟩ <;> refine ⟨i,hi,?_⟩
  · simpa only [Function.update_of_ne (show i≠v from fun eq => vu (eq ▸ hi))] using on
  · simpa only [Function.update_of_ne (show i≠v from fun eq => vu (eq ▸ hi))] using on

theorem bankMask (A : Finset (Fin n)) (C : Circuit) (v : Fin n) (P Q : Finset (Fin n))
    (vp : v∉P) (vq : v∉Q) (fan : FanInTwo C) (out : C.output≠v.val)
    (eq : circuitFun n C=graphFun G A)
    (readers : ∀ i g,C.gates[i]?=some g → v.val∈eff g →
      (∀ y : Fin n → Bool, value C y i=(y v && hot P y)) ∨
      (∀ y : Fin n → Bool, value C y i=(y v || hot Q y))) : Mask G A v P Q := by
  intro x xv low high
  rw [←eq]
  by_contra diff
  obtain ⟨i,g,pos,read,changeVal⟩ := critical C v fan out x (Function.update x v true)
    (fun w wv => (Function.update_of_ne wv true x).symm) diff
  change value C x i ≠ value C (Function.update x v true) i at changeVal
  apply changeVal
  rcases readers i g pos read with hand|hor
  · simp [hand,xv,hot_pin P v vp x,low]
  · simp [hor,xv,hot_pin Q v vq x,high]

/-- Every unmarked OR-bank column outside the AND bank sees every missed neighbor of v.
It suffices for arbitrary banks and arbitrary inversions in the subsequent circuit. -/
theorem crossedBanks (A : Finset (Fin n)) (v : Fin n) (P Q : Finset (Fin n))
    (vo : v∉A) (vq : v∉Q) (iso : ∀ i j,G.Adj i j → i∉A) (masked : Mask G A v P Q) :
    ∀ b∈Q,b∉P → b∉A → ∀ r,G.Adj v r → r∉P → G.Adj b r := by
  classical
  intro b bq bp ba r vr rp
  by_contra br
  have vb : v≠b := fun eq => vq (eq ▸ bq)
  have ex := (project_sensitive (G:=G) A v {b} P vo (by simp [vb])
    (by simpa using ba) (by simpa using bp) iso).2
    ⟨by intro i hi j hj;simp only [Finset.mem_singleton] at hi hj;subst i;subst j;exact G.loopless.irrefl _,
      r,vr,rp,by simpa using br⟩
  obtain ⟨x,xp,xz,xv,off,on⟩ := ex
  have cold : hot P x=false := by
    apply Bool.eq_false_iff.mpr
    simp only [hot,decide_eq_true_eq]
    rintro ⟨i,hi,xi⟩
    rw [xz i hi] at xi
    contradiction
  have lit : hot Q x=true := by
    simp only [hot,decide_eq_true_eq]
    exact ⟨b,bq,xp b (by simp)⟩
  have eq := masked x xv cold lit
  rw [off,on] at eq
  contradiction

theorem mask_of_crossed (A : Finset (Fin n)) (v : Fin n) (P Q : Finset (Fin n)) (vo : v∉A)
    (crossed : ∀ b∈Q,b∉P → b∉A → ∀ r,G.Adj v r → r∉P → G.Adj b r) : Mask G A v P Q := by
  intro x xv low high
  have cool (i) (hi : i∈P) : x i≠true := by
    intro on
    have hh : hot P x=true := by simp only [hot,decide_eq_true_eq];exact ⟨i,hi,on⟩
    rw [low] at hh
    contradiction
  obtain ⟨b,bq,xb⟩ := (show ∃ i∈Q,x i=true by simpa [hot] using high)
  have bp : b∉P := fun h => cool b h xb
  apply Bool.eq_iff_iff.mpr
  simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨a,ma,xa⟩|⟨r,s,rs,xr,xs⟩)
    · exact Or.inl ⟨a,ma,by by_cases av : a=v <;> simp [av,xa]⟩
    · exact Or.inr ⟨r,s,rs,by by_cases rv : r=v <;> simp [rv,xr],by by_cases sv : s=v <;> simp [sv,xs]⟩
  · rintro (⟨a,ma,xa⟩|⟨r,s,rs,xr,xs⟩)
    · exact Or.inl ⟨a,ma,by simpa [Function.update_of_ne (show a≠v from fun eq => vo (eq ▸ ma))] using xa⟩
    · by_cases ba : b∈A
      · exact Or.inl ⟨b,ba,xb⟩
      right
      by_cases rv : r=v
      · subst r
        have ys : x s=true := by simpa [Function.update_of_ne rs.ne.symm] using xs
        exact ⟨b,s,crossed b bq bp ba s rs (fun sp => cool s sp ys),xb,ys⟩
      by_cases sv : s=v
      · subst s
        have yr : x r=true := by simpa [Function.update_of_ne rs.ne] using xr
        exact ⟨b,r,crossed b bq bp ba r rs.symm (fun rp => cool r rp yr),xb,yr⟩
      exact ⟨r,s,rs,by simpa [Function.update_of_ne rv] using xr,by simpa [Function.update_of_ne sv] using xs⟩

theorem missedSingleton (A : Finset (Fin n)) (v : Fin n) (P Q : Finset (Fin n))
    (vo : v∉A) (vq : v∉Q) (iso : ∀ i j,G.Adj i j → i∉A) (wide : girthFive G)
    (masked : Mask G A v P Q) {b : Fin n} (bq : b∈Q) (bp : b∉P) (ba : b∉A) :
    ((G.neighborFinset v) \ P).card≤1 := by
  have edges := crossedBanks A v P Q vo vq iso masked b bq bp ba
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨rn,rp⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨sn,sp⟩ := Finset.mem_sdiff.mp hs
  have vr := (G.mem_neighborFinset v r).mp rn
  have vs := (G.mem_neighborFinset v s).mp sn
  by_contra diff
  exact square wide vr (edges r vr rp).symm (edges s vs sp) vs.symm (fun eq => vq (eq ▸ bq)) diff

end Geometry7919
