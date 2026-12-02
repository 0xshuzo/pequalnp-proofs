import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8259_aux.Cut
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (x : List Bool) : List Bool := (Circuit.mk gs 0).wires x
def value (g : Gate) (z : List Bool) := g.op.eval (g.inputs.map (fun i => z.getD i false))

lemma run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [value g x]) := rfl
lemma run_append (pre post : List Gate) (x : List Bool) :
    run (pre++post) x = run post (run pre x) := by simp [run,Circuit.wires,List.foldl_append]
lemma run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run,Circuit.wires]
  | cons g gs ih =>
    rw [run_cons,ih]
    simp
    omega

lemma append_wire (x y t : List Bool) (size : x.length = y.length) (i : ℕ)
    (same : i < x.length → x.getD i false = y.getD i false) :
    (x++t).getD i false = (y++t).getD i false := by
  by_cases h : i < x.length
  · have h' : i < y.length := size ▸ h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h,h'] using same h
  · have h' : ¬ i < y.length := size ▸ h
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,h,h',size]

lemma commonSuffix (gs : List Gate) (x y : List Bool) (size : x.length = y.length)
    (same : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < x.length → x.getD i false = y.getD i false)
    (t : List Bool) :
    ∃ u, run gs (x++t) = x++u ∧ run gs (y++t) = y++u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    have e : value g (x++t) = value g (y++t) := by
      unfold value
      apply congrArg _
      apply List.map_congr_left
      intro i hi
      exact append_wire x y t size i (same g (by simp) i hi)
    obtain ⟨u,a,b⟩ := ih (fun h hh => same h (List.mem_cons_of_mem g hh)) (t++[value g (x++t)])
    refine ⟨u,?_,?_⟩
    · simpa only [run_cons,List.append_assoc] using a
    · rw [run_cons,←e]
      simpa only [List.append_assoc] using b

lemma baseRead (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i<x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨v,h,_⟩ := commonSuffix gs x x rfl (by simp) []
  simp only [List.append_nil] at h
  rw [h]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]

def observed (tail : List Gate) (output i : ℕ) : Prop := i = output ∨ ∃ g ∈ tail, i ∈ g.inputs

lemma suffixOutput (tail : List Gate) (output : ℕ) (x y : List Bool) (sz : x.length=y.length)
    (agree : ∀ i, observed tail output i → i<x.length → x.getD i false = y.getD i false) :
    (run tail x).getD output false = (run tail y).getD output false := by
  obtain ⟨v,h,j⟩ := commonSuffix tail x y sz (fun g hg i hi => agree i (.inr ⟨g,hg,hi⟩)) []
  simp only [List.append_nil] at h j
  rw [h,j]
  exact append_wire _ _ _ sz output (agree output (.inl rfl))

/-- For a row and a probe, variation of the probe is invisible to the prefix.
    Variation of a row can enter the suffix only through the finite interface Q. -/
theorem profile {Row Col : Type} (pre post : List Gate) (output n : ℕ)
    (raw : Row → Col → List Bool) (blank : Row → List Bool) (Q : Finset ℕ)
    (len : ∀ r t, (raw r t).length=n) (base : ∀ r, (blank r).length=n)
    (early : ∀ r t g, g ∈ pre → ∀ i ∈ g.inputs, i < n → (raw r t).getD i false = (blank r).getD i false)
    (coded : ∀ r t i, i ∈ Q → i < n → (raw r t).getD i false = (blank r).getD i false)
    (later : ∀ r s t i, observed post output i → i ∉ Q → i < n →
      (raw r t).getD i false = (raw s t).getD i false)
    (exhaust : ∀ i, observed post output i → n ≤ i → i < n + pre.length → i ∈ Q) :
    let code := fun r (i : Q) => (run pre (blank r)).getD i.val false
    ∀ r s, code r = code s → ∀ t,
      (Circuit.mk (pre++post) output).eval (raw r t) =
      (Circuit.mk (pre++post) output).eval (raw s t) := by
  dsimp only
  intro r s eq t
  have stable (z : Row) (i : ℕ) (hi : i ∈ Q) :
      (run pre (raw z t)).getD i false = (run pre (blank z)).getD i false := by
    have sz : (raw z t).length=(blank z).length := (len z t).trans (base z).symm
    obtain ⟨v,h,j⟩ := commonSuffix pre (raw z t) (blank z) sz
      (fun g hg k hk e => early z t g hg k hk (by simpa [len] using e)) []
    simp only [List.append_nil] at h j
    rw [h,j]
    exact append_wire _ _ _ sz i (fun e => coded z t i hi (by simpa [len] using e))
  change (run (pre++post) (raw r t)).getD output false = (run (pre++post) (raw s t)).getD output false
  rw [run_append,run_append]
  apply suffixOutput _ _ _ _ (by simp [run_length,len])
  intro i hi bound
  by_cases iQ : i ∈ Q
  · exact (stable r i iQ).trans ((congrFun eq (⟨i,iQ⟩ : Q)).trans (stable s i iQ).symm)
  · have hn : i < n := by
      by_contra h
      apply iQ
      exact exhaust i hi (by omega) (by simpa [run_length,len] using bound)
    rw [baseRead _ _ _ (by simpa [len] using hn),baseRead _ _ _ (by simpa [len] using hn)]
    exact later r s t i hi iQ hn

end PEqualNP.Outside.L_meta_8259_aux.Cut

namespace PEqualNP.Outside.L_meta_8259_aux.Geometry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def mark {n : Nat} (S : Finset (Fin n)) (v : Fin n) := decide (v ∈ S)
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

lemma private_neighbor (h : girthFive G) {u w a b : Fin n} (uw : u ≠ w)
    (ua : G.Adj u a) (ub : G.Adj u b) (ab : a ≠ b) :
    ∃ r, G.Adj u r ∧ r ≠ w ∧ ¬ G.Adj w r := by
  by_cases aw : a = w
  · subst w
    exact ⟨b,ub,ab.symm,fun e => triangle h ua e ub.symm⟩
  by_cases bw : b = w
  · subst w
    exact ⟨a,ua,aw,fun e => triangle h ub e ua.symm⟩
  by_cases wa : G.Adj w a
  · exact ⟨b,ub,bw,fun e => square h ua wa.symm e ub.symm uw ab⟩
  · exact ⟨a,ua,aw,wa⟩
end Geometry
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

lemma mark_true (S : Finset (Fin n)) :
    graphFun G A (mark S) = true ↔
      (∃ i ∈ A, i ∈ S) ∨ (∃ i j, G.Adj i j ∧ i ∈ S ∧ j ∈ S) := by
  simp [graphFun,mark]

lemma off_pair (a b : Fin n) (ao : a ∉ A) (bo : b ∉ A) (ab : ¬G.Adj a b) :
    graphFun G A (mark {a,b}) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (mark_true G A _).mp yes with ⟨i,hi,mem⟩|⟨i,j,adj,hi,hj⟩
  · rcases Finset.mem_insert.mp mem with rfl|e
    · exact ao hi
    · exact bo (Finset.mem_singleton.mp e ▸ hi)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact adj.ne rfl | exact ab adj | exact ab adj.symm

lemma off_one (a : Fin n) (ao : a ∉ A) : graphFun G A (mark {a}) = false := by
  simpa using off_pair G A a a ao ao (G.loopless.irrefl a)

lemma on_edge {a b : Fin n} (ab : G.Adj a b) (S : Finset (Fin n)) (aS : a∈S) (bS : b∈S) :
    graphFun G A (mark S) = true :=
  (mark_true G A S).mpr (Or.inr ⟨a,b,ab,aS,bS⟩)

lemma inserts_differ (S : Finset (Fin n)) (u i : Fin n)
    (diff : mark S i ≠ mark (insert u S) i) : i = u := by
  by_contra ne
  exact diff (by simp [mark,ne])

lemma common_one (hg : girthFive G) {u w : Fin n} (uw : u ≠ w) :
    ((G.neighborFinset u) ∩ G.neighborFinset w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ua,wa⟩ := Finset.mem_inter.mp ha
  obtain ⟨ub,wb⟩ := Finset.mem_inter.mp hb
  by_contra ab
  exact square hg ((G.mem_neighborFinset _ _).mp ua) ((G.mem_neighborFinset _ _).mp wa).symm
    ((G.mem_neighborFinset _ _).mp wb) ((G.mem_neighborFinset _ _).mp ub).symm uw ab

def independent (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

theorem distinguish {S X Y : Finset (Fin n)} {u : Fin n}
    (girth : girthFive G) (apart : ∀ p q, G.Adj p q → p ∉ A)
    (degree : (G.neighborFinset u).card = 3) (ind : independent G S)
    (clear : ∀ i ∈ S, i ∉ A) (sx : X ⊆ S) (sy : Y ⊆ S)
    (yes : u ∈ X) (no : u ∉ Y) (tiny : Y.card ≤ 2) :
    ∃ t, t ∉ S ∧ t ∉ A ∧ G.Adj u t ∧ graphFun G A (mark (insert t X)) = true ∧
      graphFun G A (mark (insert t Y)) = false := by
  classical
  let N := G.neighborFinset u
  let ban (v : Fin n) := N ∩ G.neighborFinset v
  have sz : (Y.biUnion ban).card ≤ 2 := calc
    _ ≤ ∑ v ∈ Y, (ban v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Y, 1 := Finset.sum_le_sum (fun v hv =>
      common_one G girth (by intro e; subst v; exact no hv))
    _ ≤ 2 := by simpa using tiny
  have diff : ¬ N ⊆ Y.biUnion ban := by
    intro sub
    have szN := Finset.card_le_card sub
    change (G.neighborFinset u).card ≤ _ at szN
    omega
  obtain ⟨t,ht,free⟩ : ∃ t ∈ N, t ∉ Y.biUnion ban := by
    by_contra h
    apply diff
    intro z hz
    by_contra hn
    exact h ⟨z,hz,hn⟩
  have ut : G.Adj u t := (G.mem_neighborFinset _ _).mp ht
  have ts : t ∉ S := fun h => ind u (sx yes) t h ut
  have ta := apart _ _ ut.symm
  have clearT (v : Fin n) (hv : v ∈ Y) : ¬ G.Adj v t := by
    intro vt
    exact free (Finset.mem_biUnion.mpr ⟨v,hv, Finset.mem_inter.mpr ⟨ht,(G.mem_neighborFinset _ _).mpr vt⟩⟩)
  refine ⟨t,ts,ta,ut,on_edge G A ut _ (Finset.mem_insert_of_mem yes) (Finset.mem_insert_self _ _),?_⟩
  apply Bool.eq_false_iff.mpr
  intro positive
  rcases (mark_true G A _).mp positive with ⟨i,ia,hi⟩ | ⟨i,j,ij,hi,hj⟩
  · rcases Finset.mem_insert.mp hi with rfl | yi
    · exact ta ia
    · exact clear i (sy yi) ia
  · rcases Finset.mem_insert.mp hi with rfl | yi
    · rcases Finset.mem_insert.mp hj with rfl | yj
      · exact ij.ne rfl
      · exact clearT j yj ij.symm
    · rcases Finset.mem_insert.mp hj with rfl | yj
      · exact clearT i yi ij
      · exact ind i (sy yi) j (sy yj) ij

def tag : Fin 17 → Finset (Fin 5) := fun i => ([∅,{0},{1},{2},{3},{4},{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},{0,1,2}] : List (Finset (Fin 5))).getD i.val ∅
theorem tagPair : ∀ i j : Fin 17, i ≠ j →
    (∃ u ∈ tag i, u ∉ tag j ∧ (tag j).card ≤ 2) ∨
    (∃ u ∈ tag j, u ∉ tag i ∧ (tag i).card ≤ 2) := by decide +kernel

theorem fiveRows {S : Finset (Fin n)} (girth : girthFive G)
    (apart : ∀ p q, G.Adj p q → p ∉ A) (degree : ∀ u ∈ S, (G.neighborFinset u).card=3)
    (ind : independent G S) (clear : ∀ i ∈ S, i ∉ A)
    (v : Fin 5 ↪ Fin n) (inside : ∀ i, v i ∈ S) :
    ∀ i j : Fin 17, i ≠ j → ∃ t, t ∉ S ∧ t ∉ A ∧ (∃ a ∈ S, G.Adj a t) ∧
      graphFun G A (mark (insert t ((tag i).map v))) ≠ graphFun G A (mark (insert t ((tag j).map v))) := by
  have within (s : Finset (Fin 5)) : s.map v ⊆ S := by
    intro y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact inside b
  have cmp (i j : Fin 17) (u : Fin 5) (hu : u ∈ tag i) (nu : u ∉ tag j) (tiny : (tag j).card ≤ 2) :=
    distinguish G A (u := v u) girth apart (degree _ (inside u)) ind clear
       (within (tag i)) (within (tag j)) (Finset.mem_map.mpr ⟨u,hu,rfl⟩)
       (by intro h; obtain ⟨w,hw,e⟩ := Finset.mem_map.mp h; exact nu ((v.injective e) ▸ hw))
       (by simpa using tiny)
  intro i j ij
  rcases tagPair i j ij with ⟨u,hu,nu,hc⟩ | ⟨u,hu,nu,hc⟩
  · obtain ⟨t,ts,ta,ut,h1,h2⟩ := cmp i j u hu nu hc
    exact ⟨t,ts,ta,⟨v u,inside u,ut⟩,by rw [h1,h2]; decide⟩
  · obtain ⟨t,ts,ta,ut,h1,h2⟩ := cmp j i u hu nu hc
    exact ⟨t,ts,ta,⟨v u,inside u,ut⟩,by rw [h1,h2]; decide⟩

theorem fiveBitFloor {m : ℕ} (code : Fin 17 → Fin m → Bool)
    (inj : Function.Injective code) : 5 ≤ m := by
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool] at h
  by_contra hyp
  have hm : m ≤ 4 := by omega
  interval_cases m <;> norm_num at h
open Cut

private lemma rawAt (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

/-- Five independent finished primary inputs require five live bits when their
    neighbors first enter the computation after this cut. Q may include raw pins. -/
theorem cleanFive {S : Finset (Fin n)} (girth : girthFive G)
    (apart : ∀ p q, G.Adj p q → p ∉ A) (degree : ∀ u ∈ S, (G.neighborFinset u).card = 3)
    (ind : independent G S) (clear : ∀ i ∈ S, i ∉ A)
    (v : Fin 5 ↪ Fin n) (inside : ∀ i, v i ∈ S)
    (pre post : List Gate) (output : ℕ) (Q : Finset ℕ)
    (computes : circuitFun n (Circuit.mk (pre ++ post) output) = graphFun G A)
    (early : ∀ a ∈ S, ∀ t, G.Adj a t → ∀ g ∈ pre, t.val ∉ g.inputs)
    (coded : ∀ a ∈ S, ∀ t, G.Adj a t → t.val ∉ Q)
    (finished : ∀ u ∈ S, observed post output u.val → u.val ∈ Q)
    (exhaust : ∀ i, observed post output i → n ≤ i → i < n + pre.length → i ∈ Q) :
    5 ≤ Q.card := by
  let T := {t : Fin n // ∃ a ∈ S, G.Adj a t}
  let rows (i : Fin 17) := (tag i).map v
  let bare (i : Fin 17) := List.ofFn (mark (rows i))
  let test (i : Fin 17) (t : T) := List.ofFn (mark (insert t.val (rows i)))
  let code (i : Fin 17) (q : Q) := (run pre (bare i)).getD q.val false
  have inj : Function.Injective code := by
    intro i j eq
    by_contra ne
    obtain ⟨z,_,_,wz,ij⟩ := fiveRows G A girth apart degree ind clear v inside i j ne
    let t : T := ⟨z,wz⟩
    have sep (i : Fin 17) (t : T) (k : ℕ) (hk : k < n) (away : k ≠ t.val.val) :
        (test i t).getD k false = (bare i).getD k false := by
      change (List.ofFn _).getD (⟨k,hk⟩ : Fin n).val false = (List.ofFn _).getD (⟨k,hk⟩ : Fin n).val false
      rw [rawAt,rawAt]
      have nz : (⟨k,hk⟩ : Fin n) ≠ t.val := fun h => away (congrArg Fin.val h)
      simp [mark,nz]
    have hh := profile pre post output n test bare Q (by simp [test]) (by simp [bare])
      (by
        intro r h g hg k hk kn
        apply sep _ _ _ kn
        obtain ⟨a,ha,adj⟩ := h.property
        intro e
        exact early a ha h.val adj g hg (e ▸ hk))
      (by
        intro r h k hk kn
        apply sep _ _ _ kn
        obtain ⟨a,ha,adj⟩ := h.property
        intro e
        exact coded a ha h.val adj (e ▸ hk))
      (by
        intro r s h k obs no kn
        let u : Fin n := ⟨k,kn⟩
        have ns : u ∉ S := fun yes => no (finished u yes obs)
        have off (i : Fin 17) : u ∉ rows i := by
          intro mem
          obtain ⟨j,_,he⟩ := Finset.mem_map.mp mem
          exact ns (he ▸ inside j)
        change (List.ofFn _).getD u.val false = (List.ofFn _).getD u.val false
        rw [rawAt,rawAt]
        simp [mark,off])
      exhaust i j eq t
    change circuitFun n (Circuit.mk (pre ++ post) output) _ = circuitFun n (Circuit.mk (pre ++ post) output) _ at hh
    rw [computes] at hh
    exact ij hh
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at h
  by_contra lt
  have small : Q.card ≤ 4 := by omega
  have limit : 2 ^ Q.card ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) small
  omega

end PEqualNP.Outside.L_meta_8259_aux.Geometry
