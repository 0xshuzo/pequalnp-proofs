import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8259
namespace Sole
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

/-- Every independent, unmarked pattern on fewer than degree(u) other coordinates
occurs on a negative board at which insertion of u changes the graph function. -/
theorem pivot_extension (hg : girthFive G) (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S T : Finset (Fin n)) (absent : u ∉ S) (inside : T ⊆ S)
    (room : S.card < (G.neighborFinset u).card) (off : ∀ w ∈ T, w ∉ A)
    (ind : independent G T) :
    ∃ I : Finset (Fin n), u ∉ I ∧ (∀ w ∈ S, w ∈ I ↔ w ∈ T) ∧
      graphFun G A (mark I) = false ∧ graphFun G A (mark (insert u I)) = true := by
  classical
  let ban (w : Fin n) : Finset (Fin n) :=
    if w ∈ T then (G.neighborFinset u) ∩ G.neighborFinset w else {w}
  have cap (w) (hw : w ∈ S) : (ban w).card ≤ 1 := by
    by_cases h : w ∈ T
    · simpa [ban,h] using common_one G hg (show u ≠ w from fun e => absent (e ▸ hw))
    · simp [ban,h]
  have bill : (S.biUnion ban).card ≤ S.card := calc
    _ ≤ ∑ w ∈ S, (ban w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum cap
    _ = _ := by simp
  have gap : ¬ G.neighborFinset u ⊆ S.biUnion ban := by
    intro sub
    exact (Nat.not_le_of_gt room) ((Finset.card_le_card sub).trans bill)
  obtain ⟨t,tn,free⟩ : ∃ t ∈ G.neighborFinset u, t ∉ S.biUnion ban := by
    by_contra! h
    exact gap h
  have ut := (G.mem_neighborFinset _ _).mp tn
  have avoid (w) (hw : w ∈ S) : t ∉ ban w :=
    fun b => free (Finset.mem_biUnion.mpr ⟨w,hw,b⟩)
  have uncoupled (w) (hw : w ∈ T) : ¬G.Adj w t := by
    intro wt
    exact avoid w (inside hw) (by simp only [ban,if_pos hw,Finset.mem_inter]; exact ⟨tn,(G.mem_neighborFinset _ _).mpr wt⟩)
  have matchT (w) (hw : w ∈ S) : w ∈ insert t T ↔ w ∈ T := by
    constructor
    · intro hm
      rcases Finset.mem_insert.mp hm with rfl|h
      · by_contra h
        exact avoid _ hw (by simp [ban,h])
      · exact h
    · exact Finset.mem_insert_of_mem
  refine ⟨insert t T,?_,matchT,?_,on_edge G A ut _ (by simp) (by simp)⟩
  · intro h
    rcases Finset.mem_insert.mp h with eq|h
    · exact ut.ne eq
    · exact absent (inside h)
  · apply Bool.eq_false_iff.mpr
    intro on
    rcases (mark_true G A _).mp on with ⟨x,xa,hx⟩|⟨x,y,xy,hx,hy⟩
    · rcases Finset.mem_insert.mp hx with rfl|h
      · exact apart _ _ ut.symm xa
      · exact off _ h xa
    · rcases Finset.mem_insert.mp hx with ex|xx <;> rcases Finset.mem_insert.mp hy with ey|yy
      · exact xy.ne (ex.trans ey.symm)
      · exact uncoupled _ yy (ex ▸ xy.symm)
      · exact uncoupled _ xx (ey ▸ xy)
      · exact ind _ xx _ yy xy

end Sole
end PEqualNP.Outside.L_meta_8259
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

def pivotalTrace (u : Fin n) (S T : Finset (Fin n)) : Prop :=
  ∃ I : Finset (Fin n), u∉I ∧ I∩S=T ∧ graphFun G A (mark I)=false ∧
    graphFun G A (mark (insert u I))=true

/-- D comprises selected direct neighbors, E selected second neighbors.
Every second-neighbor representative has a private arm. -/
theorem trace_of_mixed (u : Fin n) (S D E T : Finset (Fin n))
    (sx : S = D ∪ E) (direct : ∀ t∈D, G.Adj u t) (off : ∀ w∈S,w∉A)
    (apart : ∀ i j,G.Adj i j → i∉A) (absent : u∉S) (ind : independent G S)
    (privateArm : ∀ w∈E, ∃ t, G.Adj u t ∧ t∉S ∧
        ∀ v∈S, G.Adj t v → v=w)
    (ts : T⊆S) (ne : T≠E) : pivotalTrace G A u S T := by
  classical
  by_cases used : ∃ t∈T,t∈D
  · obtain ⟨t,tT,tD⟩ := used
    refine ⟨T,fun h => absent (ts h),Finset.inter_eq_left.mpr ts,?_,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro yes
      rcases (mark_true G A T).mp yes with ⟨w,wa,tw⟩|⟨x,y,xy,tx,ty⟩
      · exact off w (ts tw) wa
      · exact ind x (ts tx) y (ts ty) xy
    · exact on_edge G A (direct _ tD) _ (by simp) (by simp [tT])
  · have te : T⊆E := by
      intro w hw
      have inside := ts hw
      rw [sx,Finset.mem_union] at inside
      exact inside.resolve_left (fun h => used ⟨w,hw,h⟩)
    have missing : ∃ w∈E,w∉T := by
      by_contra! h
      exact ne (Finset.Subset.antisymm te h)
    obtain ⟨w,we,wt⟩ := missing
    obtain ⟨t,ut,mt,unique⟩ := privateArm w we
    refine ⟨insert t T,?_,?_,?_,on_edge G A ut _ (by simp) (by simp)⟩
    · rintro h
      rcases Finset.mem_insert.mp h with e|h
      · exact ut.ne e
      · exact absent (ts h)
    · ext v
      by_cases vv : v=t
      · subst v
        have tm : t∉T := fun h => mt (ts h)
        simp [tm,mt]
      · simp only [Finset.mem_inter,Finset.mem_insert,vv,false_or]
        exact ⟨And.left,fun hv=>⟨hv,ts hv⟩⟩
    · apply Bool.eq_false_iff.mpr
      intro yes
      rcases (mark_true G A _).mp yes with ⟨v,va,hv⟩|⟨i,j,ij,hi,hj⟩
      · rcases Finset.mem_insert.mp hv with rfl|member
        · exact apart _ _ ut.symm va
        · exact off v (ts member) va
      · rcases Finset.mem_insert.mp hi with rfl|ii <;> rcases Finset.mem_insert.mp hj with rfl|jj
        · exact G.loopless.irrefl _ ij
        · exact wt ((unique _ (ts jj) ij) ▸ jj)
        · exact wt ((unique _ (ts ii) ij.symm) ▸ ii)
        · exact ind i (ts ii) j (ts jj) ij

theorem no_exceptional_trace (u : Fin n) (D E S : Finset (Fin n)) (uoff : u∉A)
    (dS : D⊆S) (eS : E⊆S) (apartDE : Disjoint D E)
    (covers : ∀ t, G.Adj u t → t∈D ∨ ∃ w∈E, G.Adj t w) :
    ¬pivotalTrace G A u S E := by
  rintro ⟨I,ui,trace,lo,hi⟩
  have neg : ¬graphFun G A (mark I)=true := by rw [lo];decide
  have deny (t : Fin n) (ut : G.Adj u t) (ti : t∈I) : False := by
    rcases covers t ut with td|⟨w,we,tw⟩
    · have h : t∈I∩S := Finset.mem_inter.mpr ⟨ti,dS td⟩
      rw [trace] at h
      exact Finset.disjoint_left.mp apartDE td h
    · have h : w∈I∩S := trace ▸ we
      exact neg (on_edge G A tw I ti (Finset.mem_inter.mp h).1)
  rcases (mark_true G A _).mp hi with ⟨w,wa,wi⟩|⟨i,j,ij,ii,jj⟩
  · rcases Finset.mem_insert.mp wi with rfl|wi
    · exact uoff wa
    · exact neg ((mark_true G A _).mpr (Or.inl ⟨w,wa,wi⟩))
  · rcases Finset.mem_insert.mp ii with rfl|ii <;> rcases Finset.mem_insert.mp jj with rfl|jj
    · exact G.loopless.irrefl _ ij
    · exact deny _ ij jj
    · exact deny _ ij.symm ii
    · exact neg (on_edge G A ij I ii jj)

/-- A single exceptional assignment of an antitone slice can only be at a
Boolean lattice endpoint: lower for a spurious true, upper for a spurious false. -/
theorem endpoint_only {V : Type} [DecidableEq V] (S E : Finset V)
    (H : Bool → Finset V → Bool)
    (anti : ∀ b X Y, X⊆Y → H b Y=true → H b X=true)
    (fixed : ∀ T⊆S,T≠E → ∀ b,H b T=b) :
    (E≠∅ → ∀ T⊆S,H false T=false) ∧ (E≠S → ∀ T⊆S,H true T=true) := by
  constructor
  · intro nonempty T _
    have empty := fixed ∅ (Finset.empty_subset _) (Ne.symm nonempty) false
    cases ex : H false T with
    | false => rfl
    | true => have h := anti false ∅ T (Finset.empty_subset _) ex;rw [empty] at h;contradiction
  · intro proper T ts
    exact anti true T S ts (fixed S (fun _ x=>x) (Ne.symm proper) true)

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} {G : SimpleGraph (Fin n)}
def girthSix (G : SimpleGraph (Fin n)) := ∀ u (p : G.Walk u u),p.IsCycle → 6≤p.length
def Rep (u t v : Fin n) : Prop := v=t ∨ (v≠u ∧ G.Adj t v)

lemma pentagon (hg : girthSix G) {u t a b s : Fin n} (ut : G.Adj u t) (ta : G.Adj t a)
    (ab : G.Adj a b) (bs : G.Adj b s) (su : G.Adj s u)
    (ua : u≠a) (ub : u≠b) (tb : t≠b) (ts : t≠s) (ax : a≠s) : False := by
  let p := Walk.cons ut (Walk.cons ta (Walk.cons ab (Walk.cons bs (Walk.cons su Walk.nil))))
  have cycle : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have h1 := ut.ne
    have h2 := ta.ne
    have h3 := ab.ne
    have h4 := bs.ne
    have h5 := su.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,h1,h2,h3,h4,h5,ua,ub,tb,ts,ax,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm ua,Ne.symm ub,
      Ne.symm tb,Ne.symm ts,Ne.symm ax]
  have bound := hg u p cycle
  simp [p] at bound

lemma separated (hg : girthSix G) {u t s a b : Fin n} (ut : G.Adj u t) (us : G.Adj u s)
    (ts : t≠s) (ra : Rep (G:=G) u t a) (rb : Rep (G:=G) u s b) :
    a≠b ∧ ¬G.Adj a b := by
  have five : girthFive G := fun v p h => by have := hg v p h; omega
  have apart : ¬G.Adj t s := fun h=>triangle five ut h us.symm
  rcases ra with rfl|⟨au,ta⟩ <;> rcases rb with rfl|⟨bu,sb⟩
  · exact ⟨ts,apart⟩
  · refine ⟨fun eq=>apart (eq.symm ▸ sb.symm),fun tb=>square five ut tb sb.symm us.symm bu.symm ts⟩
  · refine ⟨fun eq=>apart (eq ▸ ta),fun ax=>square five ut ta ax us.symm au.symm ts⟩
  · have ax : a≠s := fun e=>apart (e ▸ ta)
    have tb : t≠b := fun e=>apart (e.symm ▸ sb.symm)
    exact ⟨fun eq=>square five ut ta (eq.symm ▸ sb.symm) us.symm au.symm ts,
      fun ab=>pentagon hg ut ta ab sb.symm us.symm au.symm bu.symm tb ts ax⟩

theorem actual_rep_geometry (hg : girthSix G) (u : Fin n) (f : Fin n → Fin n)
    (rep : ∀ t,G.Adj u t → Rep (G:=G) u t (f t))
    (S : Finset (Fin n)) (span : ∀ x,x∈S ↔ ∃ t,G.Adj u t ∧ f t=x) :
    independent G S ∧ ∀ w∈S, ¬G.Adj u w →
      ∃ t,G.Adj u t ∧ t∉S ∧ ∀ v∈S,G.Adj t v → v=w := by
  constructor
  · intro a ha b hb ab
    obtain ⟨t,ut,rfl⟩ := (span _).mp ha
    obtain ⟨s,us,rfl⟩ := (span _).mp hb
    by_cases eq : t=s
    · subst s; exact ab.ne rfl
    · exact (separated hg ut us eq (rep _ ut) (rep _ us)).2 ab
  · intro w hw off
    obtain ⟨t,ut,rfl⟩ := (span _).mp hw
    refine ⟨t,ut,?_,?_⟩
    · intro tt
      obtain ⟨s,us,fs⟩ := (span _).mp tt
      by_cases eq : t=s
      · subst s;exact off (fs.symm ▸ ut)
      · exact (separated hg ut us eq (Or.inl rfl) (rep _ us)).1 fs.symm
    · intro v hv tv
      obtain ⟨s,us,rfl⟩ := (span _).mp hv
      by_cases eq : t=s
      · subst s;rfl
      · exact ((separated hg ut us eq (Or.inl rfl) (rep _ us)).2 tv).elim

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem exact_traces (hg : girthSix G) (apart : ∀ i j,G.Adj i j → i∉A) (u : Fin n) (uoff : u∉A)
    (f : Fin n → Fin n) (rep : ∀ t,G.Adj u t → Rep (G:=G) u t (f t))
    (S : Finset (Fin n)) (span : ∀ x,x∈S ↔ ∃ t,G.Adj u t ∧ f t=x)
    (T : Finset (Fin n)) (ts : T⊆S) :
    pivotalTrace G A u S T ↔ T≠S.filter (fun t=>¬G.Adj u t) := by
  classical
  let D := S.filter (fun t=>G.Adj u t)
  let E := S.filter (fun t=>¬G.Adj u t)
  have covers (t : Fin n) (ut : G.Adj u t) : t∈D ∨ ∃ w∈E,G.Adj t w := by
    have mem : f t∈S := (span _).mpr ⟨t,ut,rfl⟩
    rcases rep _ ut with eq|⟨fu,tf⟩
    · left
      exact Finset.mem_filter.mpr ⟨eq ▸ mem,ut⟩
    · have deny : ¬G.Adj u (f t) := fun adj=>triangle (fun v p h=>by have := hg v p h;omega) ut tf adj.symm
      exact Or.inr ⟨f t,Finset.mem_filter.mpr ⟨mem,deny⟩,tf⟩
  have separate : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro w dw ew
    exact (Finset.mem_filter.mp ew).2 (Finset.mem_filter.mp dw).2
  have geom := actual_rep_geometry hg u f rep S span
  have avoid (w : Fin n) (ws : w∈S) : w≠u ∧ w∉A := by
    obtain ⟨t,ut,rfl⟩ := (span _).mp ws
    rcases rep _ ut with eq|⟨off,adj⟩
    · rw [eq];exact ⟨ut.ne.symm,apart _ _ ut.symm⟩
    · exact ⟨off,apart _ _ adj.symm⟩
  change pivotalTrace G A u S T ↔ T≠E
  constructor
  · intro pit eq
    exact no_exceptional_trace G A u D E S uoff (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      separate covers (eq ▸ pit)
  · intro ne
    apply trace_of_mixed G A u S D E T _ (fun t ht=>(Finset.mem_filter.mp ht).2)
      (fun t ht=>(avoid t ht).2) apart (fun h=>(avoid u h).1 rfl) geom.1 _ ts ne
    · ext t
      simp only [D,E,Finset.mem_union,Finset.mem_filter]
      by_cases h : G.Adj u t <;> simp [h]
    · intro w we
      obtain ⟨ws,off⟩ := Finset.mem_filter.mp we
      exact geom.2 w ws off

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem span_of_hits (hg : girthSix G) (u : Fin n) (S : Finset (Fin n))
    (small : S.card ≤ (G.neighborFinset u).card)
    (hit : ∀ t,G.Adj u t → ∃ w∈S,Rep (G:=G) u t w) :
    ∃ f : Fin n → Fin n,(∀ t,G.Adj u t → Rep (G:=G) u t (f t)) ∧
      ∀ w,w∈S ↔ ∃ t,G.Adj u t ∧ f t=w := by
  classical
  let f (t : Fin n) : Fin n := if h : G.Adj u t then (hit t h).choose else u
  have prop (t : Fin n) (ht : G.Adj u t) : f t∈S ∧ Rep (G:=G) u t (f t) := by
    simpa [f,ht] using (hit t ht).choose_spec
  refine ⟨f,fun t ht=>(prop t ht).2,?_⟩
  let N := G.neighborFinset u
  have mem (t : Fin n) : t∈N ↔ G.Adj u t := G.mem_neighborFinset u t
  have sub : N.image f ⊆ S := by
    intro w hw
    obtain ⟨t,tm,rfl⟩ := Finset.mem_image.mp hw
    exact (prop t ((mem t).mp tm)).1
  have injection : Set.InjOn f (↑N) := by
    intro t ht s hs same
    by_contra diff
    have ut := (mem t).mp ht
    have us := (mem s).mp hs
    exact (separated hg ut us diff (prop t ut).2 (prop s us).2).1 same
  have eqsize : (N.image f).card=N.card := Finset.card_image_iff.mpr injection
  have eq : N.image f=S := Finset.eq_of_subset_of_card_le sub (by rw [eqsize];exact small)
  intro w
  rw [←eq,Finset.mem_image]
  constructor
  · rintro ⟨t,tm,yes⟩;exact ⟨t,(mem t).mp tm,yes⟩
  · rintro ⟨t,ut,yes⟩;exact ⟨t,(mem t).mpr ut,yes⟩

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem fixed_except (u : Fin n) (S : Finset (Fin n)) (absent : u∉S)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J)=H (mark J u) (J∩S))
    (piv : ∀ I : Finset (Fin n),u∉I → graphFun G A (mark I)=false →
      graphFun G A (mark (insert u I))=true → R (mark I)=false ∧ R (mark (insert u I))=true)
    (T : Finset (Fin n)) (hit : pivotalTrace G A u S T) : ∀ b,H b T=b := by
  obtain ⟨I,ui,trace,lo,hi⟩ := hit
  obtain ⟨off,on⟩ := piv I ui lo hi
  have inserted : insert u I∩S=T := by
    rw [←trace]
    ext x;by_cases eq : x=u
    · subst x;simp [absent]
    · simp [eq]
  rw [support,trace] at off
  rw [support,inserted] at on
  simp only [mark,decide_eq_false ui,Finset.mem_insert_self,decide_true] at off on
  intro b;cases b <;> assumption

theorem antitone_support (u : Fin n) (S : Finset (Fin n)) (absent : u∉S)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J)=H (mark J u) (J∩S))
    (anti : ∀ x y : Fin n→Bool, x u=y u → (∀ i,i≠u → x i=true → y i=true) → R y=true → R x=true) :
    ∀ b X Y,X⊆S → Y⊆S → X⊆Y → H b Y=true → H b X=true := by
  intro b X Y xs ys xy
  have noX : u∉X := fun h=>absent (xs h)
  have noY : u∉Y := fun h=>absent (ys h)
  cases b with
  | false =>
    have h := anti (mark X) (mark Y) (by simp [mark,noX,noY])
      (by intro i ne;simpa [mark] using (show i∈X → i∈Y from fun h=>xy h))
    rw [support,support,Finset.inter_eq_left.mpr xs,Finset.inter_eq_left.mpr ys] at h
    simpa [mark,noX,noY] using h
  | true =>
    have h := anti (mark (insert u X)) (mark (insert u Y)) (by simp [mark])
      (by intro i ne;simpa [mark,ne] using (show i∈X → i∈Y from fun h=>xy h))
    have same (B : Finset (Fin n)) (bs : B⊆S) : insert u B∩S=B := by
      ext w
      by_cases e : w=u
      · subst w
        have no : u∉B := fun h=>absent (bs h)
        simp [no,absent]
      · simp only [Finset.mem_inter,Finset.mem_insert,e,false_or]
        exact ⟨And.left,fun h=>⟨h,bs h⟩⟩
    rw [support,support,same X xs,same Y ys] at h
    simpa [mark] using h

end PEqualNP.Outside.L_meta_8259.Sole
