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
