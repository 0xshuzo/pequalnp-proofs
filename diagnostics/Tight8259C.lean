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
  · have ih := Finset.mem_insert.mp ii
    have jh := Finset.mem_insert.mp jj
    rcases ih with ie|im <;> rcases jh with je|jm
    · exact ij.ne (ie.trans je.symm)
    · exact deny _ (ie ▸ ij) jm
    · exact deny _ (je ▸ ij.symm) im
    · exact neg (on_edge G A ij I im jm)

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
