import PEqualNP.Defs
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

/-- The projection of all increasing boundary edges in input coordinate v
onto any disjoint positive and negative raw pins. -/
theorem boundary_extension (A P Z : Finset (Fin n)) (v : Fin n)
    (iso : ∀ i j, G.Adj i j → i∉A) (vo : v∉A) (vp : v∉P)
    (pa : Disjoint P A) (pz : Disjoint P Z) (ind : ∀ a∈P, ∀ b∈P, ¬G.Adj a b) :
    (∃ x : Fin n → Bool, x v=false ∧ (∀ p∈P, x p=true) ∧ (∀ z∈Z, x z=false) ∧
       graphFun G A x=false ∧ graphFun G A (Function.update x v true)=true) ↔
    ∃ r, G.Adj v r ∧ r∉Z ∧ ∀ p∈P, ¬G.Adj p r := by
  constructor
  · rintro ⟨x,xv,xp,xz,off,on⟩
    have no := Bool.eq_false_iff.mp off
    simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq] at no on
    have ext (r : Fin n) (vr : G.Adj v r) (xr : x r=true) :
        ∃ s, G.Adj v s ∧ s∉Z ∧ ∀ p∈P, ¬G.Adj p s := by
      refine ⟨r,vr,fun rz => ?_,fun p hp pr => no (Or.inr ⟨p,r,pr,xp p hp,xr⟩)⟩
      rw [xz r rz] at xr
      contradiction
    rcases on with ⟨a,ma,xa⟩|⟨a,b,ab,xa,xb⟩
    · have av : a≠v := fun e => vo (e ▸ ma)
      rw [Function.update_of_ne av] at xa
      exact False.elim (no (Or.inl ⟨a,ma,xa⟩))
    · by_cases av : a=v
      · subst a
        rw [Function.update_of_ne ab.ne.symm] at xb
        exact ext b ab xb
      by_cases bv : b=v
      · subst b
        rw [Function.update_of_ne av] at xa
        exact ext a ab.symm xa
      rw [Function.update_of_ne av] at xa
      rw [Function.update_of_ne bv] at xb
      exact False.elim (no (Or.inr ⟨a,b,ab,xa,xb⟩))
  · rintro ⟨r,vr,rz,rfree⟩
    let x : Fin n → Bool := fun i => decide (i=r ∨ i∈P)
    have aron (i : Fin n) : x i=true ↔ i=r ∨ i∈P := by simp [x]
    have xr : x r=true := (aron r).mpr (Or.inl rfl)
    refine ⟨x,by simp [x,vr.ne,vp],fun p hp => (aron p).mpr (Or.inr hp),?_,?_,?_⟩
    · intro z hz
      apply Bool.eq_false_iff.mpr
      intro h
      rcases (aron z).mp h with rfl|hp
      · exact rz hz
      · exact Finset.disjoint_left.mp pz hp hz
    · apply Bool.eq_false_iff.mpr
      simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
      rintro (⟨a,ma,xa⟩|⟨a,b,ab,xa,xb⟩)
      · rcases (aron a).mp xa with rfl|ha
        · exact iso _ _ vr.symm ma
        · exact Finset.disjoint_left.mp pa ha ma
      · rcases (aron a).mp xa with rfl|ha <;> rcases (aron b).mp xb with rfl|hb
        · exact ab.ne rfl
        · exact rfree _ hb ab.symm
        · exact rfree _ ha ab
        · exact ind _ ha _ hb ab
    · simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
      exact Or.inr ⟨v,r,vr,by simp,by simpa [Function.update_of_ne vr.ne.symm] using xr⟩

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
    have ex := (boundary_extension (G:=G) A {c} {a,b} v iso vo (by simp [vc])
      (by simpa using co) (by simp [ac.symm,bc.symm])
      (by intro i hi j hj; simp only [Finset.mem_singleton] at hi hj; subst i;subst j;exact G.loopless.irrefl _)).2
      ⟨r,vr,by simp [ra,rb],by simpa using cr⟩
    obtain ⟨x,xv,xp,xz,off,on⟩ := ex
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
    have up : ({a,b} : Finset (Fin n)).card≤2 := by grind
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
    have up : ({a,b,r} : Finset (Fin n)).card≤3 := by grind
    omega
  have ab : a≠b := by
    rintro rfl
    have up : ({a,a,r} : Finset (Fin n)).card≤2 := by grind
    rw [eq] at count
    omega
  exact ⟨(G.mem_neighborFinset v a).mp (by rw [eq];simp),
    (G.mem_neighborFinset v b).mp (by rw [eq];simp),ab,
    fun vce => triangle wide vce cr vr.symm,r,vr,cr,ra,rb,pin⟩

end Geometry7919
