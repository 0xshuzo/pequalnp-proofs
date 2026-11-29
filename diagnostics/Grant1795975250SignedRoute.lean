import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4123
open PEqualNP.MetaComplexity
noncomputable section

theorem geometry {n : Nat} (H : SimpleGraph (Fin n))
    (girth : ∀ u (w : H.Walk u u), w.IsCycle → 5 ≤ w.length)
    (D : Finset (Fin n))
    (apart : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ w : H.Walk u v, 3 < w.length) :
    let bad (v w i : Fin n) := (H.Adj v i ∨ H.Adj w i) ∧ i ≠ v ∧ i ≠ w
    (∀ a b v w, H.Adj a b → v = w ∨ H.Adj v w → ¬(bad v w a ∧ bad v w b)) ∧
    (∀ v w, v = w ∨ H.Adj v w → ∀ u∈D, ∀ t∈D, bad v w u → bad v w t → u=t) := by
  dsimp only
  have legal {a b v w : Fin n} (ab : H.Adj a b) (vw : v = w ∨ H.Adj v w) :
      ¬ ((H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w) ∨
      ¬ ((H.Adj v b ∨ H.Adj w b) ∧ b ≠ v ∧ b ≠ w) := by
    have triangle {p z u : Fin n} (pz : H.Adj p z) (pu : H.Adj p u) (zu : H.Adj z u) : False := by
      let t : H.Walk p p := .cons pz (.cons zu (.cons pu.symm .nil))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, zu.ne, pz.ne.symm, pu.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    have square {p z i j : Fin n} (pz : p ≠ z) (ij : i ≠ j)
        (pi : H.Adj p i) (zi : H.Adj z i) (pj : H.Adj p j) (zj : H.Adj z j) : False := by
      let t : H.Walk p p := .cons pi (.cons zi.symm (.cons zj (.cons pj.symm .nil)))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, pz.symm, ij, zi.ne.symm, pi.ne.symm, zj.ne, pj.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    by_cases badA : (H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w
    · right
      obtain ⟨ha,av,aw⟩ := badA
      rintro ⟨hb,bv,bw⟩
      rcases vw with rfl | vw
      · exact triangle ((ha.elim id id)) ((hb.elim id id)) ab
      · rcases ha with va | wa <;> rcases hb with vb | wb
        · exact triangle va vb ab
        · exact square bv.symm aw va ab.symm vw wb.symm
        · exact square bw.symm av wa ab.symm vw.symm vb.symm
        · exact triangle wa wb ab
    · exact Or.inl badA

  refine ⟨?_,?_⟩
  · intro a b v w ab vw h
    exact (legal ab vw).elim (fun q => q h.1) (fun q => q h.2)
  · rintro v w vw u hu t ht ⟨ua, _⟩ ⟨ta, _⟩
    by_contra ne
    have bad (p : H.Walk u t) (l : p.length ≤ 3) : False := (Nat.not_lt_of_ge l) (apart u hu t ht ne p)
    rcases vw with rfl | vw
    · have vu := ua.elim id id
      have vt := ta.elim id id
      exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
    · rcases ua with vu|wu <;> rcases ta with vt|wt
      · exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
      · exact bad (.cons vu.symm (.cons vw (.cons wt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons vw.symm (.cons vt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons wt .nil)) (by simp)


theorem route_signed : ∀ (n m : ℕ) (H : SimpleGraph (Fin n)) (_z : Fin n) (f : (Fin n → Bool) → Bool),
  (∀ u (w : H.Walk u u), w.IsCycle → 5 ≤ w.length) → (∀ x, f x = true ↔ ∃ a b, H.Adj a b ∧ x a = true ∧ x b = true) →
  (∃ (D : Finset (Fin n)) (h : (Fin n → Bool) → Bool) (k : ℕ)
    (A B : Fin k → (Fin n → Bool) → Bool) (p : Fin k → ℕ) (b : Fin k → Bool)
    (F : Fin k → Finset (Fin n)),
    IsLiteralPartition n h k A B p b ∧
    (∀ x, h x = f x ∨ h x = true ∧ ∃ u ∈ D, ∃ w ∈ D, u ≠ w ∧ x u = true ∧ x w = true) ∧
    (∀ j, b j = false → ∃ v ∈ D, p j = v.val) ∧
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ w : H.Walk u v, 3 < w.length) ∧
    (∀ j, b j = true → ∀ v ∈ D, v ∉ F j → ∀ a c, H.Adj a c →
      let x := fun i : Fin n => i == a || i == c
      A j (Function.update x v true) = A j x) ∧
    (∑ j : {j : Fin k // b j = true}, (1 + (F j.val).card)) ≤ m) → ∃ (R S : Fin m → Fin n → Fin n → Prop) (label : Fin m → Fin n),
    ∀ a b c d, H.Adj a b → c = d ∨ H.Adj c d →
      (∃! j, R j a b ∧ S j c d) ∧
      ∀ j, R j a b → S j c d → (label j = a ∨ label j = b) ∧
        ¬ ((H.Adj c (label j) ∨ H.Adj d (label j)) ∧ label j ≠ c ∧ label j ≠ d) := by
  classical
  intro n m H z f girth spec supplied
  obtain ⟨D,h,k,A,B,p,b,F,part,extra,minus,apart,stable,price⟩ := supplied
  obtain ⟨_,_,lit,un⟩ := part
  let bad (c d i : Fin n) := (H.Adj c i ∨ H.Adj d i) ∧ i≠c ∧ i≠d
  let y (c d i : Fin n) := decide (bad c d i)
  let x (a c i : Fin n) := i == a || i == c
  have geom := geometry H girth D apart
  let pick (c d : Fin n) : Option (Fin n) :=
    if h : ∃ v∈D, bad c d v then some (Classical.choose h) else none
  have chosen {c d v} (e : pick c d = some v) : v∈D ∧ bad c d v := by
    unfold pick at e
    split at e
    next yes => cases e; exact Classical.choose_spec yes
    next => contradiction
  have missing {c d} (e : pick c d = none) : ∀ v∈D, ¬ bad c d v := by
    unfold pick at e
    split at e
    next => contradiction
    next no => intro v hv h; exact no ⟨v,hv,h⟩
  let upd (x : Fin n → Bool) : Option (Fin n) → Fin n → Bool
    | none => x
    | some u => Function.update x u true
  have keeps (x0 : Fin n → Bool) (r : Option (Fin n)) (i : Fin n) (hi : x0 i=true) :
      upd x0 r i=true := by
    cases r with
    | none => exact hi
    | some u => by_cases e : i=u <;> simp [upd,Function.update,e,hi]
  have rpos (a b0 : Fin n) (ab : H.Adj a b0) (r : Option (Fin n)) : h (upd (x a b0) r)=true := by
    rcases extra (upd (x a b0) r) with eq|ok
    · rw [eq]; apply (spec _).mpr; exact ⟨a,b0,ab,keeps _ _ _ (by simp [x]),keeps _ _ _ (by simp [x])⟩
    · exact ok.1
  have cneg (c d : Fin n) (cd : c=d ∨ H.Adj c d) : h (y c d)=false := by
    cases e : h (y c d) with
    | false => rfl
    | true =>
      rcases extra (y c d) with eq|badcase
      · have yes : f (y c d) = true := eq.symm.trans e
        obtain ⟨i,j,ij,ii,jj⟩ := (spec _).mp yes
        exact False.elim (geom.1 i j c d ij cd ⟨of_decide_eq_true ii,of_decide_eq_true jj⟩)
      · obtain ⟨_,i,hi,j,hj,ne,ii,jj⟩ := badcase
        exact False.elim (ne (geom.2 c d cd i hi j hj (of_decide_eq_true ii) (of_decide_eq_true jj)))
  have route (a b0 c d : Fin n) (cd : c=d ∨ H.Adj c d) (j : Fin k)
      (aa : A j (upd (x a b0) (pick c d)) = true) (bb : B j (y c d)=true) :
      b j=true ∧ ∃ i : Fin n, p j=i.val ∧ (i=a ∨ i=b0) ∧ ¬ bad c d i := by
    obtain ⟨i,pi,xi,yi⟩ := lit j _ _ aa bb
    cases bit : b j with
    | false =>
      obtain ⟨v,vd,pv⟩ := minus j bit
      have iv : i=v := Fin.ext (pi.symm.trans pv)
      subst v
      have iy : bad c d i := of_decide_eq_true (Bool.eq_true_of_ne_false (bit ▸ yi))
      cases pickeq : pick c d with
      | none => exact False.elim ((missing pickeq) i vd iy)
      | some u =>
        have uq := chosen pickeq
        have iu := geom.2 c d cd i vd u uq.1 iy uq.2
        simp [pickeq,upd,iu,bit] at xi
    | true =>
      have iy : ¬bad c d i := of_decide_eq_false (Bool.eq_false_of_ne_true (bit ▸ yi))
      refine ⟨rfl,i,pi,?_,iy⟩
      have orig : x a b0 i=true := by
        cases pickeq : pick c d with
        | none => simpa [pickeq,upd,bit] using xi
        | some u =>
          have ne : i≠u := fun hi => iy (hi.symm ▸ (chosen pickeq).2)
          simpa [pickeq,upd,Function.update,ne,bit] using xi
      simpa [x] using orig
  let Pos := {j : Fin k // b j = true}
  let I := (j : Pos) × Option (↥(F j.val))
  let tag (j : Pos) (r : Option (Fin n)) : Option (↥(F j.val)) := do
    let u ← r
    if hu : u ∈ F j.val then some ⟨u,hu⟩ else none
  let key (j : Pos) (t : Option (↥(F j.val))) : Option (Fin n) := t.map Subtype.val
  have eqA (j : Pos) (a b0 : Fin n) (ab : H.Adj a b0) (c d : Fin n) :
      A j.val (upd (x a b0) (key j (tag j (pick c d)))) = A j.val (upd (x a b0) (pick c d)) := by
    cases e : pick c d with
    | none => rfl
    | some v =>
      by_cases hv : v∈F j.val
      · simp [tag,key,hv]
      · simpa [tag,key,hv,upd,x] using (stable j.val j.property v (chosen e).1 hv a b0 ab).symm
  let X (i : I) (a b0 : Fin n) := A i.1.val (upd (x a b0) (key i.1 i.2)) = true
  let Y (i : I) (c d : Fin n) := i.2 = tag i.1 (pick c d) ∧ B i.1.val (y c d) = true
  let L (i : I) : Fin n := if h : p i.1.val < n then ⟨p i.1.val,h⟩ else z
  have val {i : I} {a b0 c d : Fin n} (ab : H.Adj a b0) (xx : X i a b0) (yy : Y i c d) :
      A i.1.val (upd (x a b0) (pick c d)) = true := by
    change A i.1.val (upd (x a b0) (key i.1 i.2)) = true at xx
    rw [yy.1,eqA i.1 a b0 ab c d] at xx
    exact xx
  have core (a b0 c d : Fin n) (ab : H.Adj a b0) (cd : c=d ∨ H.Adj c d) :
       (∃! i : I, X i a b0 ∧ Y i c d) ∧ ∀ i, X i a b0 → Y i c d →
         (L i=a ∨ L i=b0) ∧ ¬bad c d (L i) := by
    obtain ⟨j,jp,sole⟩ := un _ _ (rpos a b0 ab (pick c d)) (cneg c d cd)
    obtain ⟨bt,_⟩ := route a b0 c d cd j jp.1 jp.2
    let pos : Pos := ⟨j,bt⟩
    let winner : I := ⟨pos,tag pos (pick c d)⟩
    refine ⟨⟨winner,⟨?_,rfl,jp.2⟩,?_⟩,?_⟩
    · exact (eqA pos a b0 ab c d).trans jp.1
    · rintro ⟨q,r⟩ hqr
      have ident : q.val=j := sole _ ⟨val ab hqr.1 hqr.2,hqr.2.2⟩
      have same : q=pos := Subtype.ext ident
      subst q
      exact congrArg (fun u => (⟨pos,u⟩ : I)) hqr.2.1
    · intro i xx yy
      obtain ⟨_,w,hw,ep,safe⟩ := route a b0 c d cd i.1.val (val ab xx yy) yy.2
      have lt : p i.1.val<n := hw.symm ▸ w.isLt
      have ew : L i=w := Fin.ext (by simp [L,lt,hw])
      simpa only [ew] using And.intro ep safe
  let code := Fintype.equivFin I
  have less : Fintype.card I ≤ m := by
    change Fintype.card ((j : Pos) × Option (↥(F j.val))) ≤ m
    simpa only [Fintype.card_sigma,Fintype.card_option,Fintype.card_coe, Nat.add_comm 1] using price
  let X' (i : Fin m) (a c : Fin n) := ∃ t : i.val < Fintype.card I, X (code.symm ⟨i.val,t⟩) a c
  let Y' (i : Fin m) (a c : Fin n) := ∃ t : i.val < Fintype.card I, Y (code.symm ⟨i.val,t⟩) a c
  let L' (i : Fin m) := if t : i.val < Fintype.card I then L (code.symm ⟨i.val,t⟩) else z
  refine ⟨X',Y',L',?_⟩
  intro a c v w ac vw
  obtain ⟨⟨j,⟨jx,jy⟩,uniq⟩,labels⟩ := core a c v w ac vw
  refine ⟨⟨⟨(code j).val,Nat.lt_of_lt_of_le (code j).isLt less⟩,?_,?_⟩,?_⟩
  · exact ⟨⟨(code j).isLt,by simpa using jx⟩,⟨(code j).isLt,by simpa using jy⟩⟩
  · rintro i ⟨⟨hx,xx⟩,⟨_,yy⟩⟩
    have eq := uniq _ ⟨xx,yy⟩
    exact Fin.ext (congrArg Fin.val ((code.apply_symm_apply ⟨i.val,hx⟩).symm.trans (congrArg code eq)))
  · rintro i ⟨hx,xx⟩ ⟨_,yy⟩
    simpa [L',hx] using labels _ xx yy

end
end PEqualNP.Outside.L_meta_4123
