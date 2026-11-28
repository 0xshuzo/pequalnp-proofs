import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9815.NineCenters
abbrev I := Fin 14
def masks : I → Nat := ![1280, 8832, 8448, 6272, 11264, 5632, 2816, 10, 69, 98, 49, 88, 40, 22]
def edge (v c : I) := (masks v).testBit c.val
def degree (v : I) : Nat := ∑ c : I, if edge v c then 1 else 0
def small : Finset I := {0,2,7,12}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem degreeTable : ∀ v : I, degree v + (if v∈small then 1 else 0) = 3 := by decide +kernel
theorem lowBudget (H : Finset I) : (∑ v∈H, if v∈small then 1 else 0 : Nat) ≤ 4 := by
  have sub : H.filter (fun v => v∈small) ⊆ small := by intro v hv;exact (Finset.mem_filter.mp hv).2
  have count := Finset.card_le_card sub
  have four : small.card = 4 := by decide
  rw [Finset.card_filter,four] at count
  exact count

theorem footprint (H C : Finset I) (left right : I → I)
    (covers : ∀ v∈H, ∀ c, edge v c=true → c∈C ∧ (v=left c ∨ v=right c)) :
    3*H.card ≤ 2*C.card+4 := by
  classical
  have per (c : I) : (∑ v∈H, if edge v c then 1 else 0 : Nat) ≤ if c∈C then 2 else 0 := by
    let F := H.filter (fun v => edge v c=true)
    have card : F.card = ∑ v∈H, if edge v c then 1 else 0 := by rw [Finset.card_filter]
    rw [←card]
    by_cases hc : c∈C
    · rw [if_pos hc]
      have sub : F ⊆ {left c,right c} := by
        intro v mem
        have h := Finset.mem_filter.mp mem
        rcases (covers v h.1 c h.2).2 with eq|eq <;> simp [eq]
      have bound : ({left c,right c}:Finset I).card ≤ 2 := by
        by_cases eq : left c=right c <;> simp [eq]
      exact (Finset.card_le_card sub).trans bound
    · rw [if_neg hc]
      have empty : F=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v mem
        have h := Finset.mem_filter.mp mem
        exact hc (covers v h.1 c h.2).1
      simp [empty]
  have total : (∑ c : I, if c∈C then 2 else 0 : Nat) = C.card*2 := by
    rw [← Finset.sum_filter]
    simp
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => per c)
  rw [total,Finset.sum_comm] at summed
  change (∑ v∈H, degree v) ≤ C.card*2 at summed
  have degs : (∑ v∈H, degree v)+(∑ v∈H, if v∈small then 1 else 0 : Nat)=H.card*3 := by
    rw [←Finset.sum_add_distrib]
    simp only [degreeTable,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have budget := lowBudget H
  omega

/-- A binary suffix with r positions reads at most r+1 distinct input wires.
All distinct first-layer ORs and every retained raw input are counted. -/
theorem eight (H C : Finset I) (left right : I → I) (r : Nat)
    (covers : ∀ v∈H, ∀ c, edge v c=true → c∈C ∧ (v=left c ∨ v=right c))
    (live : 14+C.card ≤ H.card+r+1) (binaryBudget : C.card+r≤23) :
    C.card≤8 := by
  have := footprint H C left right covers
  omega
def shore (v : I) := decide (v.val < 7)
theorem edgeSym : ∀ v c : I, edge v c=edge c v := by decide +kernel
theorem different : ∀ v c : I, edge v c=true → shore v ≠ shore c := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem noFour : ∀ v w c d : I, v ≠ w → edge v c=true → edge w c=true →
    edge v d=true → edge w d=true → c=d := by decide +kernel

def Graph (x : I → Bool) := ∃ a b, edge a b=true ∧ x a=true ∧ x b=true
def Mate (C : Finset I) (l r : I → I) (v w : I) : Prop :=
  ∃ d∈C, (v=l d ∧ w=r d) ∨ (v=r d ∧ w=l d)
instance (C : Finset I) (l r : I → I) (v w : I) : Decidable (Mate C l r v w) := by
  unfold Mate;infer_instance

theorem mateData {C : Finset I} {l r : I → I} {v w : I}
    (proper : ∀ d∈C, l d ≠ r d ∧ edge (l d) d=true ∧ edge (r d) d=true)
    (m : Mate C l r v w) :
    v ≠ w ∧ shore v=shore w ∧ ∃ d∈C, (v=l d ∨ v=r d) ∧ edge v d=true ∧ edge w d=true := by
  obtain ⟨d,hd,casesH⟩ := m
  obtain ⟨ne,hl,hr⟩ := proper d hd
  have same (a b c : Bool) (ac : a≠c) (bc : b≠c) : a=b := by
    cases a <;> cases b <;> cases c <;> simp_all
  have align := same _ _ _ (different _ _ hl) (different _ _ hr)
  rcases casesH with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨ne,align,d,hd,Or.inl rfl,hl,hr⟩
  · exact ⟨Ne.symm ne,align.symm,d,hd,Or.inr rfl,hr,hl⟩

theorem physicalCovers (H C : Finset I) (l r : I → I)
    (proper : ∀ d∈C, l d ≠ r d ∧ edge (l d) d=true ∧ edge (r d) d=true)
    (determines : ∀ x y : I → Bool, (∀ i,i∉H → x i=y i) →
      (∀ d∈C, (x (l d)||x (r d)) = (y (l d)||y (r d))) → (Graph x ↔ Graph y))
    (v : I) (hv : v∈H) (c : I) (ec : edge v c=true) :
    c∈C ∧ (v=l c ∨ v=r c) := by
  classical
  let x : I → Bool := fun i => decide (i=c ∨ Mate C l r v i)
  let y : I → Bool := fun i => if i=v then true else x i
  have kept : ∀ i,i∉H → x i=y i := by
    intro i hi
    have ne : i≠v := fun eq => hi (eq.symm ▸ hv)
    simp [y,ne]
  have same : ∀ d∈C, (x (l d)||x (r d))=(y (l d)||y (r d)) := by
    intro d hd
    have ne := (proper d hd).1
    by_cases vl : l d=v
    · have hit : Mate C l r v (r d) := ⟨d,hd,Or.inl ⟨vl.symm,rfl⟩⟩
      have rv : r d≠v := fun eq => ne (vl.trans eq.symm)
      have hi : x (r d)=true := by simp [x,hit]
      simp [y,vl,rv,hi]
    · by_cases vr : r d=v
      · have hit : Mate C l r v (l d) := ⟨d,hd,Or.inr ⟨vr.symm,rfl⟩⟩
        have hi : x (l d)=true := by simp [x,hit]
        simp [y,vl,vr,hi]
      · simp [y,vl,vr]
  have vc : v ≠ c := fun eq => (different _ _ ec) (congrArg shore eq)
  have yes : Graph y := ⟨v,c,ec,by simp [y],by simp [y,Ne.symm vc,x]⟩
  obtain ⟨a,b,ab,ax,bx⟩ := (determines x y kept same).mpr yes
  change decide (a=c ∨ Mate C l r v a)=true at ax
  change decide (b=c ∨ Mate C l r v b)=true at bx
  have finish (w : I) (mem : Mate C l r v w) (wc : edge w c=true) :
      c∈C ∧ (v=l c ∨ v=r c) := by
    obtain ⟨ne,_,d,hd,atD,vd,wd⟩ := mateData proper mem
    have eq := noFour v w c d ne ec wc vd wd
    simpa [eq] using And.intro hd atD
  rcases of_decide_eq_true ax with ac|am
  · subst a
    rcases of_decide_eq_true bx with bc|bm
    · subst b;exact False.elim ((different _ _ ab) rfl)
    · exact finish b bm ((edgeSym b c).trans ab)
  · rcases of_decide_eq_true bx with bc|bm
    · subst b;exact finish a am ab
    · exact False.elim ((different _ _ ab) ((mateData proper am).2.1.symm.trans (mateData proper bm).2.1))

theorem chargedPhysical (H C : Finset I) (l r : I → I) (k : Nat)
    (good : ∀ d∈C, l d ≠ r d ∧ edge (l d) d=true ∧ edge (r d) d=true)
    (determines : ∀ x y : I → Bool, (∀ i,i∉H → x i=y i) →
      (∀ d∈C,(x (l d)||x (r d))=(y (l d)||y (r d))) → (Graph x ↔ Graph y))
    (live : 14+C.card ≤ H.card+k+1) (budget : C.card+k≤23) : C.card≤8 :=
  eight H C l r k (physicalCovers H C l r good determines) live budget

end PEqualNP.Outside.L_meta_9815.NineCenters
