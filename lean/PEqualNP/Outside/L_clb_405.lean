import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_405

private theorem choose_remove (N s d : Nat) (hd : d ≤ s) (hs : s ≤ N) :
    ((N-d).choose (s-d) : ℚ) ≤ (N.choose s : ℚ) * ((s : ℚ) / N)^d := by
  induction d generalizing N s with
  | zero => simp
  | succ d ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases N with
      | zero => omega
      | succ N =>
        have ds : d ≤ s := by omega
        have sn : s ≤ N := by omega
        have prev := ih N s ds sn
        have ratio : (s : ℚ) / N ≤ ((s+1 : Nat) : ℚ) / (N+1 : Nat) := by
          by_cases z : N=0
          · subst N; have := Nat.eq_zero_of_le_zero sn; subst s; norm_num
          have positive : (0:ℚ)<N := by exact_mod_cast Nat.pos_of_ne_zero z
          apply (div_le_div_iff₀ positive (by positivity)).mpr
          push_cast
          nlinarith [show (s:ℚ) ≤ N by exact_mod_cast sn]
        have step : (N.choose s : ℚ) =
            ((N+1).choose (s+1) : ℚ) * (((s+1 : Nat) : ℚ) / (N+1 : Nat)) := by
          have identity : ((N+1 : Nat) : ℚ) * (N.choose s : ℚ) =
              ((N+1).choose (s+1) : ℚ) * ((s+1 : Nat) : ℚ) := by
            exact_mod_cast Nat.add_one_mul_choose_eq N s
          rw [← mul_div_assoc,eq_div_iff (by positivity)]
          simpa [mul_comm] using identity
        simp only [Nat.succ_sub_succ_eq_sub]
        calc
          ((N-d).choose (s-d):ℚ) ≤ (N.choose s : ℚ) * ((s : ℚ)/N)^d := prev
          _ ≤ (N.choose s : ℚ) * (((s+1 : Nat):ℚ)/(N+1:Nat))^d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio d) (by positivity)
          _ = _ := by rw [step,pow_succ]; ring

private theorem sample_bound {α : Type} [DecidableEq α] (A D : Finset α) (s e : Nat)
    (sub : D ⊆ A) (he : e ≤ D.card) :
    (((A.powersetCard s).filter (D ⊆ ·)).card : ℚ) ≤
      ((A.powersetCard s).card : ℚ) * ((s : ℚ) / A.card)^e := by
  classical
  by_cases enough : s ≤ A.card
  · by_cases small : D.card ≤ s
    · rw [Finset.card_filter_powersetCard_subset D A s sub small,Finset.card_powersetCard]
      apply (choose_remove A.card s D.card small enough).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_of_le_one (by positivity) _ he
      exact div_le_one_of_le₀ (by exact_mod_cast enough) (by positivity)
    · have empty : ((A.powersetCard s).filter (D ⊆ ·)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨ys,dsub⟩ := Finset.mem_filter.mp hy
        exact small ((Finset.card_le_card dsub).trans_eq (Finset.mem_powersetCard.mp ys).2)
      rw [empty]
      simp only [Finset.card_empty,Nat.cast_zero]
      positivity
  · have empty : A.powersetCard s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨sub,eq⟩ := Finset.mem_powersetCard.mp hy
      exact enough (eq ▸ Finset.card_le_card sub)
    simp [empty]

private theorem fiber_count {A B C Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq Y]
    (items : A × B × C → Finset Y) :
    (Finset.univ.filter (fun o : A × B × C × Y => o.2.2.2 ∈ items (o.1,o.2.1,o.2.2.1))).card =
      ∑ h, (items h).card := by
  classical
  let head : A × B × C × Y → A × B × C := fun o => ⟨o.1,o.2.1,o.2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := head) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  rintro ⟨a,b,c⟩ _
  apply Finset.card_bij (fun o _ => o.2.2.2)
  · rintro ⟨a',b',c',y⟩ hy
    simp only [head,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq] at hy
    obtain ⟨mem,rfl,rfl,rfl⟩ := hy
    exact mem
  · rintro ⟨a',b',c',y⟩ hy ⟨a'',b'',c'',z⟩ hz eq
    simp only [head,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq] at hy hz
    obtain ⟨_,rfl,rfl,rfl⟩ := hy
    obtain ⟨_,rfl,rfl,rfl⟩ := hz
    exact congrArg (fun w => (a'',b'',c'',w)) eq
  · intro y hy
    exact ⟨⟨a,b,c,y⟩,by simp [head,hy],rfl⟩


private theorem bg : ∀ (v k : ℕ) (B : Fin 3 → Finset (Fin v)),
  let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
  let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
  let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
    fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
  let backgroundSize : ℕ := v.choose 2 - 3 * k.choose 2;
  IsBlockTriple B → (background B).card = backgroundSize := by
  intro v k B
  dsimp only
  rintro ⟨size, dis⟩
  classical
  let F := (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2
  have incl : F ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact Finset.powersetCard_mono (Finset.subset_univ (B i)) hi
  have pairwise : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun i => (B i).powersetCard 2) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨sub, hcard⟩ := Finset.mem_powersetCard.mp h₁
    have pos : 0 < e.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp pos
    exact Finset.disjoint_left.mp (dis i j hij) (sub ha) ((Finset.mem_powersetCard.mp h₂).1 ha)
  change ((Finset.univ : Finset (Fin v)).powersetCard 2 \ F).card = _
  rw [Finset.card_sdiff_of_subset incl, Finset.card_powersetCard]
  have count : F.card = 3 * k.choose 2 := by
    dsimp only [F]
    rw [Finset.card_biUnion pairwise]
    simp [Finset.card_powersetCard, size, Nat.mul_comm]
  simp [count]

end PEqualNP.Outside.L_clb_405

open PEqualNP.Outside.L_clb_405 in
theorem PEqualNP.Outside.L_clb_405 : ∀ (v k s e : ℕ) (P : (Fin 3 → Finset (Fin v)) → Prop)
  (D : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v))),
  let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
  let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
  let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
    fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
  let IsOrderedMatching : Finset (Fin v) → (Fin 4 → Finset (Fin v)) → Prop :=
    fun S0 m0 => (∀ j, m0 j ∈ S0.powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (m0 j) (m0 j');
  let IsValid : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop :=
    fun w => IsBlockTriple w.1 ∧ (∀ i, IsOrderedMatching (w.1 i) (w.2.2.1 i)) ∧
      w.2.2.2 ⊆ background w.1 ∧ w.2.2.2.card = s;
  let outcomes : Finset ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) :=
    @Finset.filter _ IsValid (fun w => Classical.propDecidable (IsValid w)) Finset.univ;
  let outcomeProb : (((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop) → ℚ :=
    fun P => ((@Finset.filter _ P (fun w => Classical.propDecidable (P w)) outcomes).card : ℚ) /
      (outcomes.card : ℚ);
  let backgroundSize : ℕ := v.choose 2 - 3 * k.choose 2;
  (∀ B, IsBlockTriple B → P B → D B ⊆ background B ∧ e ≤ (D B).card) →
  outcomeProb (fun o => P o.1 ∧ D o.1 ⊆ o.2.2.2) ≤
    outcomeProb (fun o => P o.1) * ((s : ℚ) / (backgroundSize : ℚ)) ^ e := by
  classical
  intro v k s e P D forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes outcomeProb N assumption
  let H := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v))
  let W := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))
  let hd (o : W) : H := (o.1,o.2.1,o.2.2.1)
  let good (u : H) := IsBlockTriple u.1 ∧ (∀ i, IsOrderedMatching (u.1 i) (u.2.2 i)) ∧ P u.1
  let options (u : H) := if good u then (background u.1).powersetCard s else ∅
  let pick (R : W → Prop) := @Finset.filter W R (fun o => Classical.propDecidable (R o)) outcomes
  have count (R : H → Finset (Finset (Fin v)) → Prop) :
      (pick (fun o => P o.1 ∧ R (hd o) o.2.2.2)).card = ∑ u, ((options u).filter (R u)).card := by
    rw [← fiber_count]
    congr 1
    ext o
    obtain ⟨b,p,m,Y⟩ := o
    by_cases yes : good (b,p,m)
    · obtain ⟨block,matching,pb⟩ := yes
      have yes' : good (b,p,m) := ⟨block,matching,pb⟩
      simp [pick,outcomes,IsValid,options,hd,yes',Finset.mem_powersetCard,block,matching,pb]
    · simp only [pick,outcomes,IsValid,hd,options,ite_eq_right yes,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.notMem_empty,false_and,iff_false]
      change ¬ (IsBlockTriple b ∧ (∀ i, IsOrderedMatching (b i) (m i)) ∧ P b) at yes
      tauto
  have full : (pick (fun o => P o.1)).card = ∑ u, (options u).card := by
    simpa using count (fun _ _ => True)
  have restricted := count (fun u Y => D u.1 ⊆ Y)
  have localBound (u : H) : (((options u).filter (D u.1 ⊆ ·)).card : ℚ) ≤
      ((options u).card : ℚ) * ((s : ℚ)/N)^e := by
    by_cases yes : good u
    · obtain ⟨block,matching,pos⟩ := yes
      have yes' : good u := ⟨block,matching,pos⟩
      obtain ⟨sub,enough⟩ := assumption u.1 block pos
      have eq : (background u.1).card = N := bg v k u.1 block
      simpa only [options,ite_eq_left yes',eq] using sample_bound (background u.1) (D u.1) s e sub enough
    · simp [options,yes]
  change ((pick (fun o => P o.1 ∧ D o.1 ⊆ o.2.2.2)).card : ℚ) / outcomes.card ≤
    ((pick (fun o => P o.1)).card : ℚ) / outcomes.card * ((s : ℚ) / N)^e
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ((pick (fun o => P o.1 ∧ D (hd o).1 ⊆ o.2.2.2)).card : ℚ) ≤ _
  rw [restricted,full,Nat.cast_sum,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  convert localBound u using 4
