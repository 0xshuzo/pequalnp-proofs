import PEqualNP.Defs
open PEqualNP.ProofComplexity
namespace PEqualNP.Outside.L_pcx_177.Weighted

variable {V : Type} [DecidableEq V]
abbrev Bank (V : Type) := Set (LinClause V)
def Hits (T : Finset (LinClause V)) (a : V → Bool) := ∃ c ∈ T, ¬ LinClauseSat a c


def coord (C : LinClause V) : Prop := ∀ e ∈ C, e.1.card ≤ 1
instance (C : LinClause V) : Decidable (coord C) := by unfold coord; infer_instance
def weight (T : Finset (LinClause V)) := (T.filter coord).card
def fee (C : LinClause V) := if coord C then 1 else 0

theorem eraseWeight (T : Finset (LinClause V)) (R : LinClause V) (hr : R ∈ T) :
    weight (T.erase R) + fee R = weight T := by
  have eq : (T.erase R).filter coord = (T.filter coord).erase R := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_filter]
    tauto
  unfold weight
  rw [eq]
  by_cases h : coord R
  · have hm := Finset.mem_filter.mpr ⟨hr,h⟩
    rw [Finset.card_erase_of_mem hm]
    have pos := Finset.card_pos.mpr ⟨R,hm⟩
    simp only [fee,if_pos h]
    omega
  · have hn : R ∉ T.filter coord := fun m => h (Finset.mem_filter.mp m).2
    rw [Finset.erase_eq_of_notMem hn]
    simp [fee,h]

theorem weightOne (C : LinClause V) : weight {C} = fee C := by
  unfold weight fee
  by_cases h : coord C
  · have eq : Finset.filter coord {C} = {C} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.left,fun e => ⟨e,e.symm ▸ h⟩⟩
    simp [eq,h]
  · have eq : Finset.filter coord {C} = ∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,bad⟩
      exact h bad
    simp [eq,h]

theorem unionWeight (A B : Finset (LinClause V)) : weight (A∪B) ≤ weight A + weight B := by
  simp only [weight,Finset.filter_union]
  exact Finset.card_union_le _ _

theorem weightPair (C D : LinClause V) : weight {C,D} ≤ fee C + fee D := by
  have h := unionWeight ({C} : Finset (LinClause V)) {D}
  simpa only [Finset.singleton_union,weightOne] using h

theorem coordRes {C D R : LinClause V} (h : IsLinResolvent C D R)
    (c : coord C) (d : coord D) : coord R := by
  obtain ⟨f,_,_,rfl⟩ := h
  intro e mem
  rcases Finset.mem_union.mp mem with l|r
  · exact c e (Finset.mem_erase.mp l).2
  · exact d e (Finset.mem_erase.mp r).2

def Certified (F : Bank V) (b : Nat) (G : Bank V) : Prop :=
  ∀ T : Finset (LinClause V), (∀ c ∈ T, c ∈ G) →
    ∃ U : Finset (LinClause V), (∀ c ∈ U, c ∈ F) ∧
      weight U ≤ weight T+b ∧ ∀ a, Hits T a → Hits U a

theorem starting (F : Bank V) : Certified F 0 F := by
  intro T inc
  exact ⟨T,inc,by omega,fun _ x => x⟩

theorem add {F G : Bank V} {b k : Nat} {R : LinClause V}
    (old : Certified F b G) (parents : Finset (LinClause V))
    (known : ∀ c ∈ parents, c ∈ G) (cost : weight parents ≤ k+fee R)
    (sound : ∀ a, ¬ LinClauseSat a R → Hits parents a) :
    Certified F (b+k) (insert R G) := by
  classical
  intro T inc
  by_cases hr : R ∈ T
  · let S := (T.erase R) ∪ parents
    have sub : ∀ c ∈ S, c ∈ G := by
      intro c hc
      rcases Finset.mem_union.mp hc with h | h
      · have e := Finset.mem_erase.mp h
        exact (Set.mem_insert_iff.mp (inc c e.2)).resolve_left e.1
      · exact known c h
    obtain ⟨U,uf,sz,covers⟩ := old S sub
    refine ⟨U,uf,?_,?_⟩
    · have ub := unionWeight (T.erase R) parents
      have er := eraseWeight T R hr
      change weight U ≤ weight ((T.erase R) ∪ parents)+b at sz
      have pos := Finset.card_pos.mpr ⟨R,hr⟩
      omega
    · intro a h
      apply covers a
      obtain ⟨c,ct,bad⟩ := h
      by_cases eq : c=R
      · subst c
        obtain ⟨d,dp,df⟩ := sound a bad
        exact ⟨d,Finset.mem_union_right _ dp,df⟩
      · exact ⟨c,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,ct⟩),bad⟩
  · have sub : ∀ c ∈ T, c ∈ G := by
      intro c ct
      rcases Set.mem_insert_iff.mp (inc c ct) with rfl | h
      · contradiction
      · exact h
    obtain ⟨U,uf,sz,cover⟩ := old T sub
    exact ⟨U,uf,by omega,cover⟩

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

theorem resStep {F G : Bank V} {b : Nat} {C D R : LinClause V}
    (old : Certified F b G) (c : C ∈ G) (d : D ∈ G)
    (res : IsLinResolvent C D R) : Certified F (b+1) (insert R G) := by
  classical
  apply add old ({C,D} : Finset (LinClause V))
  · intro e h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  · have pp := weightPair C D
    have keep := coordRes res
    by_cases hc : coord C <;> by_cases hd : coord D <;> by_cases hr : coord R <;>
      simp [fee,hc,hd,hr] at pp ⊢ <;> first | omega | exact False.elim (hr (keep hc hd))
  · intro a hr
    obtain ⟨f,_,_,eq⟩ := res
    have h := resolve_branch a eq hr
    split at h
    · exact ⟨C,by simp,h⟩
    · exact ⟨D,by simp,h⟩

theorem weakStep {F G : Bank V} {b : Nat} {C D : LinClause V}
    (old : Certified F b G) (c : C ∈ G)
    (w : ∀ a, LinClauseSat a C → LinClauseSat a D) : Certified F (b+1) (insert D G) := by
  apply add (k:=1) old ({C} : Finset (LinClause V))
  · intro e h
    simpa [Finset.mem_singleton.mp h] using c
  · rw [weightOne]
    unfold fee
    split <;> split <;> omega
  · intro a h
    exact ⟨C,by simp,fun s => h (w a s)⟩

def available (F : Bank V) (π : List (LinClause V)) : Bank V := {c | c∈F ∨ c∈π}
theorem availCons (F : Bank V) (C : LinClause V) (π : List (LinClause V)) :
    available F (C::π) = insert C (available F π) := by
  ext d
  simp [available,or_left_comm,or_assoc]

theorem physicalSuffix (F : Bank V) (π s : List (LinClause V))
    (h : IsLinDerivation F (s++π)) :
    ∃ b ≤ s.length, Certified (available F π) b (available F (s++π)) := by
  induction s with
  | nil => exact ⟨0,by simp,starting _⟩
  | cons R t ih =>
    have h' : IsLinDerivation F (R::(t++π)) := h
    change ∃ b ≤ (R::t).length, Certified (available F π) b (available F (R::(t++π)))
    rw [availCons]
    cases h' with
    | ax prev ax =>
      obtain ⟨b,le,old⟩ := ih prev
      have en : R ∈ available F (t++π) := Or.inl ax
      rw [Set.insert_eq_of_mem en]
      exact ⟨b,by simp; omega,old⟩
    | res prev cl dl rr =>
      obtain ⟨b,le,old⟩ := ih prev
      exact ⟨b+1,by simpa using le,resStep old (Or.inr cl) (Or.inr dl) rr⟩
    | weak prev cl w =>
      obtain ⟨b,le,old⟩ := ih prev
      exact ⟨b+1,by simpa using le,weakStep old (Or.inr cl) w⟩


/-- If the joint target bank requires every one of the raw sources in B,
its physical suffix pays for each such ordinary source beyond the
syntactically ordinary members of the target bank. -/
theorem price {F : Bank V} {initial suffix : List (LinClause V)}
    (h : IsLinDerivation F (suffix ++ initial)) (B T : Finset (LinClause V))
    (ready : ∀ c ∈ T, c ∈ available F (suffix ++ initial))
    (ord : ∀ c ∈ B, coord c)
    (privateSource : ∀ c ∈ B, ∃ a, Hits T a ∧
      ∀ d ∈ available F initial, ¬LinClauseSat a d → d=c) :
    B.card ≤ weight T + suffix.length := by
  classical
  obtain ⟨n,ln,num⟩ := physicalSuffix F initial suffix h
  obtain ⟨U,uin,sz,cov⟩ := num T ready
  have sub : B ⊆ U.filter coord := by
    intro c hc
    obtain ⟨a,ht,unique⟩ := privateSource c hc
    obtain ⟨d,hd,fail⟩ := cov a ht
    have eq := unique d (uin _ hd) fail
    exact Finset.mem_filter.mpr ⟨eq ▸ hd,ord c hc⟩
  have count := Finset.card_le_card sub
  change B.card ≤ weight U at count
  omega
end PEqualNP.Outside.L_pcx_177.Weighted
