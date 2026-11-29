import PEqualNP.Defs

namespace CommonEdges9743
variable {V : Type} [DecidableEq V]

def Linked (E : Finset (V×V)) (S : Finset V) := ∀ c : V→Bool,
  (∀ e∈E, e.1∈S → e.2∈S → c e.1=c e.2) → ∀ u∈S, ∀ v∈S,c u=c v

inductive UnionProgram (V : Type) [DecidableEq V] : List (Finset V) → Nat → Prop
  | start {xs} : (∀ S∈xs,∃ v,S={v}) → UnionProgram V xs 0
  | add {xs k A B} : UnionProgram V xs k → A∈xs → B∈xs → UnionProgram V ((A∪B)::xs) (k+1)

theorem survives {E F : Finset (V×V)} {S : Finset V} (inc : E⊆F) (ln : Linked E S) : Linked F S := by
  intro c good
  exact ln c (fun e he=>good e (inc he))

theorem joined {E : Finset (V×V)} {A B : Finset V} {a b : V} (ha : a∈A) (hb : b∈B)
    (ca : Linked E A) (cb : Linked E B) : Linked (insert (a,b) E) (A∪B) := by
  intro c agree u hu v hv
  have la := ca c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_left _ x) (Finset.mem_union_left _ y))
  have lb := cb c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_right _ x) (Finset.mem_union_right _ y))
  have eq : c a=c b := agree (a,b) (Finset.mem_insert_self _ _)
    (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
  rcases Finset.mem_union.mp hu with au|bu <;> rcases Finset.mem_union.mp hv with av|bv
  · exact la _ au _ av
  · exact (la _ au _ ha).trans (eq.trans (lb _ hb _ bv))
  · exact (lb _ bu _ hb).trans (eq.symm.trans (la _ ha _ av))
  · exact lb _ bu _ bv

theorem common {xs : List (Finset V)} {k : Nat} (H : UnionProgram V xs k) :
    ∃ E : Finset (V×V), E.card≤k ∧ ∀ S∈xs, S.Nonempty ∧ Linked E S := by
  classical
  induction H with
  | start singles =>
    refine ⟨∅,by simp,?_⟩
    intro S h
    obtain ⟨v,rfl⟩:=singles S h
    refine ⟨⟨v,by simp⟩,?_⟩
    intro c _ u hu w hw
    rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hw]
  | @add xs k A B old ha hb ih =>
    obtain ⟨E,sz,ln⟩:=ih
    obtain ⟨⟨a,am⟩,ca⟩:=ln A ha
    obtain ⟨⟨b,bm⟩,cb⟩:=ln B hb
    refine ⟨insert (a,b) E,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right sz 1)
    · intro S mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨⟨a,Finset.mem_union_left _ am⟩,joined am bm ca cb⟩
      · exact ⟨(ln _ m).1,survives (Finset.subset_insert _ _) (ln _ m).2⟩

theorem separates {E : Finset (V×V)} {S : Finset V} (ln : Linked E S) (c : V→Bool)
    {u v : V} (hu : u∈S) (hv : v∈S) (diff : c u≠c v) :
    ∃ e∈E,e.1∈S ∧ e.2∈S ∧ c e.1≠c e.2 := by
  classical
  by_contra! no
  exact diff (ln c (fun e m a b=>no e m a b) _ hu _ hv)
end CommonEdges9743
namespace CommonEdges9743
variable {V W : Type} [DecidableEq V] [DecidableEq W]
def charged (E : Finset (V×V)) (S : Finset V) (c : V→W) (T : Finset W) :=
  E.filter fun e=>e.1∈S ∧ e.2∈S ∧ c e.1 ≠ c e.2 ∧ (c e.1∉T ∨ c e.2∉T)

theorem advance {E : Finset (V×V)} {S : Finset V} (linked : Linked E S) (c : V→W)
    (T : Finset W) (inside : T⊆S.image c) (nonempty : T.Nonempty) :
    (S.image c).card ≤ T.card + (charged E S c T).card := by
  classical
  generalize eqn : (S.image c).card - T.card = k
  induction k using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases done : S.image c ⊆ T
    · have := Finset.card_le_card done
      omega
    · obtain ⟨v,hv,out⟩ : ∃v∈S,c v∉T := by
        by_contra! h
        apply done
        intro z hz
        obtain ⟨a,am,rfl⟩ := Finset.mem_image.mp hz
        exact h a am
      obtain ⟨t,ht⟩:=nonempty
      obtain ⟨u,hu,eu⟩:=Finset.mem_image.mp (inside ht)
      have uin : c u∈T := by simpa [eu] using ht
      let test (a : V) := decide (c a∈T)
      have diff : test u≠test v := by simp [test,uin,out]
      obtain ⟨e,me,ha,hb,apart⟩:=separates linked test hu hv diff
      have enlarge (w : W) (wmem : w∈S.image c) (wout : w∉T)
          (eold : e∈charged E S c T) (enew : e∉charged E S c (insert w T)) :
          (S.image c).card ≤ T.card + (charged E S c T).card := by
        have sub : insert w T ⊆ S.image c := by
          intro a am
          rcases Finset.mem_insert.mp am with rfl|om
          · exact wmem
          · exact inside om
        have less : (S.image c).card - (insert w T).card < k := by
          have le:=Finset.card_le_card sub
          rw [Finset.card_insert_of_notMem wout] at le ⊢
          omega
        have nxt := ih _ less (insert w T) sub ⟨w,Finset.mem_insert_self _ _⟩ rfl
        have cc : charged E S c (insert w T) ⊆ (charged E S c T).erase e := by
          intro a h
          have ok:=Finset.mem_filter.mp h
          have ne : a≠e := fun q=>enew (q ▸ h)
          refine Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,?_⟩⟩
          rcases ok.2.2.2.2 with no|no
          · exact Or.inl (fun h=>no (Finset.mem_insert_of_mem h))
          · exact Or.inr (fun h=>no (Finset.mem_insert_of_mem h))
        have price:=Finset.card_le_card cc
        have eq:=Finset.card_erase_add_one eold
        rw [Finset.card_insert_of_notMem wout] at nxt
        omega
      by_cases qa : c e.1∈T
      · have qb : c e.2∉T := by
          intro h
          exact apart (by simp [test,qa,h])
        have ne : c e.1 ≠ c e.2 := fun h=>qb (h ▸ qa)
        apply enlarge (c e.2) (Finset.mem_image_of_mem _ hb) qb
        · exact Finset.mem_filter.mpr ⟨me,ha,hb,ne,Or.inr qb⟩
        · intro h
          rcases (Finset.mem_filter.mp h).2.2.2.2 with no|no
          · exact no (Finset.mem_insert_of_mem qa)
          · exact no (Finset.mem_insert_self _ _)
      · have qb : c e.2∈T := by
          by_contra h
          exact apart (by simp [test,qa,h])
        have ne : c e.1≠c e.2 := fun h=>qa (h.symm ▸ qb)
        apply enlarge (c e.1) (Finset.mem_image_of_mem _ ha) qa
        · exact Finset.mem_filter.mpr ⟨me,ha,hb,ne,Or.inl qa⟩
        · intro h
          rcases (Finset.mem_filter.mp h).2.2.2.2 with no|no
          · exact no (Finset.mem_insert_self _ _)
          · exact no (Finset.mem_insert_of_mem qb)

theorem fresh {E : Finset (V×V)} {S : Finset V} (ln : Linked E S)
    (c : V→W) (prior : Finset (V×V))
    (free : ∀e∈prior,e.1∈S→e.2∈S→c e.1=c e.2) (used : S.Nonempty) :
    (S.image c).card ≤ 1+((E.filter fun e=>e.1∈S ∧ e.2∈S) \ prior).card := by
  classical
  obtain ⟨z,m⟩:=used
  have mem:=Finset.mem_image_of_mem c m
  have inside : {c z} ⊆ S.image c := Finset.singleton_subset_iff.mpr mem
  have pay:=advance ln c {c z} inside ⟨_,Finset.mem_singleton_self _⟩
  have sub : charged E S c {c z} ⊆ (E.filter fun e=>e.1∈S ∧ e.2∈S) \ prior := by
    intro e h
    have fee:=Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨fee.1,fee.2.1,fee.2.2.1⟩,
      fun p=>fee.2.2.2.1 (free _ p fee.2.1 fee.2.2.1)⟩
  have bill:=Finset.card_le_card sub
  simp only [Finset.card_singleton] at pay
  omega
end CommonEdges9743
