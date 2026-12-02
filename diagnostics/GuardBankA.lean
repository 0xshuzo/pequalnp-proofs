import PEqualNP.Defs

namespace G17171.Cover

open PEqualNP.EdgeOwnership

def El : List (ℕ × ℕ) := [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7), (4, 8),
  (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]

-- a set of vertices covers every listed edge
abbrev cov (T : Finset (Fin 11)) : Prop :=
  ∀ e ∈ El, (∃ v ∈ T, v.val = e.1) ∨ (∃ v ∈ T, v.val = e.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tau_dec : ∀ T : Finset (Fin 11), ¬ (T.card ≤ 6 ∧ cov T) := by
  decide +kernel

theorem tau (T : Finset (Fin 11)) (h : cov T) : 7 ≤ T.card := by
  by_contra hc
  exact tau_dec T ⟨by omega, h⟩

end G17171.Cover
namespace Guard17171
variable {α : Type} [DecidableEq α]
abbrev Bank (α : Type) := Finset (Finset α)
inductive Run : Bank α → ℕ → Bank α → Prop
 | nil (B) : Run B 0 B
 | put {B C k} (t : Run B k C) (u v : Finset α) (a : u∈C) (b : v∈C) : Run B (k+1) (insert (u∪v) C)

theorem capacity {B C : Bank α} {k} (r : Run B k C) (init : ∀x∈B, x.card ≤ 1) :
    (C.filter (fun x => 2 ≤ x.card)).card ≤ k := by
  induction r with
  | nil B =>
    have eq : B.filter (fun x => 2 ≤ x.card)=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨hb,sz⟩ := Finset.mem_filter.mp hx
      have := init x hb
      omega)
    simp [eq]
  | @put B C k run u v a b ih =>
    by_cases h : 2≤(u∪v).card
    · rw [Finset.filter_insert,if_pos h]
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ih 1)
    · simpa [Finset.filter_insert,h] using ih.trans (Nat.le_succ k)

theorem pairSeed {B C : Bank α} {k} (r : Run B k C) (init : ∀x∈B, x.card ≤ 1) :
    ∀ M∈C, 2 ≤ M.card → ∃ P∈C, P.card=2 ∧ P⊆M := by
  induction r with
  | nil B =>
    intro M hm big
    have := init M hm
    omega
  | @put B C k trace u v hu hv ih =>
    intro M hm big
    rcases Finset.mem_insert.mp hm with eq|old
    · subst M
      by_cases lu : 2≤u.card
      · obtain ⟨P,pm,sz,sub⟩ := ih u hu lu
        exact ⟨P,Finset.mem_insert_of_mem pm,sz,sub.trans Finset.subset_union_left⟩
      by_cases lv : 2≤v.card
      · obtain ⟨P,pm,sz,sub⟩ := ih v hv lv
        exact ⟨P,Finset.mem_insert_of_mem pm,sz,sub.trans Finset.subset_union_right⟩
      have sz := Finset.card_union_le u v
      exact ⟨u∪v,Finset.mem_insert_self ..,by omega,Finset.Subset.rfl⟩
    · obtain ⟨P,pm,sz,sub⟩ := ih M old big
      exact ⟨P,Finset.mem_insert_of_mem pm,sz,sub⟩

theorem family (B C S : Bank α) (k : ℕ) (trace : Run B k C) (init : ∀x∈B, x.card≤1)
    (ne : S.Nonempty) (mem : S⊆C) (big : ∀t∈S,3≤t.card)
    (common : ∀P : Finset α, (∀t∈S,P⊆t) → P.card≤1) : S.card+2≤k := by
  classical
  let pairs := C.filter (fun q=>q.card=2)
  have double : 2≤pairs.card := by
    by_contra hin
    have one : pairs.card≤1 := by omega
    obtain ⟨t,ht⟩ := ne
    obtain ⟨P,pm,sz,ps⟩ := pairSeed trace init t (mem ht) (by have := big t ht;omega)
    have ip : P∈pairs := Finset.mem_filter.mpr ⟨pm,sz⟩
    have inside (v) (hv : v∈S) : P⊆v := by
      obtain ⟨Q,qm,qs,sub⟩ := pairSeed trace init v (mem hv) (by have := big v hv;omega)
      have eq := Finset.card_le_one.mp one P ip Q (Finset.mem_filter.mpr ⟨qm,qs⟩)
      exact eq ▸ sub
    have := common P inside
    omega
  have dis : Disjoint S pairs := Finset.disjoint_left.mpr (by
    intro x hx hm
    have := (Finset.mem_filter.mp hm).2
    have := big x hx
    omega)
  have incl : S∪pairs ⊆ C.filter (fun q=>2≤q.card) := by
    intro x hx
    rcases Finset.mem_union.mp hx with a|b
    · exact Finset.mem_filter.mpr ⟨mem a,by have := big x a;omega⟩
    · obtain ⟨m,s⟩ := Finset.mem_filter.mp b
      exact Finset.mem_filter.mpr ⟨m,by omega⟩
  have lim := (Finset.card_le_card incl).trans (capacity trace init)
  rw [Finset.card_union_of_disjoint dis] at lim
  omega

open PEqualNP.TopForm
def g11 := PEqualNP.EdgeOwnership.edgeGraph 11 G17171.Cover.El
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g11NoFour : NoFourCycle g11 := by decide +kernel

theorem guardBank (K R : Finset (Fin 11)) (Q : Fin 11→Finset (Fin 11))
    (B C : Bank (Fin 11)) (k : ℕ) (trace : Run B k C) (init : ∀x∈B, x.card≤1)
    (rc : R∈C) (qc : ∀ c∈K,Q c∈C)
    (leaves : ∀ c∈K,2 ≤ (R∩Q c).card)
    (safe : ∀ c∈K, ∀ u∈R∩Q c, g11.Adj c u)
    (guard : ∀ c∈K, ¬Q c⊆R)
    (two : 2≤K.card) : K.card+3≤k := by
  classical
  obtain ⟨a,am,b,bm,ne⟩ := Finset.one_lt_card.mp (by omega : 1<K.card)
  let S := insert R (K.image Q)
  have allS : S ⊆ C := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact rc
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      exact qc c hc
  have geo (c d : Fin 11) (hc : c∈K) (hd : d∈K) (cd : c≠d) (P : Finset (Fin 11))
      (pr : P⊆R) (pc : P⊆Q c) (pd : P⊆Q d) : P.card≤1 := by
    apply (Finset.card_le_card (t:=Finset.univ.filter (fun u=>g11.Adj c u ∧ g11.Adj d u)) ?_).trans (g11NoFour c d cd)
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,safe c hc u (Finset.mem_inter.mpr ⟨pr hu,pc hu⟩),
      safe d hd u (Finset.mem_inter.mpr ⟨pr hu,pd hu⟩)⟩
  have largeR : 3≤R.card := by
    by_contra h
    have subR (c : Fin 11) (hc : c∈K) : R⊆Q c := by
      have eq : R∩Q c=R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by have := leaves c hc;omega)
      exact eq ▸ Finset.inter_subset_right
    have one := geo a b am bm ne R Finset.Subset.rfl (subR a am) (subR b bm)
    have leR := (leaves a am).trans (Finset.card_le_card (Finset.inter_subset_left (s₂:=Q a)))
    omega
  have largeQ (c : Fin 11) (hc : c∈K) : 3≤(Q c).card := by
    by_contra h
    have eq : R∩Q c=Q c := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := leaves c hc;omega)
    exact guard c hc (eq ▸ Finset.inter_subset_left)
  have large (v) (hv : v∈S) : 3≤v.card := by
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact largeR
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      exact largeQ c hc
  have common (P : Finset (Fin 11)) (all : ∀t∈S,P⊆t) : P.card≤1 :=
    geo a b am bm ne P (all R (Finset.mem_insert_self ..))
      (all (Q a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Q am)))
      (all (Q b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Q bm)))
  have count := family B C S k trace init ⟨R,Finset.mem_insert_self ..⟩ allS large common
  have uniq : Set.InjOn Q (K : Set (Fin 11)) := by
    intro c hc d hd eq
    by_contra h
    have same : R∩Q c ⊆ Q d := eq ▸ Finset.inter_subset_right
    have one := geo c d hc hd h (R∩Q c) Finset.inter_subset_left Finset.inter_subset_right same
    have := leaves c hc
    omega
  have no : R∉K.image Q := by
    rintro h
    obtain ⟨c,hc,q⟩ := Finset.mem_image.mp h
    exact guard c hc (q ▸ Finset.Subset.rfl)
  dsimp only [S] at count
  rw [Finset.card_insert_of_notMem no,Finset.card_image_of_injOn uniq] at count
  omega

theorem guardedFloor (K R L : Finset (Fin 11)) (Q : Fin 11→Finset (Fin 11))
    (B C : Bank (Fin 11)) (k m j : ℕ) (trace : Run B k C) (init : ∀x∈B, x.card≤1)
    (rc : R∈C) (qc : ∀ c∈K,Q c∈C) (ne : K.Nonempty)
    (leaves : ∀ c∈K,2≤(R∩Q c).card) (safe : ∀ c∈K, ∀ u∈R∩Q c, g11.Adj c u)
    (guard : ∀ c∈K, ¬Q c⊆R) (vertices : G17171.Cover.cov (K∪L))
    (dirtyCount : K.card≤m) (ordinaryCount : L.card≤j) (three : 3≤m) :
    22 ≤ k + 3*m + 2*j - 1 := by
  classical
  have cov := G17171.Cover.tau (K∪L) vertices
  have cu := Finset.card_union_le K L
  by_cases large : 2≤K.card
  · have cost := guardBank K R Q B C k trace init rc qc leaves safe guard large
    omega
  · obtain ⟨c,hc⟩ := ne
    have ltR := (leaves c hc).trans (Finset.card_le_card (Finset.inter_subset_left (s₂:=Q c)))
    have ltQ := (leaves c hc).trans (Finset.card_le_card (Finset.inter_subset_right (s₁:=R)))
    let big := C.filter (fun v=>2≤v.card)
    have mr : R∈big := Finset.mem_filter.mpr ⟨rc,ltR⟩
    have mq : Q c∈big := Finset.mem_filter.mpr ⟨qc c hc,ltQ⟩
    have distinct : R≠Q c := by intro eq;exact guard c hc (eq ▸ Finset.Subset.rfl)
    have cost : 2≤big.card := by
      by_contra ht
      exact distinct (Finset.card_le_one.mp (by omega : big.card≤1) R mr (Q c) mq)
    have cap := capacity trace init
    change big.card≤k at cap
    omega
end Guard17171
