import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.PanelSelect

variable {R C I : Type}
def Safe (G : R → C → Prop) (A : I → R → Prop) (B : I → C → Prop) : Prop :=
  ∀ (X : R → Prop) (Y : C → Prop),
    (∀ i, (∃ r, X r ∧ A i r) ∨ (∃ c, Y c ∧ B i c)) →
    ∃ r c, X r ∧ Y c ∧ G r c

def Reads (K : R → C → Prop) (A : I → R → Prop) (B : I → C → Prop) : Prop :=
  ∀ r c, K r c → ∀ i, A i r ∨ B i c

theorem rowClause {G K : R → C → Prop} {A : I → R → Prop} {B : I → C → Prop}
    (safe : Safe G A B) (reads : Reads K A B) (r : R) :
    ∃ i, (¬ A i r) ∧ (∀ c, B i c → G r c) ∧ (∀ c, K r c → B i c) := by
  classical
  have neg : ¬ ∀ i, A i r ∨ ∃ c, (¬ G r c) ∧ B i c := by
    intro all
    obtain ⟨u,c,hr,hc,hit⟩ := safe (fun u => u = r) (fun c => ¬ G r c) (by
      intro i
      rcases all i with h|h
      · exact Or.inl ⟨r,rfl,h⟩
      · exact Or.inr h)
    subst u
    exact hc hit
  obtain ⟨i,hi⟩ := not_forall.mp neg
  have left : ¬ A i r := fun h => hi (Or.inl h)
  refine ⟨i,left,?_,fun c hc => (reads r c hc i).resolve_left left⟩
  intro c hc
  by_contra no
  exact hi (Or.inr ⟨c,no,hc⟩)

theorem pureRow {G K : R → C → Prop} {A : I → R → Prop} {B : I → C → Prop}
    (safe : Safe G A B) (reads : Reads K A B) :
    ∃ i, (∀ c, ¬ B i c) ∧ (∀ r c, K r c → A i r) := by
  classical
  have neg : ¬ ∀ i, ∃ c, B i c := by
    intro all
    obtain ⟨_,_,h,_,_⟩ := safe (fun _ => False) (fun _ => True) (by
      intro i
      obtain ⟨c,hc⟩ := all i
      exact Or.inr ⟨c,True.intro,hc⟩)
    exact h
  obtain ⟨i,hi⟩ := not_forall.mp neg
  have empty (c) : ¬ B i c := fun hc => hi ⟨c,hc⟩
  exact ⟨i,empty,fun r c h => (reads r c h i).resolve_right (empty c)⟩

theorem matching [Fintype I] {G K : R → C → Prop} {A : I → R → Prop}
    {B : I → C → Prop} (safe : Safe G A B) (reads : Reads K A B)
    (square : ∀ {r s c d}, r ≠ s → c ≠ d → G r c → G r d → G s c → G s d → False)
    {t : ℕ} (u : Fin t → R) (v : Fin t → C)
    (hu : Function.Injective u) (hv : Function.Injective v) (hits : ∀ j, K (u j) (v j)) :
    t+1 ≤ Fintype.card I := by
  classical
  choose pick _ inside contains using fun j => rowClause safe reads (u j)
  obtain ⟨extra,empty,_⟩ := pureRow safe reads
  have fresh (j) : extra ≠ pick j := by
    intro h
    exact empty (v j) (h ▸ contains j (v j) (hits j))
  have unique : Function.Injective pick := by
    intro j k eq
    by_contra h
    have jv := contains j _ (hits j)
    have kv := contains k _ (hits k)
    exact square (fun e => h (hu e)) (fun e => h (hv e)) (inside j _ jv)
      (inside j _ (eq.symm ▸ kv)) (inside k _ (eq ▸ jv)) (inside k _ kv)
  let f : Option (Fin t) → I := fun z => z.elim extra pick
  have inj : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some k => exact False.elim (fresh k he)
    | some j =>
      cases y with
      | none => exact False.elim (fresh j he.symm)
      | some k => exact congrArg some (unique he)
  simpa using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_meta_9838.PanelSelect

namespace PEqualNP.Outside.L_meta_9838.PanelForest
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before

theorem separate (P : ℕ → Finset α) (O : Finset ℕ) (T U : Finset α)
    (codegree : (T ∩ U).card ≤ 1) : Disjoint (multi P O T) (multi P O U) := by
  rw [Finset.disjoint_left]
  intro w ht hu
  obtain ⟨_,t,k⟩:=Finset.mem_filter.mp ht
  obtain ⟨_,u,_⟩:=Finset.mem_filter.mp hu
  have sub : P w ⊆ T∩U := fun _ h=>Finset.mem_inter.mpr ⟨t h,u h⟩
  have bound:=(Finset.card_le_card sub).trans codegree
  omega
end PEqualNP.Outside.L_meta_9838.PanelForest

namespace PEqualNP.Outside.L_meta_9838.PanelForest

variable {R C : Type} [DecidableEq R] [DecidableEq C]

theorem columnDebit (z : C) (P : ℕ → Finset C) (O : Finset ℕ)
    (graph : primitiveGraph P O)
    (rows : Finset R) (neigh covered : R → Finset C) (roots : R → Finset ℕ)
    (codegree : ∀ r ∈ rows, ∀ s ∈ rows, r ≠ s → ((neigh r) ∩ (neigh s)).card ≤ 1)
    (encl : ∀ r ∈ rows, ∀ w ∈ roots r, P w ⊆ neigh r)
    (hits : ∀ r ∈ rows, covered r ⊆ (roots r).biUnion P)
    (N : ℕ) (prior : ∀ r ∈ rows, ∀ w ∈ roots r, w < N) :
    (∑ r ∈ rows, (covered r).card) ≤
      (O.filter (fun w => 2 ≤ (P w).card)).card + ∑ r ∈ rows, (roots r).card := by
  classical
  let cost := fun r => multi P O (neigh r)
  have size (r) (hr : r ∈ rows) : (covered r).card ≤ (cost r).card + (roots r).card :=
    (Finset.card_le_card (hits r hr)).trans (localRoots P O graph (neigh r) (roots r) N z
      (prior r hr) (encl r hr))
  have split : (rows.biUnion cost).card = ∑ r ∈ rows, (cost r).card := by
    apply Finset.card_biUnion
    intro r hr s hs ne
    exact separate P O _ _ (codegree r hr s hs ne)
  have sub : rows.biUnion cost ⊆ O.filter (fun w => 2 ≤ (P w).card) := by
    intro w hw
    obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨pay,_,big⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨pay,big⟩
  have total := Finset.sum_le_sum (s:=rows) (fun r hr => size r hr)
  rw [Finset.sum_add_distrib, ←split] at total
  exact total.trans (Nat.add_le_add_right (Finset.card_le_card sub) _)

theorem onePanel (z : C) (P : ℕ → Finset C) (O : Finset ℕ) (graph : primitiveGraph P O)
    (rows : Finset R) (neigh covered : R → Finset C) (pick : R → ℕ)
    (codegree : ∀ r ∈ rows, ∀ s ∈ rows, r ≠ s → ((neigh r) ∩ (neigh s)).card ≤ 1)
    (sels : ∀ r ∈ rows, P (pick r) ⊆ neigh r)
    (positive : ∀ r ∈ rows, covered r ⊆ P (pick r))
    (N : ℕ) (prior : ∀ r ∈ rows, pick r < N)
    (pure : rows.card ≤ (O.filter (fun w => (P w).card < 2)).card + 1)
    (clauses matching joins : ℕ) (lower : matching+1 ≤ clauses) (assembly : clauses ≤ joins+1) :
    (∑ r ∈ rows, (covered r).card) + matching ≤ O.card + joins + 1 := by
  classical
  have h := columnDebit z P O graph rows neigh covered (fun r => {pick r}) codegree
    (by simpa using sels) (by simpa using positive) N (by simpa using prior)
  simp at h
  have split : (O.filter (fun w => 2 ≤ (P w).card)).card +
      (O.filter (fun w => (P w).card < 2)).card = O.card := by
    simpa only [Nat.not_le] using (Finset.card_filter_add_card_filter_not (s:=O)
      (p:=fun w => 2 ≤ (P w).card))
  omega

end PEqualNP.Outside.L_meta_9838.PanelForest

namespace PEqualNP.Outside.L_meta_9838.WholePanel
open PEqualNP.Outside.L_meta_9838
open PanelForest
abbrev V := Fin 20
def masks : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def near (r : V) : Finset V := Finset.univ.filter fun c => masks[r.val]!.testBit c.val
theorem diag : ∀ r : V, r ∈ near r := by decide +kernel
theorem degree : ∀ r s : V, r ≠ s → ((near r) ∩ (near s)).card ≤ 1 := by decide +kernel
theorem edges : ∑ r : V, (near r).card = 95 := by decide +kernel
def Graph (L P : ℕ → Finset V) (O : Finset ℕ) := ∀ w,
    (L w).card + (P w).card ≤ 1 ∨ (∃ i < w, L w = L i ∧ P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, L w = L a ∪ L b ∧ P w = P a ∪ P b)
def cleanRows (L P : ℕ → Finset V) (w : ℕ) := if P w = ∅ then L w else ∅

theorem colGraph {L P O} (g : Graph L P O) : primitiveGraph P O := by
  intro w
  rcases g w with tiny|⟨a,prior,_,same⟩|⟨paid,a,ap,b,bp,_,merge⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨a,prior,same⟩)
  · exact Or.inr (Or.inr ⟨paid,a,ap,b,bp,merge⟩)

theorem rowGraph {L P O} (g : Graph L P O) :
    primitiveGraph (cleanRows L P) (O.filter (fun w => (P w).card < 2)) := by
  intro w
  by_cases blank : P w = ∅
  · rcases g w with tiny|⟨a,ap,e,f⟩|⟨pay,a,ap,b,bp,el,er⟩
    · exact Or.inl (by simp [cleanRows,blank]; omega)
    · exact Or.inr (Or.inl ⟨a,ap,by simp [cleanRows,blank,e,f.symm]⟩)
    · have h : P a ∪ P b = ∅ := er.symm.trans blank
      obtain ⟨ha,hb⟩ := Finset.union_eq_empty.mp h
      exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,by simp [blank]⟩,a,ap,b,bp,
        by simp [cleanRows,blank,ha,hb,el]⟩)
  · exact Or.inl (by simp [cleanRows,blank])

theorem panel {I : Type} [Fintype I] (L P : ℕ → Finset V) (O : Finset ℕ) (g : Graph L P O)
    (head : I → ℕ) (limit : ℕ) (early : ∀ i, head i < limit)
    (safe : PanelSelect.Safe (fun r c => c ∈ near r) (fun i r => r ∈ L (head i))
      (fun i c => c ∈ P (head i)))
    (reads : PanelSelect.Reads (fun r c => c ∈ near r) (fun i r => r ∈ L (head i))
      (fun i c => c ∈ P (head i)))
    (joins : ℕ) (assembly : Fintype.card I ≤ joins+1) : 114 ≤ O.card + joins := by
  classical
  have square {r s c d : V} (ne : r ≠ s) (diff : c ≠ d)
      (cr : c ∈ near r) (dr : d ∈ near r) (cs : c ∈ near s) (ds : d ∈ near s) : False := by
    have big := Finset.one_lt_card.mpr ⟨c,Finset.mem_inter.mpr ⟨cr,cs⟩,d,
      Finset.mem_inter.mpr ⟨dr,ds⟩,diff⟩
    have small := degree r s ne
    omega
  have low := PanelSelect.matching safe reads (fun a b c d e f => square a b c d e f)
    (fun j : V => j) (fun j : V => j) Function.injective_id Function.injective_id diag
  choose selector _ upper lower using fun r => PanelSelect.rowClause safe reads r
  obtain ⟨p,hp,allrows⟩ := PanelSelect.pureRow safe reads
  have clear : P (head p) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hp
  have prows : cleanRows L P (head p) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    simp only [cleanRows,clear,if_true]
    exact allrows r r (diag r)
  have leaf := localRoots (cleanRows L P) _ (rowGraph g) (Finset.univ : Finset V)
    ({head p} : Finset ℕ) limit 0 (by simpa using early p) (by simp)
  have upperBudget : multi (cleanRows L P) (O.filter (fun w => (P w).card < 2)) Finset.univ
      ⊆ O.filter (fun w => (P w).card < 2) := Finset.filter_subset _ _
  have sub := Finset.card_le_card upperBudget
  have gather : (Finset.univ : Finset V).card ≤
      (multi (cleanRows L P) (O.filter (fun w => (P w).card < 2)) Finset.univ).card + 1 := by
    simpa [prows] using leaf
  have paid := gather.trans (Nat.add_le_add_right sub 1)
  have h := onePanel 0 P O (colGraph g) (Finset.univ : Finset V) near near
    (fun r => head (selector r)) (fun r _ s _ ne => degree r s ne)
    (fun r _ c hc => upper r c hc) (fun r _ c hc => lower r c hc)
    limit (fun r _ => early _) paid (Fintype.card I) 20 joins low assembly
  rw [edges] at h
  omega
end PEqualNP.Outside.L_meta_9838.WholePanel
namespace PEqualNP.Outside.L_meta_9838.SharedBanks
open PEqualNP.Outside.L_meta_9838
open PanelForest WholePanel

theorem alls {α : Type} [DecidableEq α] (f : ℕ → Finset α) (paid : Finset ℕ)
    (g : primitiveGraph f paid) (S : Finset ℕ) (n : ℕ) (z : α) (past : ∀ i∈S,i<n) :
    (S.biUnion f).card ≤ paid.card+S.card := by
  apply many f paid _ z S n past
  intro w
  rcases g w with tiny|⟨a,prior,eq⟩|⟨h,a,pa,b,pb,eq⟩
  · exact Or.inl tiny
  · exact Or.inr (Or.inl ⟨a,prior,eq.le⟩)
  · exact Or.inr (Or.inr ⟨h,a,pa,b,pb,eq.le⟩)

theorem different : ∀ a b : V, near a=near b → a=b := by decide +kernel

private theorem pickedMember {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α→Finset β) (a : α) (b : β) (h : a∈S) (hh : b∈f a) : b∈S.biUnion f :=
  Finset.mem_biUnion.mpr ⟨a,h,hh⟩

private theorem cleanMember (L P : ℕ→Finset V) (w : ℕ) (r : V) (hp : P w = ∅)
    (hr : r∈L w) : r∈cleanRows L P w := by
  rw [cleanRows, if_pos hp]
  exact hr

set_option maxHeartbeats 3200000 in
theorem deficit (L P : ℕ → Finset V) (O : Finset ℕ) (graph : Graph L P O)
    (A : ℕ → Finset ℕ) (ands : Finset ℕ) (ag : primitiveGraph A ands)
    (panels : Finset ℕ) (roots : V→Finset ℕ) (owner blank : V → ℕ) (past : ℕ)
    (assigned : ∀ r, owner r∈panels) (pr : ∀ i∈panels,i<past)
    (pm : ∀ r, roots r ⊆ panels.biUnion A) (bm : ∀ r, blank r∈A (owner r))
    (pclosed : ∀ r, ∀ w∈roots r, P w ⊆ near r) (pnon : ∀ r, ∀ w∈roots r, (P w).Nonempty)
    (hits : ∀ r, near r ⊆ (roots r).biUnion P)
    (bclosed : ∀ r, P (blank r)=∅) (breads : ∀ r, r∈L (blank r))
    (indices : ∀ p∈panels, ∀ i∈A p, i<past)
    (gather : ℕ) (final : panels.card ≤ gather+1) :
    114+(Finset.univ.biUnion roots).card ≤ O.card+ands.card+gather+∑ r, (roots r).card := by
  classical
  let J := Finset.univ.biUnion roots
  let U := Finset.univ.image blank
  let T := panels.biUnion A
  have umem (r : V) : blank r∈U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have jsub : J⊆T := by
    intro w m
    obtain ⟨r,_,h⟩:=Finset.mem_biUnion.mp m
    exact pm r h
  have usub : U⊆T := by
    intro w m
    obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp m
    exact Finset.mem_biUnion.mpr ⟨owner r,assigned r,bm r⟩
  have sep : Disjoint J U := by
    rw [Finset.disjoint_left]
    intro w hj hu
    obtain ⟨r,_,h⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨c,m⟩:=pnon r _ h
    simpa only [bclosed s,Finset.notMem_empty] using m
  have both := Finset.card_le_card (Finset.union_subset jsub usub)
  rw [Finset.card_union_of_disjoint sep] at both
  have joins := alls A ands ag panels past 0 pr
  have cb := columnDebit (0:V) P O (colGraph graph) (Finset.univ : Finset V) near near
    roots (fun r _ s _ ne => degree r s ne) (fun r _ => pclosed r) (fun r _ => hits r) past (by
      intro r _ w hw
      obtain ⟨p,hp,hm⟩:=Finset.mem_biUnion.mp (pm r hw)
      exact indices _ hp _ hm)
  rw [edges] at cb
  let small := O.filter (fun w => (P w).card < 2)
  have pure := alls (cleanRows L P) small (rowGraph graph) U past (0:V) (by
    intro w m
    obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp m
    exact indices _ (assigned r) _ (bm r))
  have allU : U.biUnion (cleanRows L P)=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    exact pickedMember U (cleanRows L P) (blank r) r (umem r)
      (cleanMember L P (blank r) r (bclosed r) (breads r))
  rw [allU] at pure
  have rowcount : (Finset.univ : Finset V).card = 20 := by decide
  rw [rowcount] at pure
  have split : (O.filter (fun w => 2 ≤ (P w).card)).card + small.card = O.card := by
    simpa only [small,Nat.not_le] using (Finset.card_filter_add_card_filter_not (s:=O)
      (p:=fun w => 2 ≤ (P w).card))
  change T.card ≤ ands.card+panels.card at joins
  change 114+J.card ≤ O.card+ands.card+gather+∑ r, (roots r).card
  omega
theorem mergeWitness (roots : V→Finset ℕ) (P : ℕ→Finset V)
    (bound : (Finset.univ.biUnion roots).card < ∑ r, (roots r).card)
    (inside : ∀ r, ∀ w∈roots r, P w ⊆ near r)
    (active : ∀ r, ∀ w∈roots r, (P w).Nonempty) :
    ∃ r s w, r≠s ∧ w∈roots r ∧ w∈roots s ∧ (P w).card=1 := by
  classical
  by_contra h
  have separate : ∀ r∈(Finset.univ:Finset V),∀ s∈(Finset.univ:Finset V),
      r≠s → Disjoint (roots r) (roots s) := by
    intro r _ s _ ne
    rw [Finset.disjoint_left]
    intro w hr hs
    have inboth : P w⊆near r ∩ near s := fun c m=>Finset.mem_inter.mpr ⟨inside r w hr m,inside s w hs m⟩
    have upper := (Finset.card_le_card inboth).trans (degree r s ne)
    have lower := Finset.card_pos.mpr (active r w hr)
    have one : (P w).card=1 := by omega
    exact h ⟨r,s,w,ne,hr,hs,one⟩
  have eq : (Finset.univ.biUnion roots).card = ∑ r, (roots r).card := by
    apply Finset.card_biUnion
    intro r hr s hs ne
    exact separate r hr s hs ne
  omega


def onPair (L P : ℕ→Finset V) (A : ℕ→Finset ℕ) (r c : V) (p : ℕ) :=
  ∀ i∈A p, r∈L i ∨ c∈P i

def Witness (L P : ℕ→Finset V) (A : ℕ→Finset ℕ) (panels : Finset ℕ) (r : V) (w : ℕ) :=
  ∃ c∈near r, ∃ p∈panels, onPair L P A r c p ∧ w∈A p ∧ r∉L w ∧ P w⊆near r ∧ c∈P w

set_option maxHeartbeats 3200000 in
theorem spill (L P : ℕ → Finset V) (O : Finset ℕ) (g : Graph L P O)
    (A : ℕ → Finset ℕ) (ands : Finset ℕ) (ag : primitiveGraph A ands)
    (panels : Finset ℕ) (past : ℕ) (old : ∀ p∈panels, p<past)
    (index : ∀ p∈panels,∀ i∈A p,i<past)
    (safe : ∀ p∈panels, PanelSelect.Safe (fun r c:V => c∈near r)
      (fun i : ↥(A p) => fun r => r∈L i.val) (fun i : ↥(A p) => fun c => c∈P i.val))
    (covers : ∀ r:V, ∀ c∈near r, ∃ p∈panels,onPair L P A r c p)
    (num : ℕ) (final : panels.card ≤ num+1) (budget : O.card+ands.card+num ≤ 113) :
    ∃ r s w, r≠s ∧ Witness L P A panels r w ∧ Witness L P A panels s w ∧ (P w).card=1 := by
  classical
  let roots (r : V) := (panels.biUnion A).filter (Witness L P A panels r)
  have get {r : V} {w : ℕ} (h : w∈roots r) : Witness L P A panels r w := (Finset.mem_filter.mp h).2
  have K {p : ℕ} {r c : V} (hr : onPair L P A r c p) :
      PanelSelect.Reads (fun s k : V=>s=r ∧ k=c)
      (fun i : ↥(A p) => fun s => s∈L i.val) (fun i : ↥(A p) => fun k => k∈P i.val) := by
    rintro s k ⟨rfl,rfl⟩ i
    exact hr _ i.property
  have hits (r : V) : near r ⊆ (roots r).biUnion P := by
    intro c hc
    obtain ⟨p,hp,acc⟩:=covers r c hc
    obtain ⟨j,no,sub,yes⟩:=PanelSelect.rowClause (safe p hp) (K acc) r
    have mc : c∈P j.val := yes _ ⟨rfl,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,j.property⟩,?_⟩,mc⟩
    exact ⟨c,hc,p,hp,acc,j.property,no,fun k mk=>sub k mk,mc⟩
  have bw (r : V) : ∃ p∈panels,∃ w∈A p, P w=∅ ∧ r∈L w := by
    obtain ⟨p,hp,acc⟩:=covers r r (diag r)
    obtain ⟨j,empty,coversR⟩:=PanelSelect.pureRow (safe p hp) (K acc)
    exact ⟨p,hp,j.val,j.property,Finset.eq_empty_iff_forall_notMem.mpr empty,coversR r r ⟨rfl,rfl⟩⟩
  choose own assigned blank bm empty reads using bw
  have inside (r : V) (w : ℕ) (hw : w∈roots r) : P w⊆near r := by
    obtain ⟨_,_,_,_,_,_,_,sub,_⟩:=get hw
    exact sub
  have active (r : V) (w : ℕ) (hw : w∈roots r) : (P w).Nonempty := by
    obtain ⟨c,_,_,_,_,_,_,_,hc⟩:=get hw
    exact ⟨c,hc⟩
  have h:=deficit L P O g A ands ag panels roots own blank past assigned old
    (fun _ _ hx => (Finset.mem_filter.mp hx).1) bm inside active hits empty reads index num final
  obtain ⟨r,s,w,ne,h1,h2,unit⟩ := mergeWitness roots P (by omega) inside active
  exact ⟨r,s,w,ne,get h1,get h2,unit⟩

end PEqualNP.Outside.L_meta_9838.SharedBanks
