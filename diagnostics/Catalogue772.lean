import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_772_aux

open Finset

def Band {n : Nat} (l g : Nat) (f : Finset (Fin n) → Prop) :=
  ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s'

theorem dictator {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i})
    {z : Finset (Fin n)} (low : x∩y⊆z) (high : z⊆x∪y)
    (sz : l≤z.card) (tz : z.card≤l+g) : f z ↔ i∈z := by
  have outside {a : Fin n} (ax : a∈x) (ay : a∉y) : a=i := by
    have h : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
    rwa [diff,mem_singleton] at h
  constructor
  · intro fz
    by_contra iz
    apply fy
    apply mono z y _ sz (le_of_eq hy) fz
    intro a az
    by_contra ay
    have ax := (mem_union.mp (high az)).resolve_right ay
    exact iz (outside ax ay ▸ az)
  · intro iz
    apply mono x z _ (le_of_eq hx.symm) tz fx
    intro a ax
    by_cases ay : a∈y
    · exact low (mem_inter.mpr ⟨ax,ay⟩)
    · exact outside ax ay ▸ iz

theorem swapAt {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i j : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i}) (jmem : j∈y\x)
    (k : Nat) (hk : k≤g) :
    ∃ R : Finset (Fin n), i∉R ∧ j∉R ∧ (insert i R).card=l+k ∧
      (insert j R).card=l+k ∧ f (insert i R) ∧ ¬ f (insert j R) := by
  have ii : i∈ x \ y := by rw [diff]; simp
  obtain ⟨ix,iy⟩ := mem_sdiff.mp ii
  obtain ⟨jy,jx⟩ := mem_sdiff.mp jmem
  have c1 := card_sdiff_add_card_eq_card (inter_subset_left : x∩y⊆x)
  have c2 := card_sdiff_add_card_eq_card (inter_subset_right : x∩y⊆y)
  have e1 : x \ (x∩y)=x\y := by ext a; simp
  have e2 : y \ (x∩y)=y\x := by ext a; simp
  rw [e1,diff,card_singleton] at c1
  rw [e2] at c2
  have cb : k ≤ ((y\x).erase j).card := by rw [card_erase_of_mem jmem];omega
  obtain ⟨T,sub,st⟩ := exists_subset_card_eq cb
  let R := (x∩y) ∪ T
  have sm {a} (h : a∈T) := mem_erase.mp (sub h)
  have ds : Disjoint (x∩y) T := disjoint_left.mpr fun a h t =>
    (mem_sdiff.mp (sm t).2).2 (mem_inter.mp h).1
  have cr : R.card=(x∩y).card+k := by rw [R,card_union_of_disjoint ds,st]
  have inot : i∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact iy (mem_inter.mp h).2
    · exact iy (mem_sdiff.mp (sm h).2).1
  have jnot : j∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact jx (mem_inter.mp h).1
    · exact (sm h).1 rfl
  have size (a) (ha : a∉R) : (insert a R).card=l+k := by rw [card_insert_of_notMem ha,cr];omega
  have ry : R⊆y := union_subset inter_subset_right (fun _ t => (mem_sdiff.mp (sm t).2).1)
  have xup : x⊆insert i R := by
    intro a ax
    by_cases ay : a∈y
    · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ax,ay⟩))
    · have diffmem : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
      rw [diff,mem_singleton] at diffmem
      exact mem_insert.mpr (Or.inl diffmem)
  have jdown : insert j R ⊆y := insert_subset jy ry
  have si := size i inot
  have sj := size j jnot
  exact ⟨R,inot,jnot,si,sj,mono _ _ xup (by omega) (by omega) fx,
    fun fz=>fy (mono _ _ jdown (by omega) (by omega) fz)⟩

end PEqualNP.Outside.L_clb_772_aux
namespace PEqualNP.Outside.L_clb_772_aux
open Finset

theorem differentLeaf {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (A B : Finset (Fin n)) (yes : val A 1) (no : ¬val B 1) :
    ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A)) := by
  classical
  let Outcome := ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A))
  have go : ∀ r u : Nat, 2^(D+1)-u=r → 1≤u → u<2^(D+1) → val A u → ¬val B u → Outcome := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro u eq pos bound ha hb
      by_cases leaf : 2^D≤u
      · refine ⟨u,leaf,bound,?_⟩
        rw [leaves A u leaf bound] at ha
        rw [leaves B u leaf bound] at hb
        tauto
      · have small : u<2^D := by omega
        have step : (val A (2*u) ∧ ¬ val B (2*u)) ∨ (val A (2*u+1) ∧ ¬ val B (2*u+1)) := by
          rw [gates A u pos small] at ha
          rw [gates B u pos small] at hb
          tauto
        have endEq : 2^(D+1)=2^D*2 := pow_succ _ _
        rcases step with h|h
        · exact ih _ (by omega) (2*u) rfl (by omega) (by omega) h.1 h.2
        · exact ih _ (by omega) (2*u+1) rfl (by omega) (by omega) h.1 h.2
  apply go _ 1 rfl (by omega) _ yes no
  rw [pow_succ]
  have : 0<(2:Nat)^D := by positivity
  omega

theorem signedSwap {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (R : Finset (Fin n)) (i j : Fin n)
    (yes : val (insert i R) 1) (no : ¬val (insert j R) 1) :
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ sgn b ∧ lit b=i) ∨
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ ¬sgn b ∧ lit b=j) := by
  obtain ⟨b,lo,hi,yes|no⟩ := differentLeaf op sgn lit val gates leaves _ _ yes no
  · left
    exact ⟨b,lo,hi,yes.1,(mem_insert.mp yes.2.1).resolve_right (fun h=>yes.2.2 (mem_insert_of_mem h))⟩
  · right
    exact ⟨b,lo,hi,no.1,(mem_insert.mp no.2.1).resolve_right (fun h=>no.2.2 (mem_insert_of_mem h))⟩
end PEqualNP.Outside.L_clb_772_aux
namespace PEqualNP.Outside.L_clb_772_aux
open Finset

def Pos {n : Nat} (D : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n) (k : Nat) (i : Fin n) :=
  ∃ b, 2^D≤b ∧ b<2^(D+1) ∧ sgn k b ∧ lit k b=i

def NegLit {n : Nat} (D : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n) (k : Nat) (i : Fin n) :=
  ∃ b, 2^D≤b ∧ b<2^(D+1) ∧ ¬sgn k b ∧ lit k b=i

noncomputable def neighbors {n : Nat} (D g : Nat) (sgn : Nat→Nat→Prop) (lit : Nat→Nat→Fin n)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => i≠j ∧ ∀ k, k≤g → Pos D sgn lit k i ∨ NegLit D sgn lit k j)

def catalog {n : Nat} (g : Nat) (N : Fin n → Finset (Fin n)) :=
  (univ : Finset (Fin n)).biUnion fun i => ((N i).powersetCard (g+1)).image (insert i)

theorem memNeighbors {n l D g : Nat} (f : Finset (Fin n)→Prop) (op sgn : Nat→Nat→Prop)
    (lit : Nat→Nat→Fin n) (val : Nat→Finset (Fin n)→Nat→Prop)
    (hm : Band l g f) (hg : ∀ k S j,k≤g → 1≤j → j<2^D →
       (val k S j ↔ ((op k j ∧ val k S (2*j) ∧ val k S (2*j+1)) ∨
       (¬op k j ∧ (val k S (2*j) ∨ val k S (2*j+1))))))
    (hl : ∀ k S j,k≤g → 2^D≤j → j<2^(D+1) →
      (val k S j ↔ (lit k j∈S ↔ sgn k j)))
    (hf : ∀ k S,k≤g → S.card=l+k → (val k S 1 ↔ f S))
    {x y : Finset (Fin n)} {i j : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x\y={i}) (jmem : j∈y\x) :
    j∈neighbors D g sgn lit i := by
  classical
  have hi : i∈x\y := by rw [diff];simp
  refine mem_filter.mpr ⟨mem_univ _, fun eq => (mem_sdiff.mp hi).2 (eq ▸ (mem_sdiff.mp jmem).1),?_⟩
  intro k hk
  obtain ⟨R,_,_,si,sj,fi,fj⟩ := swapAt hm hx hy fx fy diff jmem k hk
  exact signedSwap (op k) (sgn k) (lit k) (val k) (fun S t=>hg k S t hk)
    (fun S t=>hl k S t hk) R i j ((hf k _ hk si).2 fi) (fun h=>fj ((hf k _ hk sj).1 h))

theorem cover {n l g : Nat} (N : Fin n → Finset (Fin n)) (x y : Finset (Fin n))
    (hx : x.card=l) (hy : y.card=l+g) (one : (x\y).card=1)
    (h : ∀ i, x\y={i} → y\x ⊆ N i) :
    (x\y)∪(y\x)∈catalog g N := by
  classical
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have c1 := card_sdiff_add_card_eq_card (inter_subset_left : x∩y⊆x)
  have c2 := card_sdiff_add_card_eq_card (inter_subset_right : x∩y⊆y)
  have e1 : x \ (x∩y)=x\y := by ext a; simp
  have e2 : y \ (x∩y)=y\x := by ext a; simp
  rw [e1,one] at c1
  rw [e2] at c2
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,mem_image.mpr ⟨y\x,mem_powersetCard.mpr ⟨h i hi,by omega⟩,?_⟩⟩
  rw [hi,singleton_union]

theorem countCatalog {n g : Nat} (N : Fin n → Finset (Fin n)) :
    (catalog g N).card ≤ ∑ i : Fin n,(N i).card.choose (g+1) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact (card_image_le).trans (le_of_eq (card_powersetCard ..))

theorem widthCatalog {n g r : Nat} (N : Fin n → Finset (Fin n)) (width : ∀ i,(N i).card≤r) :
    (catalog g N).card ≤ n*2^r := by
  refine (countCatalog N).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2^r := by
      apply sum_le_sum
      intro i _
      have a : (N i).card.choose (g+1) ≤ 2^(N i).card := by
        rw [←card_powersetCard,←card_powerset]
        exact card_le_card (fun x hx => mem_powerset.mpr (mem_powersetCard.mp hx).1)
      exact a.trans (Nat.pow_le_pow_right (by decide) (width i))
    _ = _ := by simp

end PEqualNP.Outside.L_clb_772_aux
