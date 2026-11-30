import PEqualNP.Outside.L_meta_25875

namespace DotPortRows
open Finset PEqualNP.Outside.L_meta_25875.Fibers
open scoped Matrix

lemma enumeration (k : Nat) : Function.Bijective (fun j : Fin (2^k) => ψ k j.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Fin.ext (ψ_inj k _ _ x.isLt y.isLt h), ?_⟩
  simp [ZMod.card]

lemma values (k : Nat) (v : Fin k → ZMod 2) (nz : v ≠ 0) (c : ZMod 2) :
    ((univ : Finset (Fin (2 ^ k))).filter (fun j => v ⬝ᵥ ψ k j.val = c)).card = 2^(k-1) := by
  classical
  have ij := enumeration k
  have ind : LinearIndependent (ZMod 2) (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rcases z2_cases (g 0) with z | o
    · exact z
    · have bad : v=0 := by simpa [Fin.sum_univ_one,o] using hg
      exact False.elim (nz bad)
  rw [← fiber k 1 (fun _ : Fin 1 => v) ind (fun _ => c)]
  apply Finset.card_bij (fun j _ => ψ k j.val)
  · intro j hj
    simp only [mem_filter,mem_univ,true_and] at hj ⊢
    exact fun _ => hj
  · intro x _ y _ h
    exact ij.1 h
  · intro w hw
    obtain ⟨j,hj⟩ := ij.2 w
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩
    change ψ k j.val = w at hj
    rw [hj]
    exact (mem_filter.mp hw).2 (0 : Fin 1)

theorem balancedRows (k : Nat) (hk : 1 ≤ k) (x : Fin (2^k)) (ne : x.val ≠ 0) (b : Bool) :
    ((univ : Finset (Fin (2^k))).filter (fun j => dot k x j = b)).card = 2^k/2 := by
  classical
  have nz : ψ k x.val ≠ 0 := fun h => ne ((ψ_zero_iff _ _ x.isLt).mp h)
  have ch (j : Fin (2^k)) : dot k x j = b ↔ ψ k x.val ⬝ᵥ ψ k j.val = β b := by
    rw [← dot_eq]
    cases dot k x j <;> cases b <;> decide
  have price := values k (ψ k x.val) nz (β b)
  simp only [← ch] at price
  rw [price]
  obtain ⟨l,eq⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

theorem distance (k : Nat) (hk : 1 ≤ k) (a b : Fin (2^k)) (ne : a ≠ b) :
    (univ.filter (fun j => dot k a j ≠ dot k b j)).card = 2^k/2 := by
  classical
  have nz := ψ_add_ne k _ _ a.isLt b.isLt (fun eq => ne (Fin.ext eq))
  have eq (j : Fin (2^k)) : dot k a j ≠ dot k b j ↔
      (ψ k a.val + ψ k b.val) ⬝ᵥ ψ k j.val = 1 := by
    rw [bool_ne,dot_eq,dot_eq,add_dotProduct]
  simp only [eq]
  rw [values k _ nz 1]
  obtain ⟨l,e⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

end DotPortRows


namespace WalshCross
open Finset

theorem simultaneous {J : Type} [Fintype J] [DecidableEq J]
    (S T : Finset J) (z : J) (zs : z ∉ S) (zt : z ∉ T)
    (mass : Fintype.card J ≤ S.card + T.card) : ∃ j ∈ S, j ∈ T := by
  classical
  by_contra! h
  have dis : Disjoint S T := Finset.disjoint_left.mpr h
  have sub : S ∪ T ⊆ (univ : Finset J).erase z := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp hj).elim zs zt
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis, card_erase_of_mem (mem_univ z), card_univ] at hh
  have pos : 0 < Fintype.card J := by
    letI : Nonempty J := ⟨z⟩
    exact Fintype.card_pos
  omega

/-- Two half-sized disagreement sets must meet if every row is zero at one column. -/
theorem differences {I J : Type} [Fintype J] [DecidableEq J]
    (f : I → J → Bool) (z : J) (zero : ∀ i, f i z = false)
    (n : Nat) (width : Fintype.card J = 2*n)
    (half : ∀ i i', i ≠ i' → (univ.filter fun j => f i j ≠ f i' j).card = n)
    (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ j, f a j ≠ f b j ∧ f c j ≠ f d j := by
  classical
  obtain ⟨j,h,k⟩ := simultaneous (univ.filter fun j => f a j ≠ f b j)
    (univ.filter fun j => f c j ≠ f d j) z (by simp [zero]) (by simp [zero])
    (by rw [half _ _ ab,half _ _ cd,width]; omega)
  exact ⟨j,(mem_filter.mp h).2,(mem_filter.mp k).2⟩
end WalshCross


namespace CollisionBlock
/-- The number of flags in a threshold-two block, retaining the only name if unique. -/
inductive State (F : Type) where
  | empty
  | one (f : F)
  | many

def change {F : Type} [DecidableEq F] (u : F) : State F → Bool
  | .empty => false
  | .one v => decide (u ≠ v)
  | .many => true

theorem four {F J : Type} [DecidableEq F] (a b c d : F)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (state : J → State F) (outer : J → Bool → Bool) (target : F → J → Bool)
    (agree : ∀ u j, target u j = outer j (change u (state j)))
    (cross : ∃ j, target a j ≠ target b j ∧ target c j ≠ target d j) : False := by
  obtain ⟨j,hab,hcd⟩ := cross
  simp only [agree] at hab hcd
  cases h : state j with
  | empty => simp [h,change] at hab
  | many => simp [h,change] at hab
  | one z =>
    by_cases ha : a = z
    · subst z
      simp [h,change,Ne.symm ac,Ne.symm ad] at hcd
    · by_cases hb : b = z
      · subst z
        simp [h,change,Ne.symm bc,Ne.symm bd] at hcd
      · simp [h,change,ha,hb] at hab

/-- When two flags live in different blocks, no threshold-two output fires. -/
theorem different {B F : Type} [DecidableEq F] (block : F → B) (p q : F)
    (diff : block p ≠ block q) (i : B) :
    ¬ ∃ a ∈ ({p,q} : Finset F), ∃ b ∈ ({p,q} : Finset F),
      a ≠ b ∧ block a = i ∧ block b = i := by
  rintro ⟨a,ha,b,hb,ne,hai,hbi⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind
end CollisionBlock
namespace CollisionCost
open Finset CollisionBlock

/-- Four distinct names can be selected whenever a finite set has more than three. -/
private theorem atMostThree {I : Type} [DecidableEq I] (U : Finset I)
    (impossible : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → False) : U.card ≤ 3 := by
  classical
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have ca := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (U.erase a).card by omega)
  have cb := card_erase_of_mem hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((U.erase a).erase b).card by omega)
  have cc := card_erase_of_mem hc
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (((U.erase a).erase b).erase c).card by omega)
  simp only [mem_erase] at hb hc hd
  exact impossible a ha b hb.2 c hc.2.2 d hd.2.2.2 (Ne.symm hb.1)
    (Ne.symm hd.1) (Ne.symm hc.2.1) (Ne.symm hd.2.2.1) (Ne.symm hc.1) (Ne.symm hd.2.1)

/-- The response of every simple name in this block factors through the block's
  threshold bit, with the rest of the physical circuit freely depending on the opposite name. -/
theorem three {I J F : Type} [DecidableEq I] [DecidableEq F]
    (U : Finset I) (sig : I → F) (inj : ∀ i ∈ U, ∀ j ∈ U, sig i = sig j → i=j)
    (state : J → State F) (outer : J → Bool → Bool) (f : I → J → Bool)
    (within : ∀ x ∈ U, ∀ j, f x j = outer j (change (sig x) (state j)))
    (cross : ∀ a b c d, a ≠ b → c ≠ d → ∃ j, f a j ≠ f b j ∧ f c j ≠ f d j) :
    U.card ≤ 3 := by
  apply atMostThree U
  intro a ha b hb c hc d hd ab cd ac ad bc bd
  obtain ⟨j,h1,h2⟩ := cross a b c d ab cd
  rw [within a ha j,within b hb j] at h1
  rw [within c hc j,within d hd j] at h2
  exact four (sig a) (sig b) (sig c) (sig d) (fun h => ac (inj a ha c hc h))
    (fun h => ad (inj a ha d hd h)) (fun h => bc (inj b hb c hc h)) (fun h => bd (inj b hb d hd h)) state outer
    (fun u t => outer t (change u (state t))) (fun _ _ => rfl) ⟨j,h1,h2⟩

/-- A nontrivial simple row sees the default value on every simple column beyond its own block. -/
theorem simpleCols {J : Type} [Fintype J] [DecidableEq J] (C U : Finset J)
    (f : J → Bool) (blank : Bool) (n : Nat)
    (balanced : (univ.filter fun j => f j = blank).card = n) (tiny : U.card ≤ 3)
    (outside : ∀ j ∈ C, j ∉ U → f j = blank) : C.card ≤ n+3 := by
  classical
  have sub : C ⊆ (univ.filter fun j => f j = blank) ∪ U := by
    intro j hj
    by_cases h : j ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,outside j hj h⟩)
  have h := card_le_card sub
  have u := card_union_le (univ.filter fun j => f j = blank) U
  omega

/-- Prefix price, local read price and outer connectivity are separate physical ledgers.
The two exception counts allow both shared and individually bypassed flags. -/
theorem gatePrice (N n L gates prep localG outerG ports reads groups compound shared bypass
    rows cols : Nat)
    (even : N = 2*n) (wide : 64 ≤ N) (names : 2*N ≤ L+2)
    (prefixFee : L+compound ≤ prep+ports)
    (participants : ports+shared ≤ reads)
    (localFee : reads ≤ localG+groups) (outerFee : groups ≤ outerG+1)
    (total : prep+localG+outerG ≤ gates)
    (rowNames : N ≤ 1+compound+shared+bypass+rows)
    (colNames : N ≤ 1+compound+shared+bypass+cols)
    (geometric : 2 ≤ rows → cols ≤ n+3) : 5*N ≤ 2*(gates+bypass)+14 := by
  by_cases h : 2 ≤ rows
  · have cut := geometric h
    omega
  · omega

end CollisionCost

namespace CollisionCost
open Finset CollisionBlock
/-- Full count from the response of just one simple nonzero row and the simple
columns in its group. The within factor is required on all opposite names. -/
theorem counted {I J F : Type} [Fintype J] [DecidableEq J] [DecidableEq F]
    (U C : Finset J) (sig : J → F)
    (inj : ∀ i ∈ U, ∀ j ∈ U, sig i = sig j → i=j)
    (state : I → State F) (outer : I → Bool → Bool) (f : J → I → Bool)
    (within : ∀ x ∈ U, ∀ j, f x j = outer j (change (sig x) (state j)))
    (cross : ∀ a b c d, a ≠ b → c ≠ d → ∃ j, f a j ≠ f b j ∧ f c j ≠ f d j)
    (r : I) (blank : Bool) (n : Nat)
    (balanced : (univ.filter fun j => f j r = blank).card = n)
    (outside : ∀ j ∈ C, j ∉ U → f j r = blank) :
    C.card ≤ n+3 :=
  simpleCols C U (fun j => f j r) blank n balanced (three U sig inj state outer f within cross) outside
end CollisionCost
namespace ActualThreshold
open Finset PEqualNP.Outside.L_meta_25875.Fibers CollisionBlock
theorem boardCross (k : Nat) (hk : 1 ≤ k)
    (a b c d : Fin (2^k)) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ j, dot k a j ≠ dot k b j ∧ dot k c j ≠ dot k d j := by
  let z : Fin (2^k) := ⟨0,Nat.two_pow_pos k⟩
  have zeroD (i : Fin (2^k)) : dot k i z = false := by simp [dot,bits,z]
  have even : Fintype.card (Fin (2^k)) = 2*(2^k / 2) := by
    obtain ⟨r,e⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
    rw [Fintype.card_fin,e,pow_succ]; omega
  exact WalshCross.differences (dot k) z zeroD _ even (DotPortRows.distance k hk) a b c d ab cd

/-- A width-six (or larger) priced circuit with this grouped threshold interface
 has the stated size, including arbitrary outer logic and explicit bypasses. -/
theorem partial (k : Nat) (hk : 1 ≤ k) (wide : 64 ≤ 2^k)
    {F : Type} [DecidableEq F] (U C rows : Finset (Fin (2^k))) (sig : Fin (2^k) → F)
    (inj : ∀ i ∈ U, ∀ j ∈ U, sig i = sig j → i=j)
    (state : Fin (2^k) → State F) (outer : Fin (2^k) → Bool → Bool)
    (within : ∀ x ∈ U, ∀ j, dot k x j = outer j (change (sig x) (state j)))
    (outside : 2 ≤ rows.card → ∃ r : Fin (2^k), r.val ≠ 0 ∧ ∃ blank : Bool,
      ∀ j ∈ C, j ∉ U → dot k j r = blank)
    (L gates prep localG outerG ports reads groups compound shared bypass : Nat)
    (names : 2*2^k ≤ L+2) (prefixFee : L+compound ≤ prep+ports)
    (participants : ports+shared ≤ reads) (localFee : reads ≤ localG+groups)
    (outerFee : groups ≤ outerG+1) (total : prep+localG+outerG ≤ gates)
    (rowNames : 2^k ≤ 1+compound+shared+bypass+rows.card)
    (colNames : 2^k ≤ 1+compound+shared+bypass+C.card) :
    5*2^k ≤ 2*(gates+bypass)+14 := by
  have ev : 2^k = 2*(2^k/2) := by
    obtain ⟨r,e⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
    rw [e,pow_succ]; omega
  apply CollisionCost.gatePrice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev wide names
    prefixFee participants localFee outerFee total rowNames colNames
  intro h
  obtain ⟨r,nz,blank,ext⟩ := outside h
  have symm (j : Fin (2^k)) : dot k j r = dot k r j := by simp [dot,Finset.inter_comm]
  have balanced := DotPortRows.balancedRows k hk r nz blank
  apply CollisionCost.counted U C sig inj state outer (dot k) within
    (boardCross k hk) r blank _ _ ext
  simpa only [symm] using balanced
end ActualThreshold
