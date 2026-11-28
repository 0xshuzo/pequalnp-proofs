import PEqualNP.Defs

namespace PEqualNP.Outside.PortPartner9829

private theorem injBool {f : Bool → Bool} {a b : Bool} (h : f a ≠ f b) :
    Function.Injective f := by
  intro u v huv
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all

private theorem surjBool {f : Bool → Bool} (h : f false ≠ f true) :
    Function.Surjective f := by
  intro b
  cases a : f false <;> cases d : f true <;> cases b <;> first
    | exact ⟨false,a⟩
    | exact ⟨true,d⟩
    | simp_all

/-- One operand must change if a two-input node transmits a second independent
variable on both data rows but switches from ignoring the first to reading it.
The node and both external unary contexts may be arbitrary Boolean functions. -/
theorem distinguish (u₀ u₁ v₀ v₁ h₀ h₁ : Bool → Bool) (g : Bool → Bool → Bool)
    (minus : ∀ a b, h₀ (g (u₀ a) (v₀ b)) = b)
    (plus : ∀ a b, h₁ (g (u₁ a) (v₁ b)) = (a || b)) : u₀ ≠ u₁ := by
  rintro rfl
  have hj : h₀ (g (u₀ false) (v₀ false)) ≠ h₀ (g (u₀ false) (v₀ true)) := by
    simp [minus]
  have vi : v₀ false ≠ v₀ true := by
    intro hv
    apply hj
    rw [hv]
  have eq (d : Bool) : g (u₀ false) d = g (u₀ true) d := by
    obtain ⟨b,rfl⟩ := surjBool vi d
    apply injBool hj
    rw [minus,minus]
  have bad := congrArg h₁ (eq (v₁ false))
  rw [plus,plus] at bad
  contradiction

open Finset
variable {V : Type} [DecidableEq V]

/-- With one Boolean helper, missing a true neighbor and a helper-sensitive
nonneighbor produces identical local signals on two rows requiring different
selector behavior. -/
theorem collision {V A : Type} (zero : Bool) (singleton : V → Bool)
    (privateView : V → A) (atZero : A) (response : A → Bool → (Bool → Bool))
    (r s : V) (hr : privateView r = atZero) (hs : privateView s = atZero)
    (changeR : singleton r ≠ zero) (changeS : singleton s ≠ zero)
    (need : response (privateView r) (singleton r) ≠
      response (privateView s) (singleton s)) : False := by
  have same : singleton r = singleton s := by
    cases zero <;> cases er : singleton r <;> cases es : singleton s <;> simp_all
  exact need (by rw [hr,hs,same])

theorem soleWinner (D A B : Finset V) (sparse : (A ∩ B).card ≤ 1)
    (fa : D.card + 1 < 2 * (D ∩ A).card)
    (fb : D.card + 1 < 2 * (D ∩ B).card) : False := by
  have hu : (D ∩ A) ∪ (D ∩ B) ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_inter.mp h).1
    · exact (mem_inter.mp h).1
  have hi : (D ∩ A) ∩ (D ∩ B) ⊆ A ∩ B := by
    intro x hx
    obtain ⟨x1,x2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp x1).2,(mem_inter.mp x2).2⟩
  have h := card_union_add_card_inter (D ∩ A) (D ∩ B)
  have h1 := card_le_card hu
  have h2 := card_le_card hi
  omega

/-- A site saving more than the charge for its helper occurrence must
contain a strict majority of the helper's sensitive singleton points. -/
theorem profitable (D A L : Finset V)
    (missed : A \ L ⊆ D) (other : D \ A ⊆ L)
    (gain : L.card + 1 < A.card) : D.card + 1 < 2*(D ∩ A).card := by
  have m : A \ L ⊆ D ∩ A := by
    intro p hp
    exact mem_inter.mpr ⟨missed hp,(mem_sdiff.mp hp).1⟩
  have dis : Disjoint (A ∩ L) (D \ A) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hq).2 (mem_inter.mp hp).1
  have inside : (A ∩ L) ∪ (D \ A) ⊆ L := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (mem_inter.mp h).2
    · exact other h
  have sum := card_le_card inside
  rw [card_union_of_disjoint dis] at sum
  have h1 := card_le_card m
  have h2 := card_sdiff_add_card_inter A L
  have h3 := card_sdiff_add_card_inter D A
  omega


abbrev I := Fin 11
abbrev P := Fin 13
def rowMasks : Array Nat := #[2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def line (i : I) : Finset P := Finset.univ.filter (fun p => ((rowMasks[i.val]?).getD 0).testBit p.val)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem geometry :
    (∑ i : I, (line i).card) = 44 ∧
    (∀ i j : I, i ≠ j → (line i ∩ line j).card ≤ 1) ∧
    (∀ i k j : I, j ≠ i → j ≠ k → ∃ p ∈ line j, p ∉ line i ∧ p ∉ line k) := by
  decide +kernel

theorem noThree {J : Type} (b : J → J) (profit : J → Prop)
    (conflict : ∀ i j, profit i → profit j → i ≠ j → b i=j ∨ b j=i)
    (noCycle : ∀ i j k, i≠j → i≠k → j≠k → b i=j → b j=k → b k≠i)
    (i j k : J) (h1 : profit i) (h2 : profit j) (h3 : profit k)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : False := by
  have x := conflict i j h1 h2 ij
  have y := conflict i k h1 h3 ik
  have z := conflict j k h2 h3 jk
  have c1 := noCycle i j k ij ik jk
  have c2 := noCycle i k j ik ij (Ne.symm jk)
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> grind

end PEqualNP.Outside.PortPartner9829
namespace PEqualNP.Outside.PortPartner9829
open Finset
variable {V A : Type} [DecidableEq V]

/-- For a common blocked row, a private-data pattern and a single bit are the
only inputs carrying information into this leaf of the selector tree. -/
theorem sensitivePrice (N L D : Finset V) (empty : Bool) (bit : V → Bool)
    (view : V → A) (off : A) (tip : A → Bool → (Bool → Bool))
    (noRead : ∀ p, p ∉ L → view p = off)
    (sensitive : ∀ p, p ∈ D ↔ bit p ≠ empty)
    (fresh : ∀ p ∈ N, tip (view p) (bit p) ≠ tip off empty)
    (different : ∀ p ∈ N, ∀ q, q ∉ N → tip (view p) (bit p) ≠ tip (view q) (bit q))
    (gain : L.card+1<N.card) : D.card+1 < 2*(D ∩ N).card := by
  have missing : N \ L ⊆ D := by
    intro p hp
    obtain ⟨hn,hl⟩ := mem_sdiff.mp hp
    apply (sensitive p).mpr
    intro eq
    exact fresh p hn (by rw [noRead p hl,eq])
  have ex : ∃ p ∈ N, p ∉ L := by
    by_contra! h
    have ss : N ⊆ L := fun p hp => h p hp
    have := card_le_card ss
    omega
  obtain ⟨r,hr,hrL⟩ := ex
  have rd := (sensitive r).mp (missing (mem_sdiff.mpr ⟨hr,hrL⟩))
  apply profitable _ _ _ missing _ gain
  intro q hq
  obtain ⟨qd,qn⟩ := mem_sdiff.mp hq
  by_contra ql
  exact collision empty bit view off tip r q (noRead r hrL) (noRead q ql)
    rd ((sensitive q).mp qd) (different r hr q qn)

theorem pairPrice (N M L K S : Finset V) (cn : N \ L ⊆ S) (cm : M \ K ⊆ S)
    (ov : (N ∩ M).card ≤ 1) :
    N.card + M.card ≤ L.card + K.card + S.card + 1 := by
  have u : (N \ L) ∪ (M \ K) ⊆ S := union_subset cn cm
  have i : (N \ L) ∩ (M \ K) ⊆ N ∩ M := by
    intro x hx
    obtain ⟨hl,hk⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp hl).1,(mem_sdiff.mp hk).1⟩
  have ul := card_le_card u
  have il := card_le_card i
  have eq := card_union_add_card_inter (N \ L) (M \ K)
  have e1 := card_sdiff_add_card_inter N L
  have e2 := card_sdiff_add_card_inter M K
  have c1 : (N ∩ L).card ≤ L.card := card_le_card inter_subset_right
  have c2 : (M ∩ K).card ≤ K.card := card_le_card inter_subset_right
  omega

end PEqualNP.Outside.PortPartner9829
