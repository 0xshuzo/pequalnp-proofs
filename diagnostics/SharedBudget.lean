import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_119.SharedBudget
open Finset
variable {A J : Type} [DecidableEq A]

/-- Every distinct binary site with disjoint child label sets supplies its own
index and a fixed anchor from each child. Reuse of that physical site is free. -/
inductive Gather (pair : J → A × A) : Finset A → Prop where
  | source (a : A) : Gather pair {a}
  | overlap {S T} (hs : Gather pair S) (ht : Gather pair T)
      (x : A) (sx : x ∈ S) (tx : x ∈ T) : Gather pair (S ∪ T)
  | link {S T} (hs : Gather pair S) (ht : Gather pair T)
      (j : J) (left : (pair j).1 ∈ S) (right : (pair j).2 ∈ T) : Gather pair (S ∪ T)

theorem join_constant {S T : Finset A} {c : A→Bool} (x y : A)
    (sx : x∈S) (ty : y∈T) (xy : c x=c y)
    (hs : ∀ a∈S,∀ b∈S,c a=c b) (ht : ∀ a∈T,∀ b∈T,c a=c b) :
    ∀ a∈S∪T, ∀ b∈S∪T, c a=c b := by
  have one : ∀ a∈S∪T,c a=c x := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact hs a h x sx
    · exact (ht a h y ty).trans xy.symm
  exact fun a ha b hb => (one a ha).trans (one b hb).symm

theorem constant {pair : J → A × A} {S : Finset A} (g : Gather pair S)
    (c : A→Bool) (eq : ∀ j,c (pair j).1=c (pair j).2) : ∀ a∈S,∀ b∈S,c a=c b := by
  induction g with
  | source a => simp
  | overlap _ _ x sx tx h1 h2 => exact join_constant x x sx tx rfl h1 h2
  | link _ _ j sx ty h1 h2 => exact join_constant _ _ sx ty (eq j) h1 h2

def code (pair : J → A × A) (o:A) (c:A→Bool) : Bool × (J→Bool) :=
  (c o,fun j => c (pair j).1 ^^ c (pair j).2)
theorem exchange (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) : (a ^^ c)=(b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +revert
theorem retrieve (a b : Bool) (h : (a ^^ b)=false) : a=b := by
  cases a <;> cases b <;> decide +revert
theorem encodes [Fintype A] {pair : J → A × A} (o:A) (g : Gather pair univ) :
    Function.Injective (code pair o) := by
  intro c d h
  have zero : c o=d o := congrArg Prod.fst h
  have e : ∀ j,(c (pair j).1 ^^ c (pair j).2)=(d (pair j).1 ^^ d (pair j).2) :=
    fun j => congrFun (congrArg Prod.snd h) j
  have shared := constant g (fun a => c a ^^ d a) (fun j => exchange _ _ _ _ (e j))
  funext a
  apply retrieve
  have same := shared a (mem_univ _) o (mem_univ _)
  simpa [zero] using same

theorem php_budget [Fintype J] {pair : J → Fin 22 × Fin 22} (g : Gather pair univ) :
    21 ≤ Fintype.card J := by
  have bound := Fintype.card_le_of_injective _ (encodes (0:Fin 22) g)
  have size : 2^22 ≤ 2 * 2^Fintype.card J := by simpa using bound
  by_contra! h
  have lim : 2^Fintype.card J ≤ 2^20 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end PEqualNP.Outside.L_pcx_119.SharedBudget
