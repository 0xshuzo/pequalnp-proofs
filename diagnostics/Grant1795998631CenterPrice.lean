import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9792.PartialBoard
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadK
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev V := Fin 24
def edges : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
def rel (a b : V) := (a.val,b.val) ∈ edges ∨ (b.val,a.val) ∈ edges
instance (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
def G : SimpleGraph V where
  Adj := rel
  symm := ⟨fun a b h => Or.symm h⟩
  loopless := by
    have h : ∀ a : V, ¬rel a a := by decide +kernel
    exact ⟨h⟩
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (rel a b))

theorem edgeCount : G.edgeFinset.card = 44 := by decide +kernel


def pruned (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x≠a ∧ x≠b ∧ y≠a ∧ y≠b
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩
  loopless := ⟨fun x h => (G.ne_of_adj h.1) rfl⟩
instance (a b : V) : DecidableRel (pruned a b).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x≠a ∧ x≠b ∧ y≠a ∧ y≠b))
def endpoint (t : Fin 44) : V × V := (edges.map (fun e => ((⟨e.1 % 24, Nat.mod_lt _ (by decide)⟩ : V),(⟨e.2 % 24, Nat.mod_lt _ (by decide)⟩ : V)))).getD t.val (0,0)
theorem indexed : ∀ a b : V,G.Adj a b → ∃ t, endpoint t=(a,b) ∨ endpoint t=(b,a) := by decide +kernel
def pairs : Array (Array Nat) := #[#[85,110,208,185,258,235,140,165,46,71],#[85,158,135,208,185,258,115,236,46,71],#[61,86,183,208,233,258,115,140,165,46],#[85,110,135,161,258,211,236,21,190,71],#[85,158,135,208,185,258,115,236,21,71],#[86,111,208,185,258,235,140,165,46,23],#[85,110,183,208,258,235,140,165,46,23],#[85,158,135,208,185,258,115,236,21,46],#[158,111,208,185,258,235,140,21,46,71],#[133,183,208,161,258,115,236,21,46,71],#[133,110,183,208,65,235,260,165,46,23],#[85,183,208,161,258,235,140,21,46,71],#[85,158,208,185,258,235,140,21,46,71],#[85,158,135,208,185,258,236,21,46,71],#[86,111,160,185,258,211,236,21,46,71],#[61,86,160,185,258,115,236,21,46,215],#[85,158,183,65,258,115,236,21,46,215],#[85,158,111,208,185,258,235,21,46,71],#[85,111,40,65,258,235,140,21,190,215],#[85,110,183,65,258,235,140,21,46,215],#[85,110,183,136,258,211,236,21,46,71],#[85,110,183,208,65,258,235,140,46,23],#[133,86,208,161,258,115,236,21,46,71],#[85,158,111,208,258,235,140,21,46,71],#[133,86,111,208,65,235,260,165,46,23],#[85,110,135,40,65,258,211,236,165,23],#[133,86,183,161,258,115,236,21,46,71],#[61,86,135,40,233,115,260,165,190,23],#[85,110,135,40,65,258,236,165,190,23],#[133,86,183,160,65,258,115,236,21,46],#[85,158,183,208,258,115,140,21,46,71],#[85,110,183,160,65,258,140,21,46,215],#[85,158,135,208,185,258,115,21,46,71],#[85,158,183,208,233,115,140,21,46,71],#[133,86,183,160,233,210,115,21,46,71],#[61,86,183,160,233,210,115,140,46,23],#[110,183,160,233,90,211,140,21,46,71],#[85,110,183,160,233,210,140,21,46,71],#[61,86,183,160,233,210,115,140,46,23],#[85,158,183,40,233,210,115,140,21,71],#[85,183,160,233,210,115,140,21,46,71],#[133,86,183,160,233,210,115,21,46,71],#[85,158,183,40,233,210,115,140,21,71],#[61,86,183,160,233,210,115,140,21,46]]

def num (t : Fin 44) (i : Fin 10) := (pairs[t.val]?.getD #[])[i.val]?.getD 0
def L (t : Fin 44) (i : Fin 10) : V := ⟨(num t i / 24)%24,Nat.mod_lt _ (by decide)⟩
def R (t : Fin 44) (i : Fin 10) : V := ⟨num t i%24,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem matched : ∀ t i, (pruned (endpoint t).1 (endpoint t).2).Adj (L t i) (R t i) := by decide +kernel
theorem separate : ∀ t i j, i≠j →
  L t i ≠ L t j ∧ L t i ≠ R t j ∧ R t i ≠ L t j ∧ R t i ≠ R t j := by decide +kernel
theorem cardinal : ∀ t, 37≤(pruned (endpoint t).1 (endpoint t).2).edgeFinset.card := by decide +kernel
theorem price (t : Fin 44) (S : Finset V) (cov : ∀ x y, (pruned (endpoint t).1 (endpoint t).2).Adj x y → x∈S ∨ y∈S) : 10≤S.card := by
  classical
  let pick (i : Fin 10) : V := if L t i∈S then L t i else R t i
  have mem (i : Fin 10) : pick i∈S := by
    by_cases h : L t i∈S
    · simpa [pick,h] using h
    · simpa [pick,h] using (cov _ _ (matched t i)).resolve_left h
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨a,b,c,d⟩:=separate t i j ne
    by_cases hi : L t i∈S <;> by_cases hj : L t j∈S <;> simp only [pick,hi,hj,ite_true,ite_false] at eq
    · exact a eq
    · exact b eq
    · exact c eq
    · exact d eq
  let emb (i : Fin 10) : {v // v∈S} := ⟨pick i,mem i⟩
  have h:=Fintype.card_le_of_injective emb (fun i j e=>inj (congrArg Subtype.val e))
  simpa only [Fintype.card_fin,Fintype.card_coe] using h
end PEqualNP.Outside.L_meta_9792.PartialBoard
