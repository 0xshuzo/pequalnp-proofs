import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18541.Complete
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.EdgeOwnership
abbrev I := Fin 13
abbrev V := Fin 26
def Full (x : V → Bool) := ∃ p l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (x : V → Bool) : Decidable (Full x) := by unfold Full;infer_instance
def planeMask : Array ℕ := #[42074112, 17055744, 34127872, 1146880, 2310144, 4620288, 9240576, 18481152, 36962304, 6815744, 13647872, 27295744, 54591488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def plane : SimpleGraph V := SimpleGraph.fromRel (fun a b => ((planeMask[a.val]?).getD 0).testBit b.val=true)
instance : DecidableRel plane.Adj := by unfold plane SimpleGraph.fromRel;infer_instance
def mat (i : Fin 12) : V × V := ([(1, 14), (2, 15), (3, 16), (4, 17), (5, 18), (6, 19), (7, 20), (8, 21), (9, 22), (10, 23), (11, 24), (12, 25)] : List (V × V)).getD i.val (0,0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem overlap : ∀ a c : V, a≠c → (Finset.univ.filter (fun b => plane.Adj a b ∧ plane.Adj c b)).card≤1 := by decide +kernel
theorem c4 (a b c d : V) (ac : a≠c) (bd : b≠d) : ¬ (plane.Adj a b ∧ plane.Adj b c ∧ plane.Adj c d ∧ plane.Adj d a) := by
  rintro ⟨ab,bc,cd,da⟩
  exact bd (Finset.card_le_one.mp (overlap a c ac) b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,bc.symm⟩) d
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,da.symm,cd⟩))
set_option maxRecDepth 16000 in
theorem edgeCount : plane.edgeFinset.card=48 := by decide +kernel
theorem cover (T : Finset V) (h : ∀ u v, plane.Adj u v → u∈T ∨ v∈T) : 12≤T.card := by
  let pick (i : Fin 12) : V := if (mat i).1∈T then (mat i).1 else (mat i).2
  have edge : ∀ i, plane.Adj (mat i).1 (mat i).2 := by decide +kernel
  have mem (i) : pick i ∈ T := by
    have p := h _ _ (edge i)
    dsimp [pick]
    split <;> aesop
  have distinct : ∀ i j, i≠j → (mat i).1≠(mat j).1 ∧ (mat i).1≠(mat j).2 ∧ (mat i).2≠(mat j).1 ∧ (mat i).2≠(mat j).2 := by decide +kernel
  have inj : Function.Injective pick := by
    intro i j e
    by_contra hne
    obtain ⟨h0,h1,h2,h3⟩ := distinct i j hne
    dsimp [pick] at e
    split_ifs at e <;> contradiction
  have sub : Finset.univ.image pick ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem i
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem finitePairs : (∀ u : V, ¬ Full (fun i => decide (i=u))) ∧
    ∀ u v : V, Full (pairInput u v) ↔ plane.Adj u v := by decide +kernel
end PEqualNP.Outside.L_meta_18541.Complete
