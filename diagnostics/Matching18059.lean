import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18059
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 42
abbrev Flag := Fin 14
def mask (i : Flag) := 148193411399 ||| (([693637218693,214750724172,43100670213,2201724715076,429513539622,10838245382,214756769811,412337856832,154640061441,1718003696225,1387274437386,3436007392450,3436108316976,1168315262978] : List ℕ).getD i.val 0)
def pinned (i : Flag) (a : V) := (mask i).testBit a.val
def floor (i : Flag) := if i.val<4 then 58 else if i.val<9 then 53 else 49
def inc (a b : V) : Prop := a.val<21 ∧ 21≤b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20] : List ℕ)
instance (a b : V) : Decidable (inc a b) := by unfold inc; infer_instance
def edge (i : Flag) (a b : V) : Prop := pinned i a=false ∧ pinned i b=false ∧ (inc a b ∨ inc b a)
instance (i : Flag) (a b : V) : Decidable (edge i a b) := by unfold edge; infer_instance
def plain (x : V→Bool) : Prop := ∃ a b, inc a b ∧ x a=true ∧ x b=true
def permitted (i : Flag) (x : V→Bool) : Prop := ∀ a, pinned i a=true → x a=false
def observes (i : Flag) (C : Circuit) : Prop := ∀ x, permitted i x → (C.eval (List.ofFn x)=true ↔ plain x)
def evalBoard (i : Flag) (x : V→Bool) : Prop := ∃ a b, edge i a b ∧ x a=true ∧ x b=true
theorem onSlice (i : Flag) (x : V→Bool) (ok : permitted i x) : plain x ↔ evalBoard i x := by
  have live (v : V) (h : x v=true) : pinned i v=false := by
    cases b : pinned i v with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (h.symm.trans (ok v b)))
  constructor
  · rintro ⟨a,b,inc,xa,xb⟩
    exact ⟨a,b,⟨live a xa,live b xb,Or.inl inc⟩,xa,xb⟩
  · rintro ⟨a,b,⟨_,_,h|h⟩,xa,xb⟩
    · exact ⟨a,b,h,xa,xb⟩
    · exact ⟨b,a,h,xb,xa⟩

def graph (i : Flag) : SimpleGraph V where
  Adj := edge i
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := ⟨fun v h => by rcases h.2.2 with h|h <;> unfold inc at h <;> omega⟩
instance (i : Flag) : DecidableRel (graph i).Adj := fun a b => inferInstanceAs (Decidable (edge i a b))
theorem graphTruth (i : Flag) (x : V→Bool) :
    NestedCover.graphFun (graph i) ∅ x=true ↔ evalBoard i x := by
  simp [NestedCover.graphFun,evalBoard,graph]
def price (i : Flag) : ℕ := if i.val<4 then 14 else 13
def mats : Array (Array (V × V)) := #[#[(4,21),(5,22),(16,23),(20,25),(9,26),(10,27),(11,28),(3,29),(13,30),(14,34),(15,35),(19,36),(17,38),(12,40)],#[(17,22),(16,23),(20,25),(5,26),(10,27),(7,28),(9,29),(4,30),(11,32),(13,34),(15,35),(12,38),(19,39),(14,40)],#[(4,21),(5,22),(16,23),(20,25),(9,26),(7,28),(3,29),(10,30),(12,32),(13,34),(19,36),(17,38),(14,40),(15,41)],#[(4,21),(17,22),(3,23),(20,25),(5,26),(7,27),(11,28),(10,30),(15,32),(14,34),(9,35),(19,36),(12,38),(13,39)],#[(4,21),(17,22),(16,23),(20,25),(9,26),(7,27),(11,28),(3,29),(10,30),(12,32),(14,35),(19,36),(13,39)],#[(14,21),(5,22),(3,23),(20,27),(11,28),(9,29),(10,30),(4,32),(13,34),(7,35),(16,36),(12,38),(19,39)],#[(16,21),(5,22),(20,25),(9,26),(7,27),(11,28),(12,29),(10,30),(15,32),(13,34),(17,38),(19,39),(3,41)],#[(4,21),(16,23),(20,25),(5,26),(10,27),(7,28),(3,29),(9,30),(11,32),(17,34),(15,35),(19,36),(12,40)],#[(4,21),(16,23),(20,25),(5,26),(7,27),(11,28),(3,29),(9,30),(15,32),(14,35),(19,36),(17,38),(13,39)],#[(4,21),(15,22),(16,23),(20,25),(19,26),(10,27),(7,28),(12,29),(13,30),(11,32),(14,34),(17,38),(3,41)],#[(14,21),(5,22),(16,23),(20,25),(19,26),(7,27),(11,28),(12,29),(4,30),(17,34),(15,35),(10,36),(13,39)],#[(14,21),(5,22),(3,23),(19,26),(20,27),(11,28),(9,29),(4,30),(12,32),(17,34),(15,35),(16,36),(13,39)],#[(14,21),(15,22),(3,23),(20,25),(19,26),(11,28),(9,29),(10,30),(12,32),(17,34),(7,35),(16,36),(13,39)],#[(14,21),(5,22),(16,23),(20,25),(10,27),(7,28),(9,29),(4,30),(12,32),(17,34),(15,35),(19,39),(3,41)]]
def pair (i : Flag) (j : Fin (price i)) : V × V := ((mats[i.val]!)[j.val]?).getD (0,0)
set_option maxHeartbeats 3000000 in
private theorem matchChecks0 : (∀ j : Fin (price 0), (graph 0).Adj (pair 0 j).1 (pair 0 j).2) ∧ (∀ j k : Fin (price 0), j≠k → (pair 0 j).1≠(pair 0 k).1 ∧ (pair 0 j).1≠(pair 0 k).2 ∧ (pair 0 j).2≠(pair 0 k).1 ∧ (pair 0 j).2≠(pair 0 k).2) ∧ (graph 0).edgeFinset.card+price 0=floor 0+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks1 : (∀ j : Fin (price 1), (graph 1).Adj (pair 1 j).1 (pair 1 j).2) ∧ (∀ j k : Fin (price 1), j≠k → (pair 1 j).1≠(pair 1 k).1 ∧ (pair 1 j).1≠(pair 1 k).2 ∧ (pair 1 j).2≠(pair 1 k).1 ∧ (pair 1 j).2≠(pair 1 k).2) ∧ (graph 1).edgeFinset.card+price 1=floor 1+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks2 : (∀ j : Fin (price 2), (graph 2).Adj (pair 2 j).1 (pair 2 j).2) ∧ (∀ j k : Fin (price 2), j≠k → (pair 2 j).1≠(pair 2 k).1 ∧ (pair 2 j).1≠(pair 2 k).2 ∧ (pair 2 j).2≠(pair 2 k).1 ∧ (pair 2 j).2≠(pair 2 k).2) ∧ (graph 2).edgeFinset.card+price 2=floor 2+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks3 : (∀ j : Fin (price 3), (graph 3).Adj (pair 3 j).1 (pair 3 j).2) ∧ (∀ j k : Fin (price 3), j≠k → (pair 3 j).1≠(pair 3 k).1 ∧ (pair 3 j).1≠(pair 3 k).2 ∧ (pair 3 j).2≠(pair 3 k).1 ∧ (pair 3 j).2≠(pair 3 k).2) ∧ (graph 3).edgeFinset.card+price 3=floor 3+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks4 : (∀ j : Fin (price 4), (graph 4).Adj (pair 4 j).1 (pair 4 j).2) ∧ (∀ j k : Fin (price 4), j≠k → (pair 4 j).1≠(pair 4 k).1 ∧ (pair 4 j).1≠(pair 4 k).2 ∧ (pair 4 j).2≠(pair 4 k).1 ∧ (pair 4 j).2≠(pair 4 k).2) ∧ (graph 4).edgeFinset.card+price 4=floor 4+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks5 : (∀ j : Fin (price 5), (graph 5).Adj (pair 5 j).1 (pair 5 j).2) ∧ (∀ j k : Fin (price 5), j≠k → (pair 5 j).1≠(pair 5 k).1 ∧ (pair 5 j).1≠(pair 5 k).2 ∧ (pair 5 j).2≠(pair 5 k).1 ∧ (pair 5 j).2≠(pair 5 k).2) ∧ (graph 5).edgeFinset.card+price 5=floor 5+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks6 : (∀ j : Fin (price 6), (graph 6).Adj (pair 6 j).1 (pair 6 j).2) ∧ (∀ j k : Fin (price 6), j≠k → (pair 6 j).1≠(pair 6 k).1 ∧ (pair 6 j).1≠(pair 6 k).2 ∧ (pair 6 j).2≠(pair 6 k).1 ∧ (pair 6 j).2≠(pair 6 k).2) ∧ (graph 6).edgeFinset.card+price 6=floor 6+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks7 : (∀ j : Fin (price 7), (graph 7).Adj (pair 7 j).1 (pair 7 j).2) ∧ (∀ j k : Fin (price 7), j≠k → (pair 7 j).1≠(pair 7 k).1 ∧ (pair 7 j).1≠(pair 7 k).2 ∧ (pair 7 j).2≠(pair 7 k).1 ∧ (pair 7 j).2≠(pair 7 k).2) ∧ (graph 7).edgeFinset.card+price 7=floor 7+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks8 : (∀ j : Fin (price 8), (graph 8).Adj (pair 8 j).1 (pair 8 j).2) ∧ (∀ j k : Fin (price 8), j≠k → (pair 8 j).1≠(pair 8 k).1 ∧ (pair 8 j).1≠(pair 8 k).2 ∧ (pair 8 j).2≠(pair 8 k).1 ∧ (pair 8 j).2≠(pair 8 k).2) ∧ (graph 8).edgeFinset.card+price 8=floor 8+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks9 : (∀ j : Fin (price 9), (graph 9).Adj (pair 9 j).1 (pair 9 j).2) ∧ (∀ j k : Fin (price 9), j≠k → (pair 9 j).1≠(pair 9 k).1 ∧ (pair 9 j).1≠(pair 9 k).2 ∧ (pair 9 j).2≠(pair 9 k).1 ∧ (pair 9 j).2≠(pair 9 k).2) ∧ (graph 9).edgeFinset.card+price 9=floor 9+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks10 : (∀ j : Fin (price 10), (graph 10).Adj (pair 10 j).1 (pair 10 j).2) ∧ (∀ j k : Fin (price 10), j≠k → (pair 10 j).1≠(pair 10 k).1 ∧ (pair 10 j).1≠(pair 10 k).2 ∧ (pair 10 j).2≠(pair 10 k).1 ∧ (pair 10 j).2≠(pair 10 k).2) ∧ (graph 10).edgeFinset.card+price 10=floor 10+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks11 : (∀ j : Fin (price 11), (graph 11).Adj (pair 11 j).1 (pair 11 j).2) ∧ (∀ j k : Fin (price 11), j≠k → (pair 11 j).1≠(pair 11 k).1 ∧ (pair 11 j).1≠(pair 11 k).2 ∧ (pair 11 j).2≠(pair 11 k).1 ∧ (pair 11 j).2≠(pair 11 k).2) ∧ (graph 11).edgeFinset.card+price 11=floor 11+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks12 : (∀ j : Fin (price 12), (graph 12).Adj (pair 12 j).1 (pair 12 j).2) ∧ (∀ j k : Fin (price 12), j≠k → (pair 12 j).1≠(pair 12 k).1 ∧ (pair 12 j).1≠(pair 12 k).2 ∧ (pair 12 j).2≠(pair 12 k).1 ∧ (pair 12 j).2≠(pair 12 k).2) ∧ (graph 12).edgeFinset.card+price 12=floor 12+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks13 : (∀ j : Fin (price 13), (graph 13).Adj (pair 13 j).1 (pair 13 j).2) ∧ (∀ j k : Fin (price 13), j≠k → (pair 13 j).1≠(pair 13 k).1 ∧ (pair 13 j).1≠(pair 13 k).2 ∧ (pair 13 j).2≠(pair 13 k).1 ∧ (pair 13 j).2≠(pair 13 k).2) ∧ (graph 13).edgeFinset.card+price 13=floor 13+1 := by decide +kernel
theorem matchChecks : ∀ i : Fin 14, (∀ j : Fin (price i), (graph i).Adj (pair i j).1 (pair i j).2) ∧ (∀ j k : Fin (price i), j≠k → (pair i j).1≠(pair i k).1 ∧ (pair i j).1≠(pair i k).2 ∧ (pair i j).2≠(pair i k).1 ∧ (pair i j).2≠(pair i k).2) ∧ (graph i).edgeFinset.card+price i=floor i+1 := by
  intro i
  fin_cases i
  · exact matchChecks0
  · exact matchChecks1
  · exact matchChecks2
  · exact matchChecks3
  · exact matchChecks4
  · exact matchChecks5
  · exact matchChecks6
  · exact matchChecks7
  · exact matchChecks8
  · exact matchChecks9
  · exact matchChecks10
  · exact matchChecks11
  · exact matchChecks12
  · exact matchChecks13
theorem matchingFloor (idx : Flag) (T : Finset V) (h : ∀ u v, (graph idx).Adj u v → u∈T ∨ v∈T) : price idx≤T.card := by
  let pick (i : Fin (price idx)) : V := if (pair idx i).1∈T then (pair idx i).1 else (pair idx i).2
  have edge : ∀ i, (graph idx).Adj (pair idx i).1 (pair idx i).2 := (matchChecks idx).1
  have mem (i) : pick i ∈ T := by
    have p := h _ _ (edge i)
    dsimp [pick]
    split <;> aesop
  have distinct : ∀ i j, i≠j → (pair idx i).1≠(pair idx j).1 ∧ (pair idx i).1≠(pair idx j).2 ∧ (pair idx i).2≠(pair idx j).1 ∧ (pair idx i).2≠(pair idx j).2 := (matchChecks idx).2.1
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

end PEqualNP.Outside.L_meta_18059
