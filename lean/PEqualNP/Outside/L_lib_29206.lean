import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29206_aux

def base : List (List ℕ) := [[2, 9], [2, 4], [4, 5], [7, 8], [5, 6], [6, 11], [7, 12], [0, 8], [0, 2], [2, 10], [1, 4], [6, 7], [3, 7]]

inductive Node where
  | leaf : List ℕ → List ℕ → Node
  | branch : ℕ → List ℕ → List (ℕ × ℕ) → Node

inductive NDB where
  | empty : NDB
  | leaf : Node → NDB
  | branch : NDB → NDB → NDB

def ndbGet : ℕ → NDB → ℕ → Option Node
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | d + 1, .branch l r, n => if n % 2 = 0 then ndbGet d l (n / 2) else ndbGet d r (n / 2)
  | _, _, _ => none

def ndbSet : ℕ → NDB → ℕ → Node → NDB
  | 0, _, _, x => .leaf x
  | d + 1, .empty, n, x =>
      if n % 2 = 0 then .branch (ndbSet d .empty (n / 2) x) .empty
      else .branch .empty (ndbSet d .empty (n / 2) x)
  | d + 1, .leaf _, n, x =>
      if n % 2 = 0 then .branch (ndbSet d .empty (n / 2) x) .empty
      else .branch .empty (ndbSet d .empty (n / 2) x)
  | d + 1, .branch l r, n, x =>
      if n % 2 = 0 then .branch (ndbSet d l (n / 2) x) r
      else .branch l (ndbSet d r (n / 2) x)

def ndbOfList (d : ℕ) (t : NDB) (idx : ℕ) : List Node → NDB
  | [] => t
  | x :: rest => ndbOfList d (ndbSet d t idx x) (idx + 1) rest

def hasEdge (extra : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  (decide (v < 13) && (base.getD v []).any (· == w)) || extra.any (fun p => p.1 == v && p.2 == w)

theorem hasEdge_sound {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hb : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (he : ∀ v w, (v, w) ∈ extra → w ∈ M.getD v [])
    {v w : ℕ} (h : hasEdge extra v w = true) : w ∈ M.getD v [] := by
  unfold hasEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨hv, ⟨u, hu, heq⟩⟩⟩ | ⟨p, hp, hpeq⟩
  · have hwu : u = w := beq_iff_eq.mp heq
    subst hwu
    exact hb v hv u hu
  · simp only [beq_iff_eq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    exact he p.1 p.2 hp

def checkLeaf (extra : List (ℕ × ℕ)) (S T : List ℕ) : Bool :=
  S.any (· == 1) &&
  T.any (· == 3) &&
  S.all (fun v => !T.any (· == v)) &&
  S.all (fun v => S.any (fun w => hasEdge extra v w)) &&
  T.all (fun v => T.any (fun w => hasEdge extra v w))

theorem walk (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hs : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ S) ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) := by
  have step (v : {x : ℕ // x ∈ S}) : ∃ w : {x : ℕ // x ∈ S}, w.val ∈ M.getD v.val [] := by
    obtain ⟨w, hw, hEdge⟩ := hs v.val v.property
    exact ⟨⟨w, hw⟩, hEdge⟩
  let f : ℕ → {x : ℕ // x ∈ S} := Nat.rec ⟨a, ha⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (f i).val, rfl, fun i => (f i).property, ?_⟩
  intro i
  exact Classical.choose_spec (step (f i))

theorem checkLeaf_sound {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hb : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (he : ∀ v w, (v, w) ∈ extra → w ∈ M.getD v [])
    {S T : List ℕ} (hc : checkLeaf extra S T = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold checkLeaf at hc
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨a, ha, haEq⟩, ⟨b, hb0, hbEq⟩⟩, hdisj⟩, hs⟩, ht⟩
  have hs0 : 1 ∈ S := haEq ▸ ha
  have ht0 : 3 ∈ T := hbEq ▸ hb0
  have hS_step : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := hs v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  have hT_step : ∀ v ∈ T, ∃ w ∈ T, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := ht v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  obtain ⟨p, hp0, hpS, hpE⟩ := walk M S 1 hs0 hS_step
  obtain ⟨q, hq0, hqT, hqE⟩ := walk M T 3 ht0 hT_step
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpE i, hqE i⟩, ?_⟩
  intro i j heq
  have hnot : (T.any (fun x => x == p i)) = false := hdisj (p i) (hpS i)
  have htrue : (T.any (fun x => x == p i)) = true :=
    List.any_eq_true.mpr ⟨p i, heq ▸ hqT j, beq_self_eq_true (p i)⟩
  rw [hnot] at htrue
  cases htrue

theorem extraNeighborGen (M : List (List ℕ)) (v : ℕ) (known : List ℕ)
    (hlen : known.length < 3) (hcard : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ known := by
  by_contra h
  have hsub : (M.getD v []).toFinset ⊆ known.toFinset := by
    intro w hw
    by_cases hk : w ∈ known
    · exact List.mem_toFinset.mpr hk
    · exact (h ⟨w, List.mem_toFinset.mp hw, hk⟩).elim
  have h1 : (M.getD v []).toFinset.card ≤ known.toFinset.card := Finset.card_le_card hsub
  have h2 : known.toFinset.card ≤ known.length := List.toFinset_card_le known
  omega

def findChild : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (w, ci) :: rest, target => if w == target then some ci else findChild rest target

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def nd0 : List Node := [
  Node.leaf [0,1,9,10] [2,3,4,5,6,7,8],
  Node.leaf [1,2,5,7,8,11] [0,3,4,6,9,10,12],
  Node.leaf [0,1,4,9,10] [2,3,5,6,7,8],
  Node.leaf [1,4] [0,2,3,5,6,7],
  Node.leaf [1,2,4] [0,3,7,9,10],
  Node.leaf [1,2,4] [0,3,7,9],
  Node.leaf [1,2,5,7,11] [0,3,4,6,8,9,10,12],
  Node.leaf [1,2,4] [3,7],
  Node.leaf [0,1,2,5,11] [3,4,6,7],
  Node.leaf [1,2,4] [3,5,6,7],
  Node.leaf [1,2,4] [3,6,7],
  Node.leaf [0,1,2,5,11] [3,4,6,7,9,10],
  Node.leaf [0,1,2,5,11] [3,4,6,7,10],
  Node.leaf [1,2,4] [3,7,11],
  Node.leaf [1,2,4] [3,7,12],
  Node.branch 7 [0,8] [(1,6),(2,6),(3,7),(4,8),(5,9),(6,10),(9,11),(10,12),(11,13),(12,14)],
  Node.leaf [1,2,5,11] [0,3,4,6,7,9,10],
  Node.leaf [0,1,4,6,7] [2,3,5,8,11],
  Node.leaf [1,4,5,11] [0,2,3,7],
  Node.leaf [1,2] [0,3,4,5,6,7,9,10],
  Node.leaf [0,1,4,5,6,7] [2,3,8],
  Node.leaf [1,4,5,11] [0,2,3,6,7],
  Node.leaf [1,2,8] [0,3,4,5,6,7,9,10],
  Node.leaf [0,1,4,5,6,7] [2,3,8,9],
  Node.leaf [0,1,4,5,6,7] [2,3,8,10],
  Node.leaf [0,1,4,5] [2,3,7,8,11],
  Node.leaf [1,2,5] [0,3,4,6,7,9,10],
  Node.leaf [0,1,4,6,7] [2,3,5,8],
  Node.leaf [1,4,5] [0,2,3,7,11],
  Node.leaf [0,1,4,5,7] [2,3,6,8,11,12],
  Node.leaf [1,2,5,8] [0,3,4,6,7,9,10],
  Node.leaf [1,4,5,9] [0,2,3,7,11],
  Node.leaf [1,4,5,10] [0,2,3,7,11],
  Node.leaf [0,1,4,6,7] [2,3,5,8,12],
  Node.branch 5 [6,11] [(0,25),(1,26),(2,26),(3,27),(4,28),(7,29),(8,30),(9,31),(10,32),(12,33)],
  Node.leaf [0,1,4,5,6,7] [2,3,8,12],
  Node.branch 2 [4,5] [(0,18),(1,19),(3,20),(6,21),(7,18),(8,22),(9,23),(10,24),(11,34),(12,35)],
  Node.leaf [1,2,5,8,11] [0,3,4,6,7,9,10],
  Node.leaf [0,1,4,6,7] [2,3,5,8,9,11],
  Node.leaf [0,1,4,6,7] [2,3,5,8,10,11],
  Node.leaf [0,1,4,6,7] [2,3,5,8,11,12],
  Node.branch 11 [6,7] [(0,15),(1,16),(2,16),(3,17),(4,36),(5,16),(8,37),(9,38),(10,39),(12,40)],
  Node.leaf [1,2,4] [0,3,7],
  Node.leaf [1,2,5,7,11] [0,3,4,6,8,12],
  Node.leaf [1,2,5,11] [0,3,4,6,7],
  Node.leaf [1,4,6,7] [0,2,3,5,8,11],
  Node.leaf [0,1,2] [3,4,5,6,7],
  Node.leaf [1,2] [0,3,4,5,6,7],
  Node.leaf [1,4,5,6,7] [0,2,3,8],
  Node.leaf [1,2,8] [0,3,4,5,6,7],
  Node.leaf [1,2,9] [0,3,4,5,6,7],
  Node.leaf [1,2,10] [0,3,4,5,6,7],
  Node.leaf [0,1,2,5] [3,4,6,7],
  Node.leaf [1,2,5] [0,3,4,6,7],
  Node.leaf [1,4,6,7] [0,2,3,5,8],
  Node.leaf [1,4,5,7] [0,2,3,6,8,11,12],
  Node.leaf [1,2,5,8] [0,3,4,6,7],
  Node.leaf [1,2,5,9] [0,3,4,6,7],
  Node.leaf [1,2,5,10] [0,3,4,6,7],
  Node.leaf [1,4,6,7] [0,2,3,5,8,12],
  Node.branch 5 [6,11] [(0,52),(1,53),(2,53),(3,54),(4,28),(7,55),(8,56),(9,57),(10,58),(12,59)],
  Node.leaf [1,4,5,6,7] [0,2,3,8,12],
  Node.branch 2 [4,5] [(0,46),(1,47),(3,48),(6,21),(7,18),(8,49),(9,50),(10,51),(11,60),(12,61)],
  Node.leaf [1,2,5,8,11] [0,3,4,6,7],
  Node.leaf [1,2,5,9,11] [0,3,4,6,7],
  Node.leaf [1,2,5,10,11] [0,3,4,6,7],
  Node.leaf [1,4,6,7] [0,2,3,5,8,11,12],
  Node.branch 11 [6,7] [(0,8),(1,44),(2,44),(3,45),(4,62),(5,44),(8,63),(9,64),(10,65),(12,66)],
  Node.leaf [1,2,5,7,9,11] [0,3,4,6,8,12],
  Node.leaf [1,2,5,7,10,11] [0,3,4,6,8,12],
  Node.branch 7 [0,8] [(1,43),(2,43),(3,7),(4,67),(5,9),(6,10),(9,68),(10,69),(11,13),(12,14)],
  Node.leaf [1,2,4] [0,3,5,6,7],
  Node.leaf [1,2,4] [0,3,6,7],
  Node.leaf [1,2,4] [0,3,7,8],
  Node.leaf [1,2,9] [0,3,4,5,6,7,10],
  Node.leaf [1,2,10] [3,4,5,6,7],
  Node.leaf [1,2,5,9] [0,3,4,6,7,10],
  Node.leaf [1,2,5,10] [3,4,6,7],
  Node.branch 5 [6,11] [(0,52),(1,26),(2,26),(3,54),(4,28),(7,55),(8,30),(9,76),(10,77),(12,59)],
  Node.branch 2 [4,5] [(0,46),(1,19),(3,48),(6,21),(7,18),(8,22),(9,74),(10,75),(11,78),(12,61)],
  Node.leaf [1,2,5,9,11] [0,3,4,6,7,10],
  Node.leaf [1,2,5,10,11] [3,4,6,7],
  Node.branch 11 [6,7] [(0,8),(1,16),(2,16),(3,45),(4,79),(5,16),(8,37),(9,80),(10,81),(12,66)],
  Node.leaf [1,2,5,7,9,11] [0,3,4,6,8,10,12],
  Node.leaf [0,1,4,6,7,9] [2,3,5,8,11],
  Node.leaf [0,1,2] [3,4,5,6,7,10],
  Node.leaf [0,1,4,5,6,7,9] [2,3,8],
  Node.leaf [0,1,4,5,6,7,9] [2,3,8,10],
  Node.leaf [0,1,2,5] [3,4,6,7,10],
  Node.leaf [0,1,4,6,7,9] [2,3,5,8],
  Node.leaf [1,4,5,7,10] [0,2,3,6,8,11,12],
  Node.leaf [0,1,4,6,7,9] [2,3,5,8,12],
  Node.branch 5 [6,11] [(0,88),(1,26),(2,26),(3,89),(4,28),(7,90),(8,30),(9,76),(10,32),(12,91)],
  Node.leaf [0,1,4,5,6,7,9] [2,3,8,12],
  Node.branch 2 [4,5] [(0,85),(1,19),(3,86),(6,21),(7,18),(8,22),(9,74),(10,87),(11,92),(12,93)],
  Node.leaf [0,1,4,6,7,9] [2,3,5,8,10,11],
  Node.leaf [0,1,4,6,7,9] [2,3,5,8,11,12],
  Node.branch 11 [6,7] [(0,12),(1,16),(2,16),(3,84),(4,94),(5,16),(8,37),(9,80),(10,95),(12,96)],
  Node.branch 7 [0,8] [(1,6),(2,6),(3,7),(4,82),(5,9),(6,10),(9,83),(10,97),(11,13),(12,14)],
  Node.leaf [1,2,4] [0,3,7,11],
  Node.leaf [1,2,4] [0,3,7,12],
  Node.branch 0 [2,9] [(1,41),(3,42),(4,70),(5,71),(6,72),(7,42),(8,73),(10,98),(11,99),(12,100)],
  Node.leaf [1,2,5,7,11] [0,3,4,6,8,9,12],
  Node.leaf [1,2,5,11] [0,3,4,6,7,9],
  Node.leaf [1,2] [0,3,4,5,6,7,9],
  Node.leaf [1,2,8] [0,3,4,5,6,7,9],
  Node.leaf [1,2,9] [3,4,5,6,7],
  Node.leaf [1,2,10] [0,3,4,5,6,7,9],
  Node.leaf [1,2,5] [0,3,4,6,7,9],
  Node.leaf [1,2,5,8] [0,3,4,6,7,9],
  Node.leaf [1,2,5,9] [3,4,6,7],
  Node.leaf [1,2,5,10] [0,3,4,6,7,9],
  Node.branch 5 [6,11] [(0,52),(1,108),(2,108),(3,54),(4,28),(7,55),(8,109),(9,110),(10,111),(12,59)],
  Node.branch 2 [4,5] [(0,46),(1,104),(3,48),(6,21),(7,18),(8,105),(9,106),(10,107),(11,112),(12,61)],
  Node.leaf [1,2,5,8,11] [0,3,4,6,7,9],
  Node.leaf [1,2,5,9,11] [3,4,6,7],
  Node.leaf [1,2,5,10,11] [0,3,4,6,7,9],
  Node.branch 11 [6,7] [(0,8),(1,103),(2,103),(3,45),(4,113),(5,103),(8,114),(9,115),(10,116),(12,66)],
  Node.leaf [0,1,2,5,11] [3,4,6,7,9],
  Node.leaf [0,1,2] [3,4,5,6,7,9],
  Node.leaf [0,1,2,5] [3,4,6,7,9],
  Node.leaf [1,4,5,7,9] [0,2,3,6,8,11,12],
  Node.branch 5 [6,11] [(0,120),(1,108),(2,108),(3,27),(4,28),(7,121),(8,109),(9,31),(10,111),(12,33)],
  Node.branch 2 [4,5] [(0,119),(1,104),(3,20),(6,21),(7,18),(8,105),(9,23),(10,107),(11,122),(12,35)],
  Node.branch 11 [6,7] [(0,118),(1,103),(2,103),(3,17),(4,123),(5,103),(8,114),(9,38),(10,116),(12,40)],
  Node.branch 0 [2,9] [(1,124),(3,42),(4,68),(5,71),(6,72),(7,42),(8,73),(10,83),(11,99),(12,100)],
  Node.leaf [1,2,5,7,10,11] [0,3,4,6,8,9,12],
  Node.branch 7 [0,8] [(1,102),(2,102),(3,7),(4,117),(5,9),(6,10),(9,125),(10,126),(11,13),(12,14)],
  Node.leaf [1,2,4] [0,3,5,6,7,9],
  Node.leaf [1,2,4] [0,3,6,7,9],
  Node.leaf [1,2,4] [0,3,7,8,9],
  Node.leaf [1,2,4] [0,3,7,9,11],
  Node.leaf [1,2,4] [0,3,7,9,12],
  Node.branch 9 [2,10] [(0,5),(1,101),(3,5),(4,127),(5,128),(6,129),(7,5),(8,130),(11,131),(12,132)],
  Node.leaf [1,2,4] [0,3,5,6,7,9,10],
  Node.leaf [1,2,4] [0,3,6,7,9,10],
  Node.leaf [1,2,4] [0,3,7,8,9,10],
  Node.leaf [1,2,4] [0,3,7,9,10,11],
  Node.leaf [1,2,4] [0,3,7,9,10,12],
  Node.branch 10 [1,4] [(0,4),(2,133),(3,4),(5,134),(6,135),(7,4),(8,136),(9,4),(11,137),(12,138)],
  Node.leaf [1,2,4] [3,7,8],
  Node.leaf [0,1,2,5,7,11] [3,4,6,8,12],
  Node.leaf [1,2,4] [3,5,6,7,8],
  Node.leaf [1,2,4] [3,6,7,8],
  Node.leaf [0,1,2,5,7,11] [3,4,6,8,9,10,12],
  Node.leaf [0,1,2,5,7,11] [3,4,6,8,10,12],
  Node.leaf [1,2,4] [3,7,8,11],
  Node.leaf [1,2,4] [3,7,8,12],
  Node.branch 8 [0,2] [(1,139),(3,140),(4,141),(5,142),(6,143),(7,140),(9,144),(10,145),(11,146),(12,147)],
  Node.leaf [0,1,4,6,9,10,12] [2,3,5,7,8,11],
  Node.leaf [1,2,5,6,12] [0,3,4,7,9,10],
  Node.leaf [1,4,6,12] [0,2,3,5,7,11],
  Node.leaf [1,2,5,6,8,12] [0,3,4,7,9,10],
  Node.leaf [1,4,6,9,10,12] [0,2,3,5,7,11],
  Node.leaf [1,4,6,10,12] [0,2,3,5,7,11],
  Node.leaf [1,2,5,6,11,12] [0,3,4,7,9,10],
  Node.branch 12 [3,7] [(0,149),(1,150),(2,150),(4,151),(5,150),(6,150),(8,152),(9,153),(10,154),(11,155)],
  Node.leaf [0,1,4,7,9,10] [2,3,5,6,8,12],
  Node.leaf [1,2,5,6,12] [0,3,4,7,8,9,10],
  Node.leaf [0,1,4,6,9,10] [2,3,5,7,8,11],
  Node.leaf [1,2,5,6] [0,3,4,7,8,9,10],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7,9,10],
  Node.leaf [1,2,5,6,7] [0,3,4,8,9,10],
  Node.leaf [1,2,4,5,6,8,12] [3,7],
  Node.leaf [1,2,6,8,12] [0,3,4,5,7,9,10,11],
  Node.leaf [1,2,6,8,11,12] [0,3,4,5,7,9,10],
  Node.leaf [1,2,5,8,12] [0,3,4,6,7,9,10],
  Node.branch 5 [6,11] [(0,52),(1,26),(2,26),(3,165),(4,165),(7,165),(8,30),(9,110),(10,77),(12,166)],
  Node.leaf [1,2,8,12] [0,3,4,5,6,7,9,10],
  Node.branch 2 [4,5] [(0,46),(1,19),(3,18),(6,164),(7,18),(8,22),(9,106),(10,75),(11,167),(12,168)],
  Node.leaf [1,2,5,8,11,12] [0,3,4,6,7,9,10],
  Node.branch 11 [6,7] [(0,8),(1,16),(2,16),(3,45),(4,169),(5,16),(8,37),(9,115),(10,81),(12,170)],
  Node.leaf [1,2,4,6,8,12] [3,5,7,11],
  Node.leaf [1,2,4,8] [3,6,7],
  Node.leaf [0,1,4,6,8,12] [2,3,5,7,9,11],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7],
  Node.leaf [1,2,5,6,7,9] [0,3,4,8],
  Node.leaf [1,2,4,6,8,12] [0,3,5,7,11],
  Node.leaf [1,2,4,8] [0,3,6,7],
  Node.leaf [1,2,4,5,6,7,9] [0,3,8],
  Node.leaf [1,2,5,6,7,9] [0,3,4,8,10],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7,11],
  Node.leaf [1,2,4,8] [0,3,7,12],
  Node.branch 0 [2,9] [(1,174),(3,175),(4,176),(5,177),(6,178),(7,175),(8,179),(10,180),(11,181),(12,182)],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7,9],
  Node.leaf [0,1,4,6,8,9,12] [2,3,5,7,10,11],
  Node.leaf [1,2,5,6,7,10] [0,3,4,8,9],
  Node.leaf [1,2,4,6,8,12] [0,3,5,7,9,11],
  Node.leaf [1,2,4,8] [0,3,6,7,9],
  Node.leaf [1,2,4,5,6,7,10] [0,3,8,9],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7,9,11],
  Node.leaf [1,2,4,8] [0,3,7,9,12],
  Node.branch 9 [2,10] [(0,184),(1,185),(3,184),(4,186),(5,187),(6,188),(7,184),(8,189),(11,190),(12,191)],
  Node.leaf [1,2,4,5,6,8,12] [3,7,11],
  Node.leaf [1,2,4,8] [3,7,12],
  Node.branch 7 [0,8] [(1,162),(2,162),(3,163),(4,171),(5,172),(6,173),(9,183),(10,192),(11,193),(12,194)],
  Node.leaf [1,2,4,6,8,12] [0,3,5,7,9,10,11],
  Node.leaf [1,2,4,8] [0,3,6,7,9,10],
  Node.leaf [1,2,4,5,6,7] [0,3,8,9,10],
  Node.leaf [1,2,4,5,6,7,9] [0,3,8,10]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def nd1 : List Node := [
  Node.branch 0 [2,9] [(1,174),(3,175),(4,176),(5,177),(6,178),(7,175),(8,179),(10,199),(11,181),(12,182)],
  Node.leaf [1,2,4,5,11] [0,3,7,8,9,10],
  Node.leaf [1,2,5,9,11] [3,4,6,7,10],
  Node.branch 11 [6,7] [(0,12),(1,201),(2,201),(3,84),(4,201),(5,201),(8,37),(9,202),(10,95),(12,170)],
  Node.branch 9 [2,10] [(0,184),(1,203),(3,184),(4,186),(5,187),(6,188),(7,184),(8,189),(11,190),(12,191)],
  Node.branch 7 [0,8] [(1,198),(2,198),(3,163),(4,198),(5,172),(6,173),(9,200),(10,204),(11,193),(12,194)],
  Node.leaf [1,2,4,5,6,8,12] [0,3,7,9,10,11],
  Node.leaf [1,2,4,8] [0,3,7,9,10,12],
  Node.branch 10 [1,4] [(0,161),(2,195),(3,161),(5,196),(6,197),(7,161),(8,205),(9,161),(11,206),(12,207)],
  Node.leaf [1,4,6] [0,2,3,5,7,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9,10],
  Node.leaf [1,2,4,5,6,8] [3,7],
  Node.leaf [1,2,6,8] [0,3,4,5,7,9,10,11],
  Node.leaf [1,2,6,8,11] [0,3,4,5,7,9,10],
  Node.branch 5 [6,11] [(0,52),(1,26),(2,26),(3,213),(4,213),(7,213),(8,30),(9,110),(10,77),(12,166)],
  Node.branch 2 [4,5] [(0,46),(1,19),(3,18),(6,212),(7,18),(8,22),(9,106),(10,75),(11,214),(12,168)],
  Node.branch 11 [6,7] [(0,8),(1,16),(2,16),(3,45),(4,215),(5,16),(8,37),(9,115),(10,81),(12,170)],
  Node.leaf [1,2,4,6,8] [3,5,7,11],
  Node.leaf [0,1,4,6,8] [2,3,5,7,9,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7],
  Node.leaf [1,2,4,6,8] [0,3,5,7,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,12],
  Node.branch 0 [2,9] [(1,218),(3,219),(4,176),(5,220),(6,178),(7,219),(8,179),(10,180),(11,221),(12,222)],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9],
  Node.leaf [0,1,4,6,8,9] [2,3,5,7,10,11],
  Node.leaf [1,2,4,6,8] [0,3,5,7,9,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9,12],
  Node.branch 9 [2,10] [(0,224),(1,225),(3,224),(4,186),(5,226),(6,188),(7,224),(8,189),(11,227),(12,228)],
  Node.leaf [1,2,4,5,6,8] [3,7,11],
  Node.leaf [1,2,4,5,6,8] [3,7,12],
  Node.branch 7 [0,8] [(1,162),(2,162),(3,211),(4,216),(5,217),(6,173),(9,223),(10,229),(11,230),(12,231)],
  Node.leaf [1,2,4,6,8] [0,3,5,7,9,10,11],
  Node.branch 0 [2,9] [(1,218),(3,219),(4,176),(5,220),(6,178),(7,219),(8,179),(10,199),(11,221),(12,222)],
  Node.branch 9 [2,10] [(0,224),(1,203),(3,224),(4,186),(5,226),(6,188),(7,224),(8,189),(11,227),(12,228)],
  Node.branch 7 [0,8] [(1,198),(2,198),(3,211),(4,198),(5,217),(6,173),(9,234),(10,235),(11,230),(12,231)],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9,10,11],
  Node.leaf [1,2,4,5,6,8] [0,3,7,9,10,12],
  Node.branch 10 [1,4] [(0,210),(2,232),(3,210),(5,233),(6,197),(7,210),(8,236),(9,210),(11,237),(12,238)],
  Node.leaf [1,4,6,9,10] [0,2,3,5,7,11],
  Node.leaf [1,4,6,10] [0,2,3,5,7,11],
  Node.leaf [1,2,5,6,11] [0,3,4,7,8,9,10],
  Node.branch 6 [7,12] [(0,159),(1,160),(2,160),(3,208),(4,209),(5,160),(8,239),(9,240),(10,241),(11,242)],
  Node.leaf [1,2,5,6,11,12] [0,3,4,7,8,9,10],
  Node.branch 12 [3,7] [(0,149),(1,158),(2,158),(4,151),(5,158),(6,158),(8,243),(9,153),(10,154),(11,244)],
  Node.leaf [1,4,9,10] [0,2,3,5,6,7],
  Node.leaf [1,4,10] [0,2,3,5,6,7],
  Node.leaf [0,1,4,7,9,10,11] [2,3,5,6,8,12],
  Node.leaf [1,2,5,6] [0,3,4,7,9,10,12],
  Node.leaf [0,1,4,7,9,10,12] [2,3,5,6,8],
  Node.leaf [1,2,5,6,8] [0,3,4,7,9,10,12],
  Node.leaf [1,2,5,6,11] [0,3,4,7,9,10,12],
  Node.branch 6 [7,12] [(0,159),(1,249),(2,249),(3,250),(4,209),(5,249),(8,251),(9,240),(10,241),(11,252)],
  Node.branch 4 [5,6] [(0,2),(1,3),(2,148),(3,156),(7,157),(8,245),(9,246),(10,247),(11,248),(12,253)],
  Node.leaf [1,4,6,7,8] [0,2,3,5,11],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,11],
  Node.leaf [1,4,5,6,7,8] [0,2,3],
  Node.leaf [0,1,4,5,6,7,9,10] [2,3],
  Node.leaf [1,4,5,6,7,8] [2,3,9],
  Node.leaf [1,4,5,6,7,8] [2,3,10],
  Node.leaf [0,1,4,5,9,10] [2,3,6,7,8,11],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5],
  Node.leaf [1,4,5] [0,2,3,6,7,11],
  Node.leaf [0,1,4,5,7,9,10] [2,3,6,11,12],
  Node.leaf [1,4,5,9,10] [0,2,3,6,7,11],
  Node.leaf [1,4,5,10] [0,2,3,6,7,11],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,12],
  Node.branch 5 [6,11] [(0,261),(1,26),(2,26),(3,262),(4,263),(7,264),(8,30),(9,265),(10,266),(12,267)],
  Node.leaf [0,1,4,5,6,7,9,10] [2,3,12],
  Node.branch 2 [4,5] [(0,257),(1,19),(3,258),(6,21),(7,18),(8,22),(9,259),(10,260),(11,268),(12,269)],
  Node.leaf [1,4,6,7,8] [2,3,5,9,11],
  Node.leaf [1,4,6,7,8] [2,3,5,10,11],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,11,12],
  Node.branch 11 [6,7] [(0,255),(1,16),(2,16),(3,256),(4,270),(5,16),(8,37),(9,271),(10,272),(12,273)],
  Node.branch 10 [1,4] [(0,4),(2,274),(3,4),(5,134),(6,135),(7,4),(8,136),(9,4),(11,137),(12,138)],
  Node.branch 8 [0,2] [(1,275),(3,140),(4,141),(5,142),(6,143),(7,140),(9,144),(10,145),(11,146),(12,147)],
  Node.leaf [0,1,4,7,9,10] [2,3,5,6,12],
  Node.leaf [0,1,4,8,9,10] [2,3,5,6,12],
  Node.leaf [0,1,4,7,9,10,11] [2,3,5,6,12],
  Node.leaf [0,1,4,7,9,10,12] [2,3,5,6],
  Node.branch 6 [7,12] [(0,159),(1,249),(2,249),(3,280),(4,209),(5,249),(8,251),(9,240),(10,241),(11,252)],
  Node.branch 4 [5,6] [(0,2),(1,3),(2,276),(3,156),(7,277),(8,278),(9,246),(10,247),(11,279),(12,281)],
  Node.leaf [0,1,2,5,7,11] [3,4,6,12],
  Node.leaf [0,1,2] [3,5,6,12],
  Node.leaf [0,1,4,5,6,7,9,10] [2,3,8],
  Node.leaf [0,1,4,5,7,9,10,11] [2,3,6,8,12],
  Node.leaf [0,1,2,7] [3,5,6,12],
  Node.leaf [1,2,9] [3,5,6,12],
  Node.leaf [1,2,10] [3,5,6,12],
  Node.leaf [0,1,2,7,11] [3,5,6,12],
  Node.leaf [0,1,4,5,6,7,9,10] [2,3,8,12],
  Node.branch 2 [4,5] [(0,284),(1,19),(3,285),(6,286),(7,287),(8,22),(9,288),(10,289),(11,290),(12,291)],
  Node.leaf [0,1,2,4,5,7,11] [3,6,12],
  Node.leaf [0,1,2,5,7,11] [3,4,6,9,10,12],
  Node.leaf [0,1,2,5,7,11] [3,4,6,10,12],
  Node.leaf [0,1,2,4,5] [3,6,11,12],
  Node.leaf [1,2,4,5] [3,6,11,12],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,8],
  Node.leaf [0,1,2,4,5,7] [3,6,11,12],
  Node.leaf [1,2,4,5,8] [3,6,11,12],
  Node.leaf [1,2,4,5,9] [3,6,11,12],
  Node.leaf [1,2,4,5,10] [3,6,11,12],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,8,12],
  Node.branch 5 [6,11] [(0,296),(1,297),(2,297),(3,298),(4,297),(7,299),(8,300),(9,301),(10,302),(12,303)],
  Node.leaf [0,1,2,4,5,6,7] [3,12],
  Node.branch 3 [7,8] [(0,1),(1,254),(2,282),(4,283),(5,292),(6,293),(9,294),(10,295),(11,304),(12,305)],
  Node.leaf [0,1,5,7,9,10,11] [2,3,4,6,8,12],
  Node.leaf [0,1,6,7,9,10] [2,3,4,8],
  Node.leaf [0,1,6,7,9,10] [2,3,4,8,12],
  Node.branch 4 [5,6] [(0,2),(1,3),(2,308),(3,308),(7,157),(8,308),(9,246),(10,247),(11,248),(12,309)],
  Node.leaf [0,1,7,9,10] [2,3,4,5,6,8,12],
  Node.leaf [0,1,8,9,10] [2,3,4,5,6,7],
  Node.leaf [0,1,8,9,10] [3,7],
  Node.leaf [0,1,8,9,10] [3,4,5,6,7],
  Node.leaf [0,1,8,9,10] [3,5,6,7],
  Node.leaf [0,1,8,9,10] [3,6,7],
  Node.leaf [0,1,8] [2,3,4,5,6,7,9],
  Node.leaf [0,1,2] [3,4,5,6,7,9,10],
  Node.leaf [1,2] [0,3,5,6,7],
  Node.leaf [0,1,4,5,7,11] [2,3,6,8,12],
  Node.leaf [1,2,7,9] [0,3,5,6,8,12],
  Node.leaf [1,2,8] [0,3,5,6,7],
  Node.leaf [1,2,9] [0,3,5,6,7],
  Node.leaf [1,2,10] [0,3,5,6,7],
  Node.leaf [1,2,7,9,11] [0,3,5,6,8,12],
  Node.branch 2 [4,5] [(0,318),(1,319),(3,20),(6,320),(7,321),(8,322),(9,323),(10,324),(11,325),(12,35)],
  Node.leaf [1,2,4,5,7,9,11] [0,3,6,8,12],
  Node.leaf [1,2,4,5,11] [0,3,7],
  Node.leaf [1,2,4,5,8,11] [0,3,7],
  Node.leaf [1,2,4,5,9,11] [0,3,7],
  Node.leaf [1,2,4,5,10,11] [0,3,7],
  Node.branch 11 [6,7] [(0,11),(1,328),(2,328),(3,17),(4,328),(5,328),(8,329),(9,330),(10,331),(12,40)],
  Node.leaf [0,1,8,10] [2,3,4,5,6,7,9],
  Node.leaf [0,1,2,5] [3,4,6,7,9,10],
  Node.leaf [1,2,4,5] [0,3,7,11],
  Node.leaf [1,2,4,5,7,9] [0,3,6,8,11,12],
  Node.leaf [1,2,4,5,8] [0,3,7,11],
  Node.leaf [1,2,4,5,9] [0,3,7,11],
  Node.leaf [1,2,4,5,10] [0,3,7,11],
  Node.branch 5 [6,11] [(0,334),(1,335),(2,335),(3,298),(4,335),(7,336),(8,337),(9,338),(10,339),(12,303)],
  Node.leaf [1,2,4,5,6,7,9] [0,3,8,12],
  Node.branch 0 [2,9] [(1,317),(3,179),(4,68),(5,326),(6,327),(7,332),(8,317),(10,333),(11,340),(12,341)],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,8,11],
  Node.leaf [1,2,9] [3,4,5,6,7,10],
  Node.leaf [1,8] [0,2,3,4,5,6,7],
  Node.leaf [1,2,4,5,11] [3,7,8],
  Node.leaf [1,2,10] [3,4,5,6,7,8],
  Node.leaf [1,2,10] [3,5,6,7,8],
  Node.leaf [1,2,4,5,11] [3,6,7,8],
  Node.leaf [1,8,9,10] [0,2,3,4,5,6,7],
  Node.leaf [1,8,10] [0,2,3,4,5,6,7],
  Node.leaf [1,2,10] [3,7,8,11],
  Node.leaf [1,2,4,5,11] [3,7,8,12],
  Node.branch 8 [0,2] [(1,345),(3,346),(4,347),(5,348),(6,349),(7,346),(9,350),(10,351),(11,352),(12,353)],
  Node.leaf [1,2,5,9] [3,4,6,7,10],
  Node.branch 5 [6,11] [(0,88),(1,26),(2,26),(3,298),(4,28),(7,90),(8,30),(9,355),(10,32),(12,303)],
  Node.leaf [1,4,5,11] [0,2,3,7,12],
  Node.branch 2 [4,5] [(0,85),(1,19),(3,18),(6,21),(7,18),(8,22),(9,344),(10,354),(11,356),(12,357)],
  Node.leaf [1,2,4,5,10,11] [3,7,8],
  Node.leaf [1,2,5,10,11] [3,4,6,7,8],
  Node.leaf [1,5,8,10,11] [0,2,3,4,6,7],
  Node.leaf [1,2,4,5,10,11] [3,6,7,8],
  Node.leaf [1,8,10,11] [0,2,3,4,5,6,7],
  Node.leaf [1,2,4,5,10,11] [3,7,8,12],
  Node.branch 8 [0,2] [(1,345),(3,359),(4,360),(5,361),(6,362),(7,359),(9,350),(10,351),(11,363),(12,364)],
  Node.leaf [0,1,4,6,7,9,10] [2,3,5,8,11,12],
  Node.branch 11 [6,7] [(0,12),(1,16),(2,16),(3,343),(4,358),(5,16),(8,37),(9,202),(10,365),(12,366)],
  Node.leaf [0,1,8,9,10] [3,7,11],
  Node.leaf [0,1,8,9,10] [3,7,12],
  Node.branch 7 [0,8] [(1,6),(2,312),(3,313),(4,314),(5,315),(6,316),(9,342),(10,367),(11,368),(12,369)],
  Node.leaf [0,1,8,9,10] [2,3,4,5,6,12],
  Node.leaf [0,1,8,9,10] [3,5,6,12],
  Node.leaf [0,1,8,9,10] [3,6,11,12],
  Node.branch 3 [7,8] [(0,1),(1,370),(2,371),(4,283),(5,372),(6,293),(9,294),(10,295),(11,373),(12,305)],
  Node.leaf [1,9,10] [0,2,3,4,5,6,7],
  Node.leaf [1,10] [0,2,3,4,5,6,7],
  Node.leaf [0,1,7,9,10,11] [2,3,4,5,6,8,12],
  Node.leaf [0,1,7,9,10,12] [2,3,4,5,6,8],
  Node.leaf [0,1,7,9,10,12] [2,3,4,5,6,8,11],
  Node.branch 6 [7,12] [(0,159),(1,209),(2,378),(3,378),(4,209),(5,378),(8,378),(9,240),(10,241),(11,379)],
  Node.branch 1 [2,4] [(0,0),(3,306),(5,307),(6,310),(7,311),(8,374),(9,375),(10,376),(11,377),(12,380)]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def allNodes : List Node := nd0 ++ nd1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def ndb : NDB := ndbOfList 9 .empty 0 allNodes

set_option maxRecDepth 200000 in
def checkNode : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, extra, idx =>
      match ndbGet 9 ndb idx with
      | none => false
      | some (Node.leaf S T) => checkLeaf extra S T
      | some (Node.branch v known ch) =>
          decide (v < 13) &&
          decide (known.length < 3) &&
          (List.range 13).all (fun w =>
            w == v || known.any (· == w) ||
            match findChild ch w with
            | some ci => checkNode fuel ((v, w) :: extra) ci
            | none => false)

theorem checkNode_sound (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 13 →
      (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∀ (fuel : ℕ) (extra : List (ℕ × ℕ)) (idx : ℕ),
      (∀ a b, (a, b) ∈ extra → b ∈ M.getD a []) →
      checkNode fuel extra idx = true →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hc; simp [checkNode] at hc
  | succ fuel ih =>
    intro extra idx he hc
    unfold checkNode at hc
    cases hnd : ndbGet 9 ndb idx with
    | none => simp [hnd] at hc
    | some nd =>
      rw [hnd] at hc
      cases nd with
      | leaf S T =>
        exact checkLeaf_sound (fun v hv => (h v hv).1) he hc
      | branch v known ch =>
        dsimp only at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, List.any_eq_true] at hc
        rcases hc with ⟨⟨hv, hlen⟩, hall⟩
        obtain ⟨w, hwM, hwNotKnown⟩ := extraNeighborGen M v known hlen (h v hv).2.2
        obtain ⟨hwLt, hwNe⟩ := (h v hv).2.1 w hwM
        have hwRule := hall w (List.mem_range.mpr hwLt)
        rcases hwRule with (hweqv | ⟨k, hk, hkeq⟩) | hch
        · exact absurd hweqv hwNe
        · have : w ∈ known := hkeq ▸ hk
          exact absurd this hwNotKnown
        · cases hf : findChild ch w with
          | none => simp [hf] at hch
          | some ci =>
            simp [hf] at hch
            have he' : ∀ a b, (a, b) ∈ (v, w) :: extra → b ∈ M.getD a [] := by
              intro a b hab
              rcases List.mem_cons.mp hab with hEq | hTail
              · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact hwM
              · exact he a b hTail
            exact ih ((v, w) :: extra) ci he' hch

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcert : checkNode 13 [] 381 = true := by decide +kernel

end PEqualNP.Outside.L_lib_29206_aux

theorem PEqualNP.Outside.L_lib_29206 : (let N : List (List ℕ) := [[2, 9], [2, 4], [4, 5], [7, 8], [5, 6], [6, 11], [7, 12], [0, 8], [0, 2], [2, 10], [1, 4], [6, 7], [3, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29206_aux.checkNode_sound M h 13 [] 381 (fun _ _ hx => by cases hx) PEqualNP.Outside.L_lib_29206_aux.hcert
