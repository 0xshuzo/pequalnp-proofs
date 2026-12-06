import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29191_aux

def base : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]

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
  S.any (· == 0) &&
  T.any (· == 2) &&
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
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold checkLeaf at hc
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨a, ha, haEq⟩, ⟨b, hb0, hbEq⟩⟩, hdisj⟩, hs⟩, ht⟩
  have hs0 : 0 ∈ S := haEq ▸ ha
  have ht0 : 2 ∈ T := hbEq ▸ hb0
  have hS_step : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := hs v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  have hT_step : ∀ v ∈ T, ∃ w ∈ T, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := ht v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  obtain ⟨p, hp0, hpS, hpE⟩ := walk M S 0 hs0 hS_step
  obtain ⟨q, hq0, hqT, hqE⟩ := walk M T 2 ht0 hT_step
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
  Node.leaf [0,7,8] [1,2,3,4,5,6,12],
  Node.leaf [0,3,5,7,8,10] [1,2,4,6,11,12],
  Node.leaf [0,4,6,7,8,11] [1,2,3,5,10],
  Node.leaf [0,1,3,7,9,10] [2,4,5],
  Node.leaf [0,4,6,7,8,11] [2,3,5,10],
  Node.leaf [0,1,3,8,9,10] [2,4,5,7],
  Node.leaf [0,1,3,7,9,10] [2,4,5,8],
  Node.leaf [0,4,6,7,8,11] [2,3,5,9,10],
  Node.leaf [0,1,3,7,9,10] [2,4,5,11],
  Node.leaf [0,4,6,7,8,11] [1,2,3,5,10,12],
  Node.branch 5 [0,6] [(1,2),(2,3),(3,4),(4,3),(7,5),(8,6),(9,7),(10,4),(11,8),(12,9)],
  Node.leaf [0,4,5,7,8] [1,2,3,10],
  Node.leaf [0,4,5,7,8] [2,3,10],
  Node.leaf [0,4,5,7,8] [1,2,3,6,10,12],
  Node.leaf [0,4,5,8] [2,3,7,10],
  Node.leaf [0,1,3,7,8,9,10] [2,4,5],
  Node.leaf [0,1,3,9] [2,4,5,8],
  Node.leaf [0,4,5,7,8] [1,2,3],
  Node.leaf [0,4,5,7,8] [2,3],
  Node.leaf [0,1,9] [2,3,4,5,8],
  Node.leaf [0,1,4,5,9] [2,3,8,10],
  Node.leaf [0,1,5,9] [2,3,8,10],
  Node.leaf [0,1,6,9] [2,3,4,5,8],
  Node.leaf [0,1,7,9] [2,3,4,5,8],
  Node.leaf [0,1,8,9] [2,3,4,5,6,12],
  Node.leaf [0,1,8,9] [2,3,4,5,6,7,12],
  Node.leaf [0,1,3,5,9] [2,4,6,8,11,12],
  Node.leaf [0,1] [2,3,4,5,6,9,12],
  Node.leaf [0,1,3,8,10] [2,4,5,6,9,12],
  Node.leaf [0,1,4,5] [2,3,8,10],
  Node.leaf [0,1,5] [2,3,4,6,9,11,12],
  Node.leaf [0,1,6] [2,3,4,5,8],
  Node.leaf [0,1,7] [2,3,4,5,6,9,12],
  Node.leaf [0,1,8] [2,3,4,5,6,9,12],
  Node.leaf [0,1,5,10] [2,3,4,6,9,11,12],
  Node.leaf [0,1,5,11] [2,3,8,10],
  Node.leaf [0,1,12] [2,3,4,5,8],
  Node.branch 1 [2,9] [(0,27),(3,28),(4,29),(5,30),(6,31),(7,32),(8,33),(10,34),(11,35),(12,36)],
  Node.leaf [0,1,8,9] [2,3,4,5,6,10,12],
  Node.leaf [0,1,8,9] [2,3,4,5,6,11,12],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,26),(9,37),(10,38),(11,39)],
  Node.leaf [0,1,4,6,9,10,11] [2,3,5,8],
  Node.leaf [0,1,5,9,11] [2,3,8,10],
  Node.leaf [0,1,9,12] [2,3,4,5,8],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,20),(5,21),(6,22),(7,23),(8,40),(10,41),(11,42),(12,43)],
  Node.leaf [0,4,5,7,8] [1,2,3,6,12],
  Node.leaf [0,4,5,8] [2,3,7],
  Node.leaf [0,1,4,5,9] [2,3,8],
  Node.leaf [0,1,5,9] [2,3,8],
  Node.leaf [0,1,3,5,9,10] [2,4,6,8,11,12],
  Node.leaf [0,1,3,8] [2,4,5,6,9,12],
  Node.leaf [0,1,4,5] [2,3,8],
  Node.leaf [0,1,5,11] [2,3,8],
  Node.branch 1 [2,9] [(0,27),(3,50),(4,51),(5,30),(6,31),(7,32),(8,33),(10,34),(11,52),(12,36)],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,49),(9,53),(10,38),(11,39)],
  Node.leaf [0,1,4,5,9,10] [2,3,8],
  Node.leaf [0,1,5,9,11] [2,3,8],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,47),(5,48),(6,22),(7,23),(8,54),(10,55),(11,56),(12,43)],
  Node.leaf [0,4,5,7,8] [2,3,9],
  Node.leaf [0,4,5,7,8] [1,2,3,6,11,12],
  Node.leaf [0,4,5,7,8] [1,2,3,12],
  Node.branch 3 [4,10] [(0,16),(1,17),(2,18),(5,44),(6,45),(7,46),(8,57),(9,58),(11,59),(12,60)],
  Node.leaf [0,1,3,7,9] [2,4,5,8],
  Node.leaf [0,1,4,5,7,9] [2,3,8,10],
  Node.leaf [0,1,5,7,9] [2,3,8,10],
  Node.leaf [0,1,6,7,9] [2,3,4,5,8],
  Node.leaf [0,1,3,5,7,9] [2,4,6,11,12],
  Node.leaf [0,1,7,8,9] [2,3,4,5,6,12],
  Node.leaf [0,1,3,7,8,9,10] [2,4,5,6,12],
  Node.leaf [0,1,3,5,7,9] [2,4,6,8,11,12],
  Node.leaf [0,1,3,5,7] [2,4,6,9,11,12],
  Node.leaf [0,1,4,5,7] [2,3,8,10],
  Node.leaf [0,1,5,7] [2,3,4,6,9,11,12],
  Node.leaf [0,1,6,7] [2,3,4,5,8],
  Node.leaf [0,1,7,8] [2,3,4,5,6,9,12],
  Node.leaf [0,1,5,7,10] [2,3,4,6,9,11,12],
  Node.leaf [0,1,5,7,11] [2,3,8,10],
  Node.leaf [0,1,7,12] [2,3,4,5,8],
  Node.branch 1 [2,9] [(0,32),(3,70),(4,71),(5,72),(6,73),(7,32),(8,74),(10,75),(11,76),(12,77)],
  Node.leaf [0,1,3,5,7,9] [2,4,6,10,11,12],
  Node.branch 12 [0,1] [(2,66),(3,67),(4,66),(5,68),(6,66),(7,25),(8,69),(9,78),(10,79),(11,66)],
  Node.leaf [0,1,4,6,7,9,10,11] [2,3,5,8],
  Node.leaf [0,1,5,7,9,11] [2,3,8,10],
  Node.leaf [0,1,7,9,12] [2,3,4,5,8],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,63),(5,64),(6,65),(7,23),(8,80),(10,81),(11,82),(12,83)],
  Node.leaf [0,1,3,6,7,9] [2,4,5,8],
  Node.leaf [0,1,4,5,7,9] [2,3,8],
  Node.leaf [0,1,5,7,9] [2,3,8],
  Node.leaf [0,1,3,7,8,9] [2,4,5,6,12],
  Node.leaf [0,1,3,5,7,9,10] [2,4,6,8,11,12],
  Node.leaf [0,1,3,7,8] [2,4,5,6,9,12],
  Node.leaf [0,1,4,5,7] [2,3,8],
  Node.leaf [0,1,5,7,11] [2,3,8],
  Node.branch 1 [2,9] [(0,32),(3,90),(4,91),(5,72),(6,73),(7,32),(8,74),(10,75),(11,92),(12,77)],
  Node.leaf [0,1,3,7,8,9] [2,4,5,6,10,12],
  Node.leaf [0,1,3,7,8,9] [2,4,5,6,11,12],
  Node.branch 12 [0,1] [(2,88),(3,67),(4,88),(5,88),(6,88),(7,25),(8,89),(9,93),(10,94),(11,95)],
  Node.leaf [0,1,4,5,7,9,10] [2,3,8],
  Node.leaf [0,1,5,7,9,11] [2,3,8],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,86),(5,87),(6,65),(7,23),(8,96),(10,97),(11,98),(12,83)],
  Node.leaf [0,1,3,6,7,9,11] [2,4,5,8],
  Node.leaf [0,1,3,7,9,12] [2,4,5,8],
  Node.branch 3 [4,10] [(0,62),(1,62),(2,18),(5,84),(6,85),(7,62),(8,99),(9,62),(11,100),(12,101)],
  Node.leaf [0,3,5,10] [1,2,4,6,11,12],
  Node.leaf [0,4,6,11] [2,3,5,8,10],
  Node.leaf [0,5] [1,2,3,4,6,11,12],
  Node.leaf [0,6] [2,3,4,5,8],
  Node.leaf [0,3,5,9,10] [1,2,4,6,11,12],
  Node.leaf [0,5,10] [1,2,3,4,6,11,12],
  Node.leaf [0,6,11] [2,3,4,5,8],
  Node.leaf [0,12] [2,3,4,5,8],
  Node.branch 0 [7,8] [(1,61),(2,102),(3,103),(4,104),(5,105),(6,106),(9,107),(10,108),(11,109),(12,110)],
  Node.leaf [0,4,5,7,8] [1,2],
  Node.leaf [0,1,3,4,6,7,9,11] [2,5,8],
  Node.leaf [0,4,5,7,8] [1,2,6,12],
  Node.leaf [0,1,3,4,5,8,9] [2,7],
  Node.leaf [0,1,3,4,5,7,9] [2,8],
  Node.leaf [0,4,5,7,8] [2,9],
  Node.leaf [0,1,3,4,5,7,9] [2,8,10],
  Node.leaf [0,4,5,7,8] [1,2,6,11,12],
  Node.leaf [0,4,5,7,8] [1,2,12],
  Node.branch 2 [3,4] [(0,111),(1,112),(5,113),(6,114),(7,115),(8,116),(9,117),(10,118),(11,119),(12,120)],
  Node.leaf [0,1,3,7,8,9,10] [2,4,5,11],
  Node.branch 5 [0,6] [(1,2),(2,15),(3,4),(4,15),(7,5),(8,121),(9,7),(10,4),(11,122),(12,9)],
  Node.leaf [0,4,5,7,8] [2,3,9,10],
  Node.leaf [0,4,5,7,8] [1,2,3,6,10,11,12],
  Node.leaf [0,4,5,7,8] [1,2,3,10,12],
  Node.branch 10 [4,5] [(0,10),(1,11),(2,12),(3,12),(6,13),(7,14),(8,123),(9,124),(11,125),(12,126)],
  Node.leaf [0,5,7,8] [1,2,3,4,6,11,12],
  Node.leaf [0,6,7,8] [1,2,3,4,5],
  Node.leaf [0,6,7,8] [2,3,4,5],
  Node.leaf [0,6,8] [2,3,4,5,7],
  Node.leaf [0,6,7,8] [2,3,10],
  Node.leaf [0,1,3,6,7,9,10] [2,4,5,8],
  Node.leaf [0,6,7,8] [1,2,3],
  Node.leaf [0,6,7,8] [2,3],
  Node.leaf [0,1,11] [2,3,4,5,6,9,12],
  Node.branch 1 [2,9] [(0,27),(3,28),(4,29),(5,30),(6,31),(7,32),(8,33),(10,34),(11,136),(12,36)],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,26),(9,137),(10,38),(11,39)],
  Node.leaf [0,1,4,9,10,11] [2,3,5,8],
  Node.leaf [0,1,9,11] [2,3,4,5,8],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,20),(5,21),(6,22),(7,23),(8,138),(10,139),(11,140),(12,43)],
  Node.leaf [0,1,3,6,9] [2,4,5,8],
  Node.leaf [0,6,8] [2,3,7],
  Node.branch 1 [2,9] [(0,27),(3,50),(4,51),(5,30),(6,31),(7,32),(8,33),(10,34),(11,136),(12,36)],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,49),(9,144),(10,38),(11,39)],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,47),(5,48),(6,22),(7,23),(8,145),(10,55),(11,140),(12,43)],
  Node.leaf [0,6,7,8] [2,3,9],
  Node.leaf [0,1,3,9,11] [2,4,5,8],
  Node.leaf [0,6,7,8] [1,2,3,12],
  Node.branch 3 [4,10] [(0,16),(1,134),(2,135),(5,141),(6,142),(7,143),(8,146),(9,147),(11,148),(12,149)],
  Node.leaf [0,1,7,11] [2,3,4,5,6,9,12],
  Node.branch 1 [2,9] [(0,32),(3,70),(4,71),(5,72),(6,73),(7,32),(8,74),(10,75),(11,151),(12,77)],
  Node.branch 12 [0,1] [(2,66),(3,67),(4,66),(5,68),(6,66),(7,25),(8,69),(9,152),(10,79),(11,66)],
  Node.leaf [0,1,4,7,9,10,11] [2,3,5,8],
  Node.leaf [0,1,7,9,11] [2,3,4,5,8],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,63),(5,64),(6,65),(7,23),(8,153),(10,154),(11,155),(12,83)],
  Node.branch 1 [2,9] [(0,32),(3,90),(4,91),(5,72),(6,73),(7,32),(8,74),(10,75),(11,151),(12,77)],
  Node.branch 12 [0,1] [(2,88),(3,67),(4,88),(5,88),(6,88),(7,25),(8,89),(9,157),(10,94),(11,95)],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,86),(5,87),(6,65),(7,23),(8,158),(10,97),(11,155),(12,83)],
  Node.leaf [0,1,3,7,9,11] [2,4,5,8],
  Node.branch 3 [4,10] [(0,62),(1,62),(2,135),(5,156),(6,85),(7,62),(8,159),(9,62),(11,160),(12,101)],
  Node.leaf [0,4,11] [1,2,3,5,6,10,12],
  Node.leaf [0,11] [1,2,3,4,5,6,12],
  Node.branch 0 [7,8] [(1,150),(2,161),(3,103),(4,162),(5,105),(6,106),(9,107),(10,108),(11,163),(12,110)],
  Node.leaf [0,6,7,8] [1,2,3,4,11],
  Node.leaf [0,1,3,5,7,9,10] [2,4,11],
  Node.leaf [0,6,7,8] [2,3,4,11],
  Node.leaf [0,1,3,8,9,10] [2,4,7,11],
  Node.leaf [0,1,3,5,7,9,10] [2,4,8,11],
  Node.leaf [0,6,7,8] [2,3,4,9,11],
  Node.leaf [0,6,7,8] [2,3,4,10,11],
  Node.leaf [0,6,7,8] [1,2,3,4,11,12],
  Node.branch 11 [5,6] [(0,164),(1,165),(2,166),(3,167),(4,166),(7,168),(8,169),(9,170),(10,171),(12,172)],
  Node.leaf [0,1,3,6,7,9,10,11] [2,4,5,8],
  Node.leaf [0,1,3,7,9,10,12] [2,4,5,8],
  Node.branch 10 [4,5] [(0,6),(1,6),(2,132),(3,6),(6,133),(7,6),(8,173),(9,6),(11,174),(12,175)],
  Node.leaf [0,6,7,8] [2,3,4,5,9],
  Node.leaf [0,6,7,8] [2,3,4,5,10],
  Node.leaf [0,6,7,8] [2,3,4,5,11],
  Node.leaf [0,6,7,8] [1,2,3,4,5,12],
  Node.branch 5 [0,6] [(1,129),(2,130),(3,130),(4,130),(7,131),(8,176),(9,177),(10,178),(11,179),(12,180)],
  Node.leaf [0,3,5,7,8,9,10] [1,2,4,6,11,12],
  Node.leaf [0,5,7,8,10] [1,2,3,4,6,11,12],
  Node.leaf [0,6,7,8,11] [1,2,3,4,5],
  Node.leaf [0,6,7,8,11] [2,3,4,5],
  Node.leaf [0,6,8,11] [2,3,4,5,7],
  Node.leaf [0,5,7,8,11] [2,3,10],
  Node.leaf [0,5,7,8,11] [1,2,3],
  Node.leaf [0,5,7,8,11] [2,3],
  Node.leaf [0,1,4,9] [2,3,5,8],
  Node.leaf [0,1,4] [2,3,5,6,9,12],
  Node.branch 1 [2,9] [(0,27),(3,28),(4,191),(5,30),(6,31),(7,32),(8,33),(10,34),(11,35),(12,36)],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,26),(9,192),(10,38),(11,39)],
  Node.leaf [0,1,4,9,10] [2,3,5,8],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,190),(5,21),(6,22),(7,23),(8,193),(10,194),(11,42),(12,43)],
  Node.leaf [0,5,7,8,11] [1,2,3,6,12],
  Node.leaf [0,5,8,11] [2,3,7],
  Node.leaf [0,1,4,9] [2,3,8],
  Node.leaf [0,1,4] [2,3,8]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def nd1 : List Node := [
  Node.branch 1 [2,9] [(0,27),(3,50),(4,199),(5,30),(6,31),(7,32),(8,33),(10,34),(11,52),(12,36)],
  Node.branch 12 [0,1] [(2,24),(3,24),(4,24),(5,24),(6,24),(7,25),(8,49),(9,200),(10,38),(11,39)],
  Node.leaf [0,1,4,9,10] [2,3,8],
  Node.branch 9 [2,3] [(0,19),(1,19),(4,198),(5,48),(6,22),(7,23),(8,201),(10,202),(11,56),(12,43)],
  Node.leaf [0,5,7,8,11] [2,3,9],
  Node.leaf [0,1,3,6,9,11] [2,4,5,8],
  Node.leaf [0,5,7,8,11] [1,2,3,12],
  Node.branch 3 [4,10] [(0,16),(1,188),(2,189),(5,195),(6,196),(7,197),(8,203),(9,204),(11,205),(12,206)],
  Node.leaf [0,1,4,7,9] [2,3,5,8],
  Node.leaf [0,1,4,7] [2,3,5,6,9,12],
  Node.branch 1 [2,9] [(0,32),(3,70),(4,209),(5,72),(6,73),(7,32),(8,74),(10,75),(11,76),(12,77)],
  Node.branch 12 [0,1] [(2,66),(3,67),(4,66),(5,68),(6,66),(7,25),(8,69),(9,210),(10,79),(11,66)],
  Node.leaf [0,1,4,7,9,10] [2,3,5,8],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,208),(5,64),(6,65),(7,23),(8,211),(10,212),(11,82),(12,83)],
  Node.leaf [0,1,4,7,9] [2,3,8],
  Node.leaf [0,1,4,7] [2,3,8],
  Node.branch 1 [2,9] [(0,32),(3,90),(4,215),(5,72),(6,73),(7,32),(8,74),(10,75),(11,92),(12,77)],
  Node.branch 12 [0,1] [(2,88),(3,67),(4,88),(5,88),(6,88),(7,25),(8,89),(9,216),(10,94),(11,95)],
  Node.leaf [0,1,4,7,9,10] [2,3,8],
  Node.branch 9 [2,3] [(0,23),(1,23),(4,214),(5,87),(6,65),(7,23),(8,217),(10,218),(11,98),(12,83)],
  Node.branch 3 [4,10] [(0,62),(1,62),(2,189),(5,213),(6,85),(7,62),(8,219),(9,62),(11,100),(12,101)],
  Node.leaf [0,4] [1,2,3,5,6,10,12],
  Node.branch 0 [7,8] [(1,207),(2,220),(3,103),(4,221),(5,105),(6,106),(9,107),(10,108),(11,109),(12,110)],
  Node.branch 10 [4,5] [(0,6),(1,6),(2,187),(3,6),(6,133),(7,6),(8,222),(9,6),(11,174),(12,175)],
  Node.leaf [0,5,7,8,11] [1,2],
  Node.leaf [0,1,3,4,7,9] [2,5,8],
  Node.leaf [0,5,7,8,11] [1,2,6,12],
  Node.leaf [0,1,3,4,8,9] [2,7],
  Node.leaf [0,1,3,4,7,9] [2,8],
  Node.leaf [0,5,7,8,11] [2,9],
  Node.leaf [0,1,3,4,7,9] [2,5,8,10],
  Node.leaf [0,1,3,4,7,9] [2,5,8,11],
  Node.leaf [0,5,7,8,11] [1,2,12],
  Node.branch 2 [3,4] [(0,223),(1,224),(5,225),(6,226),(7,227),(8,228),(9,229),(10,230),(11,231),(12,232)],
  Node.leaf [0,6,7,8,11] [2,3,4,5,9],
  Node.leaf [0,6,7,8,11] [2,3,4,5,10],
  Node.leaf [0,1,3,6,7,9,10] [2,4,5,11],
  Node.leaf [0,1,3,7,9] [2,4,5,11],
  Node.leaf [0,1,7,9] [2,3,4,5,11],
  Node.leaf [0,1,4,7,9] [2,3,5,11],
  Node.leaf [0,7,8,11] [1,2,3,4,5,6,12],
  Node.leaf [0,1,5,7,9] [2,3,4,6,11,12],
  Node.leaf [0,1,3,7,9,10,11] [2,4,5,6,12],
  Node.leaf [0,1,3,5,8,9] [2,4,6,7,11,12],
  Node.leaf [0,1,6,7] [2,3,4,5,11],
  Node.leaf [0,1,7,12] [2,3,4,5,11],
  Node.branch 1 [2,9] [(0,32),(3,70),(4,209),(5,72),(6,244),(7,32),(8,74),(10,75),(11,151),(12,245)],
  Node.branch 12 [0,1] [(2,66),(3,241),(4,66),(5,242),(6,66),(7,243),(8,69),(9,246),(10,79),(11,66)],
  Node.leaf [0,1,3,5,7,9] [2,4,11],
  Node.leaf [0,1,5,7,9] [2,3,4,11],
  Node.leaf [0,1,3,5,7,9] [2,4,8,11],
  Node.leaf [0,3,7,8,9,10,11] [1,2,4,5,6,12],
  Node.leaf [0,1,3,5,7,9] [2,4,10,11],
  Node.leaf [0,7,8,11,12] [1,2,3,4,5,6],
  Node.leaf [0,1,3,5,7,9] [2,4,6,11],
  Node.leaf [0,1,5,7,9] [2,3,4,6,11],
  Node.leaf [0,1,3,7,9,10,11,12] [2,4,5,6],
  Node.leaf [0,1,3,5,8,9] [2,4,6,7,11],
  Node.leaf [0,1,3,5,7,9] [2,4,6,8,11],
  Node.leaf [0,7,8,11,12] [2,3,4,5,6,9],
  Node.leaf [0,1,3,5,7,9] [2,4,6,10,11],
  Node.branch 6 [0,12] [(1,253),(2,254),(3,255),(4,254),(5,256),(7,257),(8,258),(9,259),(10,260),(11,254)],
  Node.branch 11 [5,6] [(0,240),(1,247),(2,248),(3,249),(4,248),(7,240),(8,250),(9,251),(10,252),(12,261)],
  Node.leaf [0,1,6,7,9] [2,3,4,5,11],
  Node.leaf [0,1,7,8,9] [2,3,4,5,11],
  Node.leaf [0,1,4,7,9,10] [2,3,5,11],
  Node.leaf [0,1,7,9,11] [2,3,4,5,6,12],
  Node.branch 12 [0,1] [(2,66),(3,266),(4,66),(5,242),(6,66),(7,243),(8,69),(9,246),(10,79),(11,66)],
  Node.leaf [0,3,7,8,10,11] [1,2,4,5,6,12],
  Node.leaf [0,7,8,9,11] [1,2,3,4,5,6,12],
  Node.leaf [0,1,7,9,11,12] [2,3,4,5,6],
  Node.branch 6 [0,12] [(1,253),(2,254),(3,270),(4,254),(5,256),(7,257),(8,258),(9,259),(10,260),(11,254)],
  Node.branch 11 [5,6] [(0,240),(1,267),(2,248),(3,268),(4,248),(7,240),(8,250),(9,269),(10,252),(12,271)],
  Node.leaf [0,1,7,9,12] [2,3,4,5,11],
  Node.branch 9 [2,3] [(0,238),(1,238),(4,239),(5,262),(6,263),(7,238),(8,264),(10,265),(11,272),(12,273)],
  Node.leaf [0,1,3,6,7,9] [2,4,5,11],
  Node.leaf [0,1,3,7,8,9] [2,4,5,11],
  Node.leaf [0,1,4,7,9] [2,3,5,10,11],
  Node.leaf [0,1,3,5,7,9,10] [2,4,6,11,12],
  Node.leaf [0,1,3,5,8,9,10] [2,4,6,7,11,12],
  Node.leaf [0,1,3,5,7,10] [2,4,6,9,11,12],
  Node.leaf [0,1,4,7] [2,3,5,6,9,10,12],
  Node.branch 1 [2,9] [(0,32),(3,280),(4,281),(5,72),(6,244),(7,32),(8,74),(10,75),(11,151),(12,245)],
  Node.leaf [0,1,3,7,9,11] [2,4,5,6,10,12],
  Node.branch 12 [0,1] [(2,278),(3,241),(4,278),(5,242),(6,278),(7,279),(8,89),(9,282),(10,283),(11,278)],
  Node.leaf [0,3,7,8,9,11] [1,2,4,5,6,12],
  Node.leaf [0,1,5,7,9] [2,3,4,10,11],
  Node.leaf [0,1,3,5,7,9,10] [2,4,6,11],
  Node.leaf [0,1,3,5,8,9,10] [2,4,6,7,11],
  Node.leaf [0,1,3,5,7,9,10] [2,4,6,8,11],
  Node.leaf [0,1,3,7,9,11,12] [2,4,5,6,10],
  Node.branch 6 [0,12] [(1,253),(2,287),(3,255),(4,287),(5,256),(7,288),(8,289),(9,259),(10,290),(11,287)],
  Node.branch 11 [5,6] [(0,240),(1,284),(2,166),(3,249),(4,166),(7,240),(8,169),(9,285),(10,286),(12,291)],
  Node.branch 12 [0,1] [(2,278),(3,266),(4,278),(5,242),(6,278),(7,279),(8,89),(9,282),(10,283),(11,278)],
  Node.leaf [0,3,7,8,11] [1,2,4,5,6,12],
  Node.leaf [0,7,8,10,11] [1,2,3,4,5,6,12],
  Node.branch 6 [0,12] [(1,253),(2,287),(3,270),(4,287),(5,256),(7,288),(8,289),(9,259),(10,290),(11,287)],
  Node.branch 11 [5,6] [(0,240),(1,293),(2,166),(3,294),(4,166),(7,240),(8,169),(9,269),(10,295),(12,296)],
  Node.branch 9 [2,3] [(0,238),(1,238),(4,277),(5,292),(6,263),(7,238),(8,264),(10,265),(11,297),(12,273)],
  Node.leaf [0,1,3,7,9,12] [2,4,5,11],
  Node.branch 3 [4,10] [(0,237),(1,237),(2,189),(5,274),(6,275),(7,237),(8,276),(9,237),(11,298),(12,299)],
  Node.leaf [0,1,3,7,9,10,12] [2,4,5,11],
  Node.branch 10 [4,5] [(0,8),(1,8),(2,187),(3,8),(6,236),(7,8),(8,122),(9,8),(11,300),(12,301)],
  Node.leaf [0,1,3,4,7,9] [2,5,11],
  Node.leaf [0,1,3,4,7,9] [2,5,10,11],
  Node.branch 2 [3,4] [(0,302),(1,224),(5,303),(6,226),(7,227),(8,228),(9,229),(10,304),(11,303),(12,232)],
  Node.leaf [0,6,7,8,11] [1,2,3,4,5,12],
  Node.branch 5 [0,6] [(1,184),(2,185),(3,185),(4,185),(7,186),(8,233),(9,234),(10,235),(11,305),(12,306)],
  Node.leaf [0,5,7,8,11] [1,2,3,4],
  Node.leaf [0,1,3,5,7,9,10] [2,4],
  Node.leaf [0,5,7,8,11] [2,3,4],
  Node.leaf [0,5,7,8,11] [1,2,3,4,6,12],
  Node.leaf [0,1,3,5,8,9,10] [2,4,7],
  Node.leaf [0,1,3,5,7,9,10] [2,4,8],
  Node.leaf [0,5,7,8,11] [2,3,4,9],
  Node.leaf [0,5,7,8,11] [2,3,4,10],
  Node.leaf [0,5,7,8,11] [1,2,3,4,12],
  Node.branch 4 [5,11] [(0,307),(1,308),(2,309),(3,310),(6,311),(7,312),(8,313),(9,314),(10,315),(12,316)],
  Node.leaf [0,7,8,12] [1,2,3,4,5,6],
  Node.leaf [0,7,8,12] [2,3,4,5,6],
  Node.leaf [0,7,8,12] [2,3,4,5,6,9],
  Node.leaf [0,7,8,12] [2,3,4,5,6,10],
  Node.branch 6 [0,12] [(1,318),(2,287),(3,319),(4,287),(5,319),(7,288),(8,289),(9,320),(10,321),(11,287)],
  Node.branch 8 [1,2] [(0,0),(3,1),(4,127),(5,128),(6,181),(7,0),(9,182),(10,183),(11,317),(12,322)]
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
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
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
theorem hcert : checkNode 12 [] 323 = true := by decide +kernel

end PEqualNP.Outside.L_lib_29191_aux

theorem PEqualNP.Outside.L_lib_29191 : (let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29191_aux.checkNode_sound M h 12 [] 323 (fun _ _ hx => by cases hx) PEqualNP.Outside.L_lib_29191_aux.hcert
