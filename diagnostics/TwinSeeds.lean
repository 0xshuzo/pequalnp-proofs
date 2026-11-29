import PEqualNP.Outside.L_meta_9752
namespace PEqualNP.Outside.L_meta_9809.SeedDeck
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
def raw (v : Fin 14) : Wire X := fun x => x v
def roots := List.ofFn raw
def edges : List (Fin 14 × Fin 14) := [(0, 8), (0, 10), (1, 7), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (m : Nat) (x : X) :=
  edges.any (fun e => m.testBit e.1.val && m.testBit e.2.val && x e.1 && x e.2)
def Bound (mask k : Nat) := ∀ p bank, Reach true roots p bank → Available true bank (goal mask) → k≤p

theorem map_available {R S : Type} {f : S → R} {pool : List (Wire R)}
    {base : List (Wire S)} {a : Wire R} (h : Available true pool a)
    (sup : supply true base (pool.map (restrictRows f))) :
    Available true base (restrictRows f a) := by
  rcases h with m|⟨c,e⟩|⟨_,m⟩
  · exact sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
  · exact Or.inr (Or.inl ⟨c,by rw [e];rfl⟩)
  · have invA := sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
    change Available true base (inv (restrictRows f a)) at invA
    simpa only [inv_inv'] using avail_inv rfl invA

theorem map_reach {R S : Type} {f : S → R} {rr : List (Wire R)} {base : List (Wire S)}
    {p bank} (run : Reach true rr p bank) (initial : supply true base (rr.map (restrictRows f))) :
    ∃ bs, Reach true base p bs ∧ supply true bs (bank.map (restrictRows f)) := by
  induction run using Reach.ind with
  | start => exact ⟨base,Reach.start,initial⟩
  | @two p bank a b op h ha hb ih =>
    obtain ⟨bs,level,sup⟩ := ih
    have aa := map_available ha sup
    have bb := map_available hb sup
    refine ⟨_,Reach.two op level aa bb,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_cons.mp hw with rfl|m
    · have eq : restrictRows f (combine op a b) = combine op (restrictRows f a) (restrictRows f b) := by
        cases op <;> rfl
      rw [eq]
      exact Or.inl (List.mem_cons_self ..)
    · exact available_cons _ (sup _ (List.mem_map_of_mem (f:=restrictRows f) m))

def image (map : List Nat) (i : Fin 14) := inputs.getD (map.getD i.val 11) zero
def embed (map : List Nat) (r : Row) : X := fun i => bit r (image map i)

theorem seed {m k s : Nat} (map : List Nat) (lower : Face true m k)
    (valid : ∀ i : Fin 14, image map i=zero ∨ image map i∈varsX m)
    (evaluate : ∀ r : Row, goal s (embed map r) = bit r (graphGoal m)) : Bound s k := by
  intro p bank run out
  have initial : supply true ((varsX m).map observe) (roots.map (restrictRows (embed map))) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    change Available true ((varsX m).map observe) (observe (image map i))
    rcases valid i with z|mem
    · rw [z]
      exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
    · exact Or.inl (List.mem_map_of_mem (f:=observe) mem)
  obtain ⟨bs,hr,hs⟩ := map_reach run initial
  have h := map_available out hs
  have eq : restrictRows (embed map) (goal s)=observe (graphGoal m) := funext evaluate
  rw [eq] at h
  exact lower _ _ hr h

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem s16252 : Bound 16252 17 :=
  seed [11, 11, 0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10] h4063_17 (by decide +kernel) (by decide +kernel)

theorem s16245 : Bound 16245 17 :=
  seed [1, 11, 2, 11, 0, 3, 4, 11, 8, 6, 9, 5, 7, 10] h4063_17 (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_9809.SeedDeck
