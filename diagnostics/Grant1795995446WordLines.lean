import PEqualNP.Defs
namespace Grant9341.WordLines
open Classical
variable {P J K : Type} [Fintype P] [Fintype J] [Fintype K] [DecidableEq K] [DecidableEq P]

theorem word_of_cover (lines : J → Finset P) (row : K → Finset P) (col : K → Finset J)
    (legal : ∀k p, p∈row k → ∀j, j∈col k → p∉lines j)
    (covers : ∀p j, p∉lines j → ∃k,p∈row k ∧ j∈col k) :
    ∃ code : P → Finset K, ∀ j p, p∈lines j ↔ code p ⊆ (lines j).biUnion code := by
  classical
  let code (p : P) := Finset.univ.filter (fun k => p∈row k)
  refine ⟨code,?_⟩
  intro j p
  constructor
  · intro hp k hk
    exact Finset.mem_biUnion.mpr ⟨p,hp,hk⟩
  · intro sub
    by_contra absent
    obtain ⟨k,hr,hc⟩ := covers p j absent
    have pk : k∈code p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    obtain ⟨q,hq,hk⟩ := Finset.mem_biUnion.mp (sub pk)
    exact legal k q (Finset.mem_filter.mp hk).2 j hc hq

theorem cover_of_word (lines : J → Finset P) (code : P → Finset K)
    (closed : ∀j p,p∈lines j ↔ code p ⊆ (lines j).biUnion code) :
    ∃ row : K → Finset P, ∃ col : K → Finset J,
      (∀k p,p∈row k → ∀j,j∈col k → p∉lines j) ∧
      ∀p j,p∉lines j → ∃k,p∈row k ∧ j∈col k := by
  classical
  let row (k : K) := Finset.univ.filter (fun p => k∈code p)
  let col (k : K) := Finset.univ.filter (fun j => k∉(lines j).biUnion code)
  refine ⟨row,col,?_,?_⟩
  · intro k p hr j hc hp
    exact (Finset.mem_filter.mp hc).2 ((closed j p).mp hp (Finset.mem_filter.mp hr).2)
  · intro p j absent
    have bad : ¬code p ⊆ (lines j).biUnion code := fun h => absent ((closed j p).mpr h)
    obtain ⟨k,hk,miss⟩ := Finset.not_subset.mp bad
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩⟩

theorem trace_word (live : Finset P) (lines : J → Finset P) (code : P → Finset K)
    (closed : ∀j p,p∈lines j ↔ code p ⊆ (lines j).biUnion code) (j : J) :
    ∃ bits : Finset K, lines j ∩ live = live.filter (fun p => code p ⊆ bits) := by
  classical
  refine ⟨(lines j).biUnion code,?_⟩
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, closed j p]
  exact and_comm

end Grant9341.WordLines
