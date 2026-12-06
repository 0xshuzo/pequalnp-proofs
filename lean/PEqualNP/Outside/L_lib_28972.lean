import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

namespace PEqualNP.Outside.L_lib_28972

private def baseGraph : List (List ℕ) :=
  [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]

private abbrev Arc := ℕ × ℕ

private abbrev Completion (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 10 → (∀ w ∈ baseGraph.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

private abbrev Splits (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    ∀ i j : ℕ, p i ≠ q j

private abbrev HasArc (M : List (List ℕ)) (a : Arc) : Prop := a.2 ∈ M.getD a.1 []

private def trailEdges (trail : List ℕ) : List Arc :=
  trail.zip trail.tail

private def sources (edges : List Arc) : Finset ℕ :=
  (edges.map Prod.fst).toFinset

-- The final vertex of each displayed trail repeats a vertex already on that trail.
-- Its edge table therefore keeps every step inside the same finite vertex set.
private theorem follow (M : List (List ℕ)) (edges : List Arc) (start : ℕ)
    (starts : start ∈ sources edges) (closed : ∀ a ∈ edges, a.2 ∈ sources edges)
    (valid : ∀ a ∈ edges, HasArc M a) :
    ∃ p : ℕ → ℕ, p 0 = start ∧ (∀ i, p i ∈ sources edges) ∧
      ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  let S := {v : ℕ // v ∈ sources edges}
  have successor (v : S) : ∃ w : S, w.val ∈ M.getD v.val [] := by
    have mem : v.val ∈ edges.map Prod.fst := List.mem_toFinset.mp v.property
    obtain ⟨a, ha, he⟩ := List.mem_map.mp mem
    refine ⟨⟨a.2, closed a ha⟩, ?_⟩
    rw [← he]
    exact valid a ha
  let next (v : S) : S := Classical.choose (successor v)
  let orbit (i : ℕ) : S := Nat.rec ⟨start,starts⟩ (fun _ v => next v) i
  exact ⟨fun i => (orbit i).val, rfl, fun i => (orbit i).property,
    fun i => Classical.choose_spec (successor (orbit i))⟩


private abbrev Certificate (extra : List Arc) (left right : List ℕ) : Prop :=
  1 ∈ sources (trailEdges left) ∧ 7 ∈ sources (trailEdges right) ∧
  Disjoint (sources (trailEdges left)) (sources (trailEdges right)) ∧
  (∀ a ∈ trailEdges left, a.2 ∈ sources (trailEdges left)) ∧
  (∀ a ∈ trailEdges right, a.2 ∈ sources (trailEdges right)) ∧
  (∀ a ∈ trailEdges left ++ trailEdges right,
    (a.1 < 10 ∧ a.2 ∈ baseGraph.getD a.1 []) ∨ a ∈ extra)

private abbrev Known (M : List (List ℕ)) (extra : List Arc) : Prop :=
  ∀ a ∈ extra, HasArc M a

private theorem known_nil {M : List (List ℕ)} : Known M [] := by
  intro a ha
  simp at ha

private theorem known_cons {M : List (List ℕ)} {a : Arc} {rest : List Arc}
    (ha : HasArc M a) (hr : Known M rest) : Known M (a :: rest) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hr b hb

private theorem from_certificate {M : List (List ℕ)} (hM : Completion M)
    (extra : List Arc) (left right : List ℕ) (cert : Certificate extra left right)
    (known : Known M extra) : Splits M := by
  obtain ⟨l₀,r₀,disjoint,lc,rc,arcs⟩ := cert
  have actual (a : Arc) (ha : a ∈ trailEdges left ++ trailEdges right) : HasArc M a := by
    rcases arcs a ha with ⟨hv,hw⟩ | he
    · exact (hM a.1 hv).1 _ hw
    · exact known a he
  obtain ⟨p,hp,pm,pe⟩ := follow M (trailEdges left) 1 l₀ lc
    (fun a ha => actual a (List.mem_append.mpr (Or.inl ha)))
  obtain ⟨q,hq,qm,qe⟩ := follow M (trailEdges right) 7 r₀ rc
    (fun a ha => actual a (List.mem_append.mpr (Or.inr ha)))
  exact ⟨p,q,hp,hq,fun i => ⟨pe i,qe i⟩,fun i j he =>
    (Finset.disjoint_left.mp disjoint) (pm i) (he.symm ▸ qm j)⟩

private theorem extra_arc {M : List (List ℕ)} (hM : Completion M) (v : ℕ)
    (hv : v < 10) (two : (baseGraph.getD v []).toFinset.card = 2) :
    ∃ w, HasArc M (v,w) ∧ w < 10 ∧ w ≠ v ∧ w ∉ baseGraph.getD v [] := by
  obtain ⟨_,valid,card⟩ := hM v hv
  obtain ⟨w,hM',hN⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (baseGraph.getD v []).toFinset) (t := (M.getD v []).toFinset) (by omega)
  have hwM : w ∈ M.getD v [] := List.mem_toFinset.mp hM'
  obtain ⟨hlt,hne⟩ := valid w hwM
  exact ⟨w,hwM,hlt,hne,fun h => hN (List.mem_toFinset.mpr h)⟩

set_option maxHeartbeats 2000000 in
private theorem complete {M : List (List ℕ)} (hM : Completion M) : Splits M := by
  obtain ⟨w3, ha3, ht3, hn3, hb3⟩ :=
    extra_arc hM 3 (by decide) (by decide)
  have hc3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 := by
    simp [baseGraph] at hb3
    omega
  rcases hc3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_certificate hM [(3, 1)]
      ([1, 3, 1]) ([7, 4, 0, 5, 2, 7]) (by decide +kernel) (known_cons ha3 known_nil)
  · obtain ⟨w1, ha1, ht1, hn1, hb1⟩ :=
      extra_arc hM 1 (by decide) (by decide)
    have hc1 : w1 = 0 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 := by
      simp [baseGraph] at hb1
      omega
    rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact from_certificate hM [(3, 2), (1, 0)]
        ([1, 0, 5, 1]) ([7, 3, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
    · exact from_certificate hM [(3, 2), (1, 4)]
        ([1, 4, 0, 5, 1]) ([7, 3, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
    · exact from_certificate hM [(3, 2), (1, 5)]
        ([1, 5, 1]) ([7, 3, 0, 6, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
    · exact from_certificate hM [(3, 2), (1, 6)]
        ([1, 6, 1]) ([7, 3, 0, 5, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
    · obtain ⟨w6, ha6, ht6, hn6, hb6⟩ :=
        extra_arc hM 6 (by decide) (by decide)
      have hc6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 := by
        simp [baseGraph] at hb6
        omega
      rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact from_certificate hM [(3, 2), (1, 7), (6, 0)]
          ([1, 2, 8, 3, 2]) ([7, 4, 0, 5, 6, 0]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
      · exact from_certificate hM [(3, 2), (1, 7), (6, 3)]
          ([1, 2, 8, 4, 9, 1]) ([7, 3, 0, 5, 6, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
      · exact from_certificate hM [(3, 2), (1, 7), (6, 4)]
          ([1, 2, 8, 3, 2]) ([7, 4, 0, 5, 6, 4]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
      · exact from_certificate hM [(3, 2), (1, 7), (6, 5)]
          ([1, 2, 8, 3, 2]) ([7, 4, 0, 5, 6, 5]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
      · exact from_certificate hM [(3, 2), (1, 7), (6, 7)]
          ([1, 2, 8, 3, 2]) ([7, 4, 0, 5, 6, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
      · obtain ⟨w9, ha9, ht9, hn9, hb9⟩ :=
          extra_arc hM 9 (by decide) (by decide)
        have hc9 : w9 = 2 ∨ w9 = 3 ∨ w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 := by
          simp [baseGraph] at hb9
          omega
        rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 2)]
            ([1, 3, 0, 5, 1]) ([7, 4, 9, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
        · obtain ⟨w2, ha2, ht2, hn2, hb2⟩ :=
            extra_arc hM 2 (by decide) (by decide)
          have hc2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 9 := by
            simp [baseGraph] at hb2
            omega
          rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 0)]
              ([1, 2, 0, 5, 1]) ([7, 3, 4, 9, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 1)]
              ([1, 2, 1]) ([7, 3, 0, 5, 6, 8, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 3)]
              ([1, 2, 3, 2]) ([7, 4, 0, 5, 6, 8, 4]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 4)]
              ([1, 2, 4, 9, 1]) ([7, 3, 0, 5, 6, 8, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 5)]
              ([1, 2, 5, 1]) ([7, 3, 0, 6, 8, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 6)]
              ([1, 2, 6, 1]) ([7, 3, 4, 9, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
          · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 3), (2, 9)]
              ([1, 2, 9, 1]) ([7, 3, 0, 5, 6, 8, 3]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 (known_cons ha2 known_nil)))))
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 4)]
            ([1, 2, 8, 3, 0, 5, 1]) ([7, 4, 9, 4]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 5)]
            ([1, 3, 0, 6, 1]) ([7, 4, 9, 5, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 6)]
            ([1, 3, 0, 5, 1]) ([7, 4, 9, 6, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 7)]
            ([1, 2, 8, 3, 0, 5, 1]) ([7, 4, 9, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
        · exact from_certificate hM [(3, 2), (1, 7), (6, 8), (9, 8)]
            ([1, 3, 0, 5, 1]) ([7, 4, 9, 8, 4]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 (known_cons ha9 known_nil))))
      · exact from_certificate hM [(3, 2), (1, 7), (6, 9)]
          ([1, 2, 8, 3, 2]) ([7, 4, 0, 5, 6, 9, 0]) (by decide +kernel) (known_cons ha3 (known_cons ha1 (known_cons ha6 known_nil)))
    · exact from_certificate hM [(3, 2), (1, 8)]
        ([1, 8, 4, 0, 5, 1]) ([7, 3, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
    · exact from_certificate hM [(3, 2), (1, 9)]
        ([1, 9, 0, 5, 1]) ([7, 3, 2, 7]) (by decide +kernel) (known_cons ha3 (known_cons ha1 known_nil))
  · exact from_certificate hM [(3, 5)]
      ([1, 3, 5, 1]) ([7, 4, 0, 6, 2, 7]) (by decide +kernel) (known_cons ha3 known_nil)
  · exact from_certificate hM [(3, 6)]
      ([1, 3, 6, 1]) ([7, 4, 0, 5, 2, 7]) (by decide +kernel) (known_cons ha3 known_nil)
  · exact from_certificate hM [(3, 7)]
      ([1, 2, 8, 4, 0, 5, 1]) ([7, 3, 7]) (by decide +kernel) (known_cons ha3 known_nil)
  · exact from_certificate hM [(3, 8)]
      ([1, 3, 8, 3]) ([7, 4, 0, 5, 2, 7]) (by decide +kernel) (known_cons ha3 known_nil)
  · exact from_certificate hM [(3, 9)]
      ([1, 3, 9, 1]) ([7, 4, 0, 5, 2, 7]) (by decide +kernel) (known_cons ha3 known_nil)

end PEqualNP.Outside.L_lib_28972

theorem PEqualNP.Outside.L_lib_28972 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_28972.complete hM
