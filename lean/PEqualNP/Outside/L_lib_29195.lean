import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29195

def base : List (List ℕ) := [[3, 9], [0, 3], [7, 8], [4, 10], [5, 11], [6, 7], [2, 7], [8, 12], [1, 3], [3, 4], [4, 5], [5, 6], [1, 8]]

abbrev Domains := ℕ → List ℕ

def initial : Domains := fun v =>
  (List.range 13).filter fun w => w != v && !(base.getD v []).contains w

def restrict (d : Domains) (v : ℕ) (p : ℕ → Bool) : Domains := fun u =>
  if u = v then (d u).filter p else d u

inductive Tree where
  | leaf (a b : ℕ)
  | split (v mask : ℕ) (yes no : Tree)

def side (mask : ℕ) := (List.range 13).filter mask.testBit

def closed (d : Domains) (s : List ℕ) : Bool :=
  s.all fun v => (base.getD v []).any s.contains || (d v).all s.contains

def check (d : Domains) : Tree → Bool
  | .leaf a b =>
    let s := side a
    let t := side b
    s.contains 0 && t.contains 2 && s.all (fun x => !t.contains x) &&
      closed d s && closed d t
  | .split v mask yes no =>
    check (restrict d v mask.testBit) yes &&
    check (restrict d v (fun w => !mask.testBit w)) no

def Goal (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
    ∀ i j, p i ≠ q j

theorem walk (M : List (List ℕ)) (s : List ℕ) (a : ℕ) (ha : a ∈ s)
    (hs : ∀ v ∈ s, ∃ w ∈ s, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ s) ∧ ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  classical
  let step (v : {x // x ∈ s}) : {x // x ∈ s} :=
    ⟨(hs v v.property).choose, (hs v v.property).choose_spec.1⟩
  let path : ℕ → {x // x ∈ s} := Nat.rec ⟨a, ha⟩ (fun _ v => step v)
  exact ⟨fun i => (path i).val, rfl, fun i => (path i).property,
    fun i => (hs (path i).val (path i).property).choose_spec.2⟩

theorem sound (M : List (List ℕ)) (f : ℕ → ℕ)
    (hbase : ∀ v, v < 13 → ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (hf : ∀ v, v < 13 → f v ∈ M.getD v [])
    (tree : Tree) (d : Domains) (hd : ∀ v, v < 13 → f v ∈ d v)
    (hc : check d tree = true) : Goal M := by
  induction tree generalizing d with
  | leaf a b =>
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨⟨h0, h2⟩, hdis⟩, hA⟩, hB⟩ := hc
    have valid (m : ℕ) (h : closed d (side m) = true) :
        ∀ v ∈ side m, ∃ w ∈ side m, w ∈ M.getD v [] := by
      intro v hv
      have lt : v < 13 := List.mem_range.mp (List.mem_filter.mp hv).1
      have h' := List.all_eq_true.mp h v hv
      simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h'
      rcases h' with ⟨w, hw, hs⟩ | hall
      · exact ⟨w, hs, hbase v lt w hw⟩
      · exact ⟨f v, hall _ (hd v lt), hf v lt⟩
    obtain ⟨p, hp, ps, pe⟩ := walk M (side a) 0 h0 (valid a hA)
    obtain ⟨q, hq, qs, qe⟩ := walk M (side b) 2 h2 (valid b hB)
    refine ⟨p, q, hp, hq, fun i => ⟨pe i, qe i⟩, fun i j hij => ?_⟩
    have hn := hdis _ (ps i)
    simp [hij, qs j] at hn
  | split v mask yes no iy ino =>
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨cy, cn⟩ := hc
    by_cases h : mask.testBit (f v) = true
    · apply iy _ _ cy
      intro u hu
      by_cases he : u = v
      · subst u; simpa [restrict, h] using hd v hu
      · simpa [restrict, he] using hd u hu
    · apply ino _ _ cn
      intro u hu
      by_cases he : u = v
      · subst u; simpa [restrict, h] using hd v hu
      · simpa [restrict, he] using hd u hu

def cert : Tree :=
  (.split 9 5795
  (.leaf 5795 2396)
  (.split 6 6739
   (.leaf 6739 1452)
   (.split 11 6803
    (.leaf 6803 1388)
    (.split 0 4323
     (.leaf 4323 3868)
     (.split 4 4755
      (.leaf 4755 3436)
      (.split 10 3404
       (.leaf 4787 3404)
       (.split 8 2900
        (.leaf 5291 2900)
        (.split 2 2644
         (.leaf 1451 2644)
         (.split 3 2380
          (.leaf 4787 2380)
          (.split 3 523
           (.split 8 7668
            (.leaf 523 7668)
            (.split 12 7412
             (.leaf 523 7412)
             (.split 7 3316
              (.leaf 523 3316)
              (.split 3 521
               (.split 1 7670
                (.leaf 521 7670)
                (.split 12 4281
                 (.leaf 4281 2886)
                 (.split 3 11
                  (.leaf 11 7924)
                  (.split 6 3441
                   (.split 0 3441
                    (.leaf 3441 4750)
                    (.split 7 185
                     (.leaf 185 6982)
                     (.split 5 1323
                      (.leaf 1323 6868)
                      (.split 4 1307
                       (.split 9 6884
                        (.leaf 1307 6884)
                        (.leaf 769 7422))
                       (.split 4 4758
                        (.leaf 1385 4758)
                        (.split 5 7468
                         (.leaf 723 7468)
                         (.split 10 7630
                          (.leaf 561 7630)
                          (.split 5 57
                           (.leaf 57 7110)
                           (.split 10 1035
                            (.leaf 1035 6900)
                            (.split 9 2849
                             (.leaf 2849 5342)
                             (.split 11 3355
                              (.leaf 3355 4836)
                              (.leaf 1385 6806))))))))))))
                   (.split 0 7411
                    (.leaf 7411 780)
                    (.split 9 4998
                     (.leaf 121 4998)
                     (.split 4 1308
                      (.leaf 6851 1308)
                      (.split 5 1339
                       (.leaf 1339 6852)
                       (.split 5 7214
                        (.split 2 7214
                         (.leaf 977 7214)
                         (.split 7 723
                          (.leaf 723 7468)
                          (.leaf 185 6982)))
                        (.split 10 7630
                         (.leaf 561 7630)
                         (.split 9 7844
                          (.leaf 91 7844)
                          (.leaf 4833 3358))))))))))))
               (.split 6 1905
                (.leaf 1905 4238)
                (.split 12 4785
                 (.leaf 4785 2382)
                 (.split 1 5542
                  (.leaf 2137 5542)
                  (.leaf 5289 2902))))))))
           (.split 7 2292
            (.split 10 5643
             (.leaf 5643 2292)
             (.split 5 6707
              (.leaf 6707 1484)
              (.leaf 6867 1324)))
            (.split 1 6486
             (.split 7 1705
              (.leaf 1705 6486)
              (.split 5 5420
               (.leaf 2771 5420)
               (.split 3 4556
                (.leaf 2611 4556)
                (.split 1 4550
                 (.split 5 2617
                  (.leaf 2617 4550)
                  (.split 12 7892
                   (.leaf 43 7892)
                   (.split 1 3926
                    (.leaf 4265 3926)
                    (.leaf 1385 4230))))
                 (.split 12 5801
                  (.leaf 5801 2390)
                  (.split 12 6340
                   (.split 5 563
                    (.leaf 563 6340)
                    (.split 12 4292
                     (.leaf 2091 4292)
                     (.split 6 1369
                      (.split 4 1369
                       (.leaf 1369 6308)
                       (.split 10 1547
                        (.leaf 1547 6388)
                        (.leaf 2611 5580)))
                      (.split 11 8086
                       (.leaf 105 8086)
                       (.split 8 5604
                        (.leaf 2075 5604)
                        (.split 10 7566
                         (.leaf 625 7566)
                         (.leaf 1547 6388)))))))
                   (.split 5 555
                    (.leaf 555 7380)
                    (.split 10 1547
                     (.leaf 1547 6388)
                     (.leaf 2611 5580)))))))))
             (.split 9 6851
              (.split 4 1308
               (.leaf 6851 1308)
               (.split 5 3372
                (.leaf 4819 3372)
                (.split 3 6604
                 (.split 5 563
                  (.leaf 563 6604)
                  (.split 7 3779
                   (.split 10 3779
                    (.leaf 3779 4412)
                    (.split 7 691
                     (.leaf 691 7500)
                     (.split 6 345
                      (.leaf 345 3236)
                      (.leaf 1651 4492))))
                   (.split 8 7460
                    (.leaf 217 7460)
                    (.split 2 7214
                     (.leaf 977 7214)
                     (.split 0 7459
                      (.leaf 7459 732)
                      (.split 1 7462
                       (.leaf 217 7462)
                       (.split 1 6982
                        (.leaf 185 6982)
                        (.leaf 1385 4230))))))))
                 (.split 9 4803
                  (.leaf 4803 3356)
                  (.leaf 6819 1372)))))
              (.split 9 771
               (.split 12 7420
                (.leaf 771 7420)
                (.split 2 3196
                 (.leaf 771 3196)
                 (.split 2 6238
                  (.split 8 1953
                   (.leaf 1953 6238)
                   (.leaf 1707 6484))
                  (.split 5 1326
                   (.leaf 6865 1326)
                   (.split 3 4556
                    (.split 5 2611
                     (.leaf 2611 4556)
                     (.split 7 2771
                      (.leaf 2771 5420)
                      (.leaf 771 3324)))
                    (.split 10 5582
                     (.split 5 2609
                      (.leaf 2609 5582)
                      (.split 7 3795
                       (.leaf 3795 4396)
                       (.leaf 771 3324)))
                     (.split 8 6644
                      (.leaf 1547 6644)
                      (.leaf 1793 6398))))))))
               (.split 1 4838
                (.split 11 3353
                 (.leaf 3353 4838)
                 (.split 6 3417
                  (.leaf 3417 4774)
                  (.split 1 7046
                   (.leaf 121 7046)
                   (.split 3 6542
                    (.leaf 625 6542)
                    (.split 8 8084
                     (.leaf 105 8084)
                     (.split 12 7828
                      (.leaf 105 7828)
                      (.split 10 7566
                       (.leaf 625 7566)
                       (.leaf 1545 6646))))))))
                (.split 6 377
                 (.split 10 5766
                  (.leaf 377 5766)
                  (.split 12 6900
                   (.leaf 1035 6900)
                   (.split 6 2393
                    (.leaf 2393 5798)
                    (.split 3 4494
                     (.leaf 625 4494)
                     (.split 11 8086
                      (.leaf 105 8086)
                      (.leaf 2073 6118))))))
                 (.leaf 3665 4526)))))))))))))))))

end PEqualNP.Outside.L_lib_29195

open PEqualNP.Outside.L_lib_29195

theorem PEqualNP.Outside.L_lib_29195 : (let N : List (List ℕ) := [[3, 9], [0, 3], [7, 8], [4, 10], [5, 11], [6, 7], [2, 7], [8, 12], [1, 3], [3, 4], [4, 5], [5, 6], [1, 8]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hM
  have extra (v : ℕ) (hv : v < 13) : ∃ w ∈ M.getD v [], w ∈ initial v := by
    have size : ∀ i ∈ List.range 13, (base.getD i []).toFinset.card ≤ 2 := by decide +kernel
    by_contra! hn
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      simp only [List.mem_toFinset] at hw ⊢
      by_contra hh
      obtain ⟨lt, ne⟩ := (hM v hv).2.1 w hw
      apply hn w hw
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr lt, by simpa using And.intro ne hh⟩
    have := Finset.card_le_card sub
    have := size v (List.mem_range.mpr hv)
    have := (hM v hv).2.2
    omega
  classical
  let f (v : ℕ) := if hv : v < 13 then (extra v hv).choose else 0
  apply sound M f (fun v hv => (hM v hv).1) _ cert initial _ (by decide +kernel)
  · intro v hv; simpa [f, hv] using (extra v hv).choose_spec.1
  · intro v hv; simpa [f, hv] using (extra v hv).choose_spec.2
