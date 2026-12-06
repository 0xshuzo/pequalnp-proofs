import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29465

def base : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13], [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]]

def separate (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
    ∀ i j, p i ≠ q j

theorem follow {M : List (List ℕ)} {s : ℕ} (hd : s.testBit 1 ≠ s.testBit 4)
    (h : ∀ v < 17, ∃ w ∈ M.getD v [], w < 17 ∧ s.testBit w = s.testBit v) :
    separate M := by
  classical
  let f (v : Fin 17) : Fin 17 := ⟨(h v v.isLt).choose, (h v v.isLt).choose_spec.2.1⟩
  have color (v : Fin 17) (i : ℕ) : s.testBit (f^[i] v) = s.testBit v := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (h _ (f^[i] v).isLt).choose_spec.2.2.trans ih
  refine ⟨fun i => (f^[i] 1 : Fin 17).val, fun i => (f^[i] 4 : Fin 17).val,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(h _ (f^[i] 1).isLt).choose_spec.1, (h _ (f^[i] 4).isLt).choose_spec.1⟩
  · intro i j he
    exact hd ((color 1 i).symm.trans ((congrArg s.testBit he).trans (color 4 j)))

abbrev History := List (ℕ × ℕ)

def allowed (H : History) (v w : ℕ) : Bool :=
  H.all fun (x,t) => x != v || t.testBit w != t.testBit v

def opposite (H : History) (s v : ℕ) : List ℕ :=
  (List.range 17).filter fun w => w != v && allowed H v w && s.testBit w != s.testBit v

def valid (H : History) (s x : ℕ) : Bool :=
  (s.testBit 1 != s.testBit 4) && (List.range 17).all fun v =>
    v == x || (base.getD v []).any (fun w => s.testBit w == s.testBit v) ||
      decide ((opposite H s v).length ≤ 2)

def check (H : History) : List (ℕ × ℕ) → Bool
  | [] => false
  | (s,x)::rest => valid H s x && (x ≥ 17 || check ((x,s)::H) rest)

theorem sound (M : List (List ℕ))
    (hm : ∀ v < 17, (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (steps : List (ℕ × ℕ)) (H : History)
    (hH : ∀ v < 17, ∀ w ∈ M.getD v [], allowed H v w = true)
    (hc : check H steps = true) : separate M := by
  classical
  induction steps generalizing H with
  | nil => contradiction
  | cons pair rest ih =>
    rcases pair with ⟨s,x⟩
    simp only [check, valid, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.mem_range, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨hd, cover⟩, tail⟩ := hc
    by_contra hn
    have bad : ¬ ∀ v < 17, ∃ w ∈ M.getD v [], w < 17 ∧ s.testBit w = s.testBit v :=
      fun h => hn (follow hd h)
    push Not at bad
    obtain ⟨v,hv,hbad⟩ := bad
    have cross (w) (hw : w ∈ M.getD v []) : s.testBit w ≠ s.testBit v :=
      hbad w hw ((hm v hv).2.1 w hw).1
    have forced : v = x := by
      rcases cover v hv with (hx | hb) | hlen
      · exact beq_iff_eq.mp hx
      · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hb
        exact (cross w ((hm v hv).1 w hw) (beq_iff_eq.mp he)).elim
      · have sub : (M.getD v []).toFinset ⊆ (opposite H s v).toFinset := by
          intro w hw
          have mem := List.mem_toFinset.mp hw
          obtain ⟨hlt,hne⟩ := (hm v hv).2.1 w mem
          simpa only [List.mem_toFinset, opposite, List.mem_filter, List.mem_range,
            Bool.and_eq_true, bne_iff_ne] using
            And.intro hlt (And.intro (And.intro hne (hH v hv w mem)) (cross w mem))
        have := Finset.card_le_card sub
        have := (opposite H s v).toFinset_card_le
        have := (hm v hv).2.2
        omega
    subst x
    rcases tail with h | h
    · omega
    · apply hn (ih ((v,s)::H) ?_ h)
      intro u hu w hw
      simp only [allowed, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
      refine ⟨?_, hH u hu w hw⟩
      by_cases he : v = u
      · subst u
        exact Or.inr (cross w hw)
      · exact Or.inl he

def certificate : List (ℕ × ℕ) :=
  [(75434,14),(83306,4),(83370,6),(93354,13),(109226,15),(85802,5),
   (85450,3),(43691,16),(76458,9),(85162,7),(91818,8),(85442,1),
   (109227,10),(114191,14),(4099,1),(47631,16),(130575,8),(130831,7),
   (44714,14),(25002,6),(25066,4),(106159,14),(75178,6),(106,4),
   (131047,4),(130959,6),(113167,10),(4266,7),(95498,3),(95530,5),
   (92098,1),(99330,1),(122639,13),(113839,9),(12970,9),(111786,13),
   (81071,15),(45738,15),(41646,12),(76971,13),(118539,3),(14,12),
   (6158,0),(6159,16),(93350,2),(45739,16),(39431,2),(83270,17)]

end PEqualNP.Outside.L_lib_29465

open PEqualNP.Outside.L_lib_29465

theorem PEqualNP.Outside.L_lib_29465 : (let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13], [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hm
  exact sound M hm certificate [] (by intros; rfl) (by decide +kernel)
