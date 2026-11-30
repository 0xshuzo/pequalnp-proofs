import Mathlib

namespace WeightedMatchingProfile.SelfReduce
open Finset
variable {E : Type} [DecidableEq E]

def shrink (accept : Finset E → Bool) : List E → Finset E → Finset E
  | [], G => G
  | e::es,G => shrink accept es (if accept (G.erase e) then G.erase e else G)

theorem traversal (accept : Finset E → Bool) (win : Finset E → Prop)
    (meaning : ∀ G, accept G=true ↔ ∃ W ⊆ G, win W)
    (es : List E) (G : Finset E) (ok : accept G=true) :
    let T := shrink accept es G
    T ⊆ G ∧ accept T=true ∧ ∀ W⊆T, win W → ∀ e∈es, e∈T → e∈W := by
  induction es generalizing G with
  | nil => simp [shrink,ok]
  | cons e es ih =>
    cases h : accept (G.erase e) with
    | false =>
      simp only [shrink,h,Bool.false_eq_true,if_false]
      obtain ⟨sub,pass,visited⟩ := ih G ok
      refine ⟨sub,pass,?_⟩
      intro W below good a ha mem
      rcases List.mem_cons.mp ha with rfl|tail
      · by_contra outside
        have incl : W ⊆ G.erase e := by
          intro z hz
          exact mem_erase.mpr ⟨fun eq => outside (eq ▸ hz),sub (below hz)⟩
        have passErase := (meaning _).mpr ⟨W,incl,good⟩
        rw [h] at passErase
        contradiction
      · exact visited W below good a tail mem
    | true =>
      simp only [shrink,h,if_true]
      obtain ⟨sub,pass,visited⟩ := ih (G.erase e) h
      refine ⟨sub.trans (erase_subset _ _),pass,?_⟩
      intro W below good a ha mem
      rcases List.mem_cons.mp ha with rfl|tail
      · exact (not_mem_erase e G (sub mem)).elim
      · exact visited W below good a tail mem

theorem recover (accept : Finset E → Bool) (win : Finset E → Prop)
    (meaning : ∀ G, accept G=true ↔ ∃ W ⊆ G, win W)
    (order : List E) (G : Finset E) (ok : accept G=true) (total : ∀ e∈G, e∈order) :
    shrink accept order G ⊆ G ∧ win (shrink accept order G) := by
  obtain ⟨sub,pass,visited⟩ := traversal accept win meaning order G ok
  obtain ⟨W,below,good⟩ := (meaning _).mp pass
  have eq : W=shrink accept order G := Finset.Subset.antisymm below (fun e he =>
    visited W below good e (total e (sub he)) he)
  exact ⟨sub,eq ▸ good⟩

end WeightedMatchingProfile.SelfReduce

namespace WeightedMatchingProfile.Threshold
open Finset
variable {E : Type} [DecidableEq E]

theorem test (G : Finset E) (legal : Finset E→Prop) (w : E→ℤ) (s : Nat)
    (prices : Finset ℤ) (opt : ℤ→ℤ)
    (bound : ∀ d∈prices, ∀ M⊆G, legal M → M.sum w-d*(M.card:ℤ)≤opt d)
    (support : ∃ d∈prices, ∃ M⊆G, legal M ∧ M.card=s ∧ M.sum w=opt d+d*(s:ℤ))
    (threshold : ℤ) :
    (∃ W⊆G, legal W ∧ W.card=s ∧ threshold≤W.sum w) ↔
      ∀ d∈prices, threshold≤opt d+d*(s:ℤ) := by
  constructor
  · rintro ⟨W,hW,legalW,hcard,above⟩ d hd
    have x := bound d hd W hW legalW
    rw [hcard] at x
    omega
  · intro all
    obtain ⟨d,hd,M,hM,hm,hcard,eq⟩ := support
    exact ⟨M,hM,hm,hcard,by rw [eq]; exact all d hd⟩

theorem reconstruct (G : Finset E) (order : List E) (all : ∀ e∈G, e∈order)
    (legal : Finset E→Prop) (w : E→ℤ) (s : Nat) (v : ℤ)
    (prices : Finset ℤ) (opt : Finset E→ℤ→ℤ) (maxCard : Finset E→Nat)
    (shape : ∀ H, (s≤maxCard H) ↔ ∃ M⊆H, legal M ∧ M.card=s)
    (bound : ∀ H, ∀ d∈prices, ∀ M⊆H, legal M → M.sum w-d*(M.card:ℤ)≤opt H d)
    (support : ∀ H, s≤maxCard H → ∃ d∈prices, ∃ M⊆H, legal M ∧
      M.card=s ∧ M.sum w=opt H d+d*(s:ℤ))
    (known : ∃ W⊆G, legal W ∧ W.card=s ∧ v≤W.sum w) :
    let ask := fun H => decide (s≤maxCard H ∧ ∀ d∈prices, v≤opt H d+d*(s:ℤ))
    let answer := SelfReduce.shrink ask order G
    answer⊆G ∧ legal answer ∧ answer.card=s ∧ v≤answer.sum w := by
  let ask := fun H => decide (s≤maxCard H ∧ ∀ d∈prices, v≤opt H d+d*(s:ℤ))
  let win := fun M => legal M ∧ M.card=s ∧ v≤M.sum w
  have meaning (H : Finset E) : ask H=true ↔ ∃ W⊆H, win W := by
    change decide _ = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨yes,hs⟩
      exact (test H legal w s prices (opt H) (bound H) (support H yes) v).mpr hs
    · rintro ⟨W,sub,hW,hc,hw⟩
      have yes := (shape H).mpr ⟨W,sub,hW,hc⟩
      exact ⟨yes,(test H legal w s prices (opt H) (bound H) (support H yes) v).mp
        ⟨W,sub,hW,hc,hw⟩⟩
  exact SelfReduce.recover ask win meaning order G ((meaning _).mpr known) all

end WeightedMatchingProfile.Threshold
