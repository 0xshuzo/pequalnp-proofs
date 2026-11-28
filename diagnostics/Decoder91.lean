import PEqualNP.MetaComplexity.Helpers.ReadersExport

namespace DecoderPeel
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Readers
abbrev V := Fin 63
abbrev F := (V → Bool) → Bool
def single (r : V) (i : V) : Bool := decide (i = r)
def dyad (p r : V) (i : V) : Bool := decide (i = p ∨ i = r)
theorem samples (p q r : V) (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) :
    set2 (single r) p false q false = single r ∧
    set2 (single r) p true q false = dyad p r ∧
    set2 (single r) p false q true = dyad q r := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> by_cases hp : i = p <;> by_cases hq : i = q <;>
    by_cases hr : i = r <;> simp_all [set2,single,dyad,Function.update_of_ne,eq_comm]
def Rich (B : V → V → Bool) := ∀ (T : Finset V) (p q : V), 34 ≤ T.card →
    (∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r = true) ∧
    (p ≠ q → ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r ≠ B q r)
structure Matches (B : V → V → Bool) (T : Finset V) (f : F) : Prop where
  active : ∀ p, Dep f p → p ∈ T
  one : ∀ p ∈ T, f (single p) = false
  two : ∀ p ∈ T, ∀ r ∈ T, p ≠ r → f (dyad p r) = B p r
theorem fixSingle (p r : V) (hp : r ≠ p) : Function.update (single r) p false = single r ∧
    Function.update (single r) p true = dyad p r := by
  constructor <;> funext i <;> by_cases hi : i = p <;>
    simp_all [single,dyad,Function.update_of_ne,eq_comm]
theorem dropDyad (p r q : V) (ha : r ≠ p) (hb : q ≠ p) :
    Function.update (dyad r q) p false = dyad r q := by
  funext i; by_cases h : i = p <;> simp_all [dyad,Function.update_of_ne,eq_comm]
theorem depends {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card)
    (p : V) (hp : p ∈ T) : Dep f p := by
  obtain ⟨r,hr,rp,_,hb⟩ := (rich T p p ht).1
  refine ⟨single r,?_⟩
  have e : !(single r p) = true := by simp [single,rp.symm]
  rw [e,(fixSingle p r rp).2,m.two p hp r hr rp.symm,hb,m.one r hr]
  decide
theorem nonconstant {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card) :
    RestrNC f := by
  intro p dep b
  have hp := m.active p dep
  obtain ⟨q,hq,qp,_,hb⟩ := (rich T p p ht).1
  cases b with
  | false =>
    obtain ⟨r,hr,rq,rp,hbr⟩ := (rich T q p ht).1
    refine ⟨single q,dyad q r,?_⟩
    rw [(fixSingle p q qp).1,dropDyad p q r qp rp,m.one q hq,m.two q hq r hr rq.symm,hbr]
    decide
  | true =>
    have e : Function.update (single p) p true = single p := by
      funext i; by_cases hi : i = p <;> simp_all [single,Function.update_of_ne]
    refine ⟨single p,single q,?_⟩
    rw [e,(fixSingle p q qp).2,m.one p hp,m.two p hp q hq qp.symm,hb]
    decide
theorem nofunnel {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card) :
    NoFunnel f := by
  apply noFunnel_of_sep
  intro p q pq dp dq
  have hp := m.active p dp
  have hq := m.active q dq
  obtain ⟨a,ha,ap,aq,hit⟩ := (rich T p q ht).1
  obtain ⟨b,hb,bq,bp,hit2⟩ := (rich T q p ht).1
  obtain ⟨c,hc,cp,cq,ne⟩ := (rich T p q ht).2 pq
  obtain ⟨a0,a1,_⟩ := samples p q a pq ap aq
  obtain ⟨b0,_,b1⟩ := samples p q b pq bp bq
  obtain ⟨_,c1,c2⟩ := samples p q c pq cp cq
  refine ⟨⟨single a,?_⟩,⟨single b,?_⟩,⟨single c,?_⟩⟩
  · rw [a1,a0,m.one a ha,m.two p hp a ha ap.symm,hit]; decide
  · rw [b1,b0,m.one b hb,m.two q hq b hb bq.symm,hit2]; decide
  · rw [c1,c2,m.two p hp c hc cp.symm,m.two q hq c hc cq.symm]; exact ne
theorem shrinks {B T f} (m : Matches B T f) (p : V) :
    Matches B (T.erase p) (fun x => f (Function.update x p false)) := by
  constructor
  · intro i hi
    obtain ⟨x,h⟩ := hi
    change f (Function.update (Function.update x i (!x i)) p false) ≠ f (Function.update x p false) at h
    by_cases e : i = p
    · subst i; simp at h
    · apply Finset.mem_erase.mpr
      refine ⟨e,m.active i ⟨Function.update x p false,?_⟩⟩
      have eq : Function.update (Function.update x p false) i (!(Function.update x p false i)) =
          Function.update (Function.update x i (!x i)) p false := by
        funext u; by_cases hu : u = i <;> by_cases hv : u = p <;>
          simp_all [Function.update_of_ne,eq_comm]
      rw [eq]; exact h
  · intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    simpa only [(fixSingle p i ne).1] using m.one i mem
  · intro i hi j hj ne
    obtain ⟨ip,im⟩ := Finset.mem_erase.mp hi
    obtain ⟨jp,jm⟩ := Finset.mem_erase.mp hj
    simpa only [dropDyad p i j ip jp] using m.two i im j jm ne
theorem floor (B : V → V → Bool) (rich : Rich B) (d : Nat) (T : Finset V) (f : F)
    (s : Nat) (ht : T.card = 34 + d) (m : Matches B T f) (hs : HasCircuitSize 63 f s) :
    33 + 2*d ≤ s := by
  induction d generalizing T f s with
  | zero =>
    have h := PermInputs.dep_lower_set 63 f T (depends m rich (by omega)) s hs
    omega
  | succ d ih =>
    have ht' : 34 ≤ T.card := by omega
    obtain ⟨p,hp,_,_,_⟩ := (rich T 0 0 ht').1
    obtain ⟨q,hq,pay⟩ := fanout_step 62 f s ⟨p,depends m rich ht' p hp⟩
      (nonconstant m rich ht') (nofunnel m rich ht') hs
    have step : Drop f q false 2 s := by
      rcases pay with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · obtain ⟨j,hj,hc⟩ := h; exact ⟨j,by omega,hc⟩
      · obtain ⟨j,hj,hc⟩ := h; exact ⟨j,by omega,hc⟩
      · exact h
    obtain ⟨j,js,hj⟩ := step
    have card : (T.erase q).card = 34+d := by rw [Finset.card_erase_of_mem (m.active q hq)]; omega
    have := ih _ _ _ card (shrinks m q) hj
    omega
theorem crossedDecoder (B : V → V → Bool) (rich : Rich B) (f : F) (s : Nat)
    (m : Matches B Finset.univ f) (hs : HasCircuitSize 63 f s) : 91 ≤ s :=
  floor B rich 29 _ _ _ (by decide) m hs
end DecoderPeel
