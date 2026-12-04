import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_181.BinaryCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Assignment (V : Type) := V → Bool
def mix (a b c : Assignment V) : Assignment V := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment V) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment V) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment V) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment V) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (V)) (a b c : Assignment V)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all


theorem closed (C : LinClause V) (x y z : Assignment V)
    (hx : ¬LinClauseSat x C) (hy : ¬LinClauseSat y C) (hz : ¬LinClauseSat z C) :
    ¬LinClauseSat (mix x y z) C := by
  simp only [LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q x y z (hx q hq) (hy q hq) (hz q hq)

theorem cancelMix (x y z : Assignment V) : mix x y (mix x y z) = z := by
  funext i
  simp only [mix]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem flip (a : Assignment V) (f : Finset V) (b : Bool) :
    LinEqSat a (f,!b) ↔ ¬LinEqSat a (f,b) := by
  simp only [eqsat_iff]
  generalize parity f a = p
  cases b <;> cases p <;> decide

theorem oneTrue (f : Finset V) (b : Bool) (x v u : Assignment V)
    (hx : ¬LinEqSat x (f,b)) (hv : LinEqSat v (f,b)) (hu : ¬ LinEqSat u (f,b)) :
    LinEqSat (mix x v u) (f,b) := by
  simp only [eqsat_iff] at *
  change parity f (mix x v u) = b
  rw [mix_parity]
  change parity f x ≠ b at hx
  change parity f v = b at hv
  change parity f u ≠ b at hu
  have law (s t u b : Bool) : s ≠ b → t = b → u ≠ b → ((s ^^ t) ^^ u) = b := by
    cases s <;> cases t <;> cases u <;> cases b <;> decide
  exact law _ _ _ _ hx hv hu

def Implies (A R : LinClause V) := ∀ x : Assignment V, LinClauseSat x A → LinClauseSat x R

theorem split {A B R : LinClause V}
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R)
    (na : ¬ Implies A R) (nb : ¬ Implies B R) :
    ∃ (f : Finset V) (b : Bool), (f,b) ∈ A ∧ (f,b) ∉ R ∧ (f,!b) ∉ R ∧
      Implies A (insert (f,b) R) ∧ Implies B (insert (f,!b) R) := by
  classical
  unfold Implies at na nb
  push Not at na nb
  obtain ⟨v,av,rv⟩ := na
  obtain ⟨u,bu,ru⟩ := nb
  obtain ⟨⟨f,b⟩,mem,hit⟩ := av
  have cold : ¬ LinEqSat u (f,b) := fun hu => ru (ent u ⟨_,mem,hu⟩ bu)
  have cut : ∀ x : Assignment V, ¬LinClauseSat x R →
      LinClauseSat x A → LinEqSat x (f,b) := by
    intro x rx ax
    by_contra miss
    let z := mix x v u
    have rz : ¬LinClauseSat z R := closed R x v u rx rv ru
    have bz : ¬LinClauseSat z B := fun bz => rz (ent z ⟨_,mem,oneTrue _ _ x v u miss hit cold⟩ bz)
    have bx : ¬LinClauseSat x B := fun bx => rx (ent x ax bx)
    have bv : ¬LinClauseSat v B := fun bv => rv (ent v ⟨_,mem,hit⟩ bv)
    have bu' := closed B x v z bx bv bz
    exact bu' (by simpa [z,cancelMix] using bu)
  refine ⟨f,b,mem,fun m => rv ⟨_,m,hit⟩,fun m => ru ⟨_,m,(flip _ _ _).2 cold⟩,?_,?_⟩
  · intro x ax
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,cut x rx ax⟩
  · intro x bx
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,(flip _ _ _).2 (fun h => rx (ent x ⟨_,mem,h⟩ bx))⟩

theorem three_lines {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B R : LinClause V} (base : IsLinDerivation F xs) (ha : A∈xs) (hb : B∈xs)
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R) :
    ∃ added : List (LinClause V), added.length ≤ 3 ∧ R ∈ added ∧ IsLinDerivation F (added ++ xs) := by
  classical
  by_cases a : Implies A R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base ha a⟩
  by_cases b : Implies B R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base hb b⟩
  obtain ⟨f,p,mem,rp,rn,aw,bw⟩ := split ent a b
  let L := insert (f,p) R
  let H := insert (f,!p) R
  have d1 : IsLinDerivation F (L::xs) := .weak base ha aw
  have d2 : IsLinDerivation F (H::L::xs) := .weak d1 (List.mem_cons_of_mem _ hb) bw
  refine ⟨[R,H,L],by change 3 ≤ 3; decide,by simp,?_⟩
  cases p with
  | false =>
    apply IsLinDerivation.res d2 (C:=L) (D:=H) (by simp) (by simp)
    have hn : (f,true) ∉ R := rn
    exact ⟨f,by simp [L],by simp [H],by simp [L,H,rp,hn]⟩
  | true =>
    apply IsLinDerivation.res d2 (C:=H) (D:=L) (by simp) (by simp)
    have hn : (f,false) ∉ R := rn
    exact ⟨f,by simp [H],by simp [L],by simp [L,H,rp,hn]⟩

/-- An affine cut that separates one premise from a two-premise branch costs
    at most five new physical lines, including both cuts and all weakenings. -/
theorem five_lines {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B C R : LinClause V} (base : IsLinDerivation F xs)
    (ha : A ∈ xs) (hb : B ∈ xs) (hc : C ∈ xs)
    (f : Finset V) (p : Bool) (rp : (f,p) ∉ R) (rn : (f,!p) ∉ R)
    (one : Implies A (insert (f,p) R))
    (two : ∀ x, LinClauseSat x B → LinClauseSat x C → LinClauseSat x (insert (f,!p) R)) :
    ∃ added : List (LinClause V), added.length ≤ 5 ∧ R ∈ added ∧ IsLinDerivation F (added ++ xs) := by
  classical
  let L := insert (f,p) R
  let H := insert (f,!p) R
  obtain ⟨mid,lim,hm,dm⟩ := three_lines base hb hc two
  have am : A ∈ mid ++ xs := List.mem_append_right _ ha
  have dm' : IsLinDerivation F (L :: (mid ++ xs)) := .weak dm am one
  have hn : H ∈ L :: (mid ++ xs) := List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  refine ⟨R :: L :: mid,?_,by simp,?_⟩
  · simp only [List.length_cons]
    omega
  · change IsLinDerivation F (R :: L :: (mid ++ xs))
    cases p with
    | false =>
      apply IsLinDerivation.res dm' (C:=L) (D:=H) (by simp) hn
      have nr : (f,true) ∉ R := rn
      exact ⟨f,by simp [L],by simp [H],by simp [L,H,rp,nr]⟩
    | true =>
      apply IsLinDerivation.res dm' (C:=H) (D:=L) hn (by simp)
      have nr : (f,false) ∉ R := rn
      exact ⟨f,by simp [H],by simp [L],by simp [L,H,rp,nr]⟩

end PEqualNP.Outside.L_pcx_181.BinaryCover
