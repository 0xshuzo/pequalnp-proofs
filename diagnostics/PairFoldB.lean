import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_179.PairFold
open PEqualNP.ProofComplexity
abbrev Cell := Fin 5 × Fin 4
abbrev Assignment := Cell → Bool
def mix (a b c : Assignment) : Assignment := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset Cell) (a : Assignment) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : Cell} {s : Finset Cell} (hi : i ∉ s)
    (a : Assignment) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset Cell) (a b c : Assignment) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment) (q : LinEq Cell) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq Cell) (a b c : Assignment)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all

def Closed (P : Assignment → Prop) := ∀ a b c, P a → P b → P c → P (mix a b c)
def bad (C : LinClause Cell) (v : Assignment) : Prop := ¬ LinClauseSat v C
theorem closed (C : LinClause Cell) : Closed (bad C) := by
  intro a b c ha hb hc
  simp only [bad,LinClauseSat,not_exists,not_and] at *
  exact fun q hq => mix_false_eq q a b c (ha q hq) (hb q hq) (hc q hq)

def zero : Assignment := fun _ => false
def mark : Assignment := fun v => decide (v = (0,3))
def flip (x : Assignment) : Assignment := mix x zero mark
def rowMiss (v : Assignment) : Prop := ∀ h, v (0,h)=false
abbrev pairMiss (v : Assignment) : Prop := ∀ h : Fin 4, h≠3 → v (0,h)=false ∧ v (1,h)=false
abbrev free (v : Assignment) : Prop := ∀ i j : Fin 5, ∀ h : Fin 4,
  v (i,h)=true → v (j,h)=true → i=j

theorem flip_closed {P : Assignment → Prop} (hp : Closed P) {a : Assignment}
    (ha : P a) (hf : P (flip a)) {b : Assignment} (hb : P b) : P (flip b) := by
  have hh := hp b a (flip a) hb ha hf
  have eq : mix b a (flip a) = flip b := by
    funext j
    simp only [mix,flip,zero]
    cases b j <;> cases a j <;> cases mark j <;> rfl
  rwa [eq] at hh

theorem force_row {C B : LinClause Cell}
    (agrees : ∀ v, free v → (bad C v ↔ pairMiss v))
    (cover : ∀ v, bad C v → rowMiss v ∨ bad B v)
    (needs : ¬ ∀ v, bad C v → bad B v) :
    ∀ v, bad C v → ∀ h : Fin 4, h≠3 → v (0,h)=false := by
  have z : bad C zero := (agrees zero (by decide +kernel)).mpr (by decide +kernel)
  have fz : bad C (flip zero) := (agrees _ (by decide +kernel)).mpr (by decide +kernel)
  have stable {x} (hx : bad C x) : bad C (flip x) := flip_closed (closed _) z fz hx
  intro x hx h hh
  by_contra opposite
  have nx : ¬rowMiss x := fun v => opposite (v h)
  have nf : ¬ rowMiss (flip x) := by
    intro v
    have := v h
    simpa [flip,mix,zero,mark,hh,opposite] using this
  have bx := (cover _ hx).resolve_left nx
  have bfx := (cover _ (stable hx)).resolve_left nf
  apply needs
  intro y hy
  rcases cover _ hy with my|done
  · have no : ¬ rowMiss (flip y) := by
      intro q
      have e := q 3
      simp [flip,mix,zero,mark,my 3] at e
    have byflip := (cover _ (stable hy)).resolve_left no
    have back := flip_closed (closed _) bx bfx byflip
    have eq : flip (flip y)=y := by
      funext j
      simp only [flip,mix,zero]
      cases y j <;> cases mark j <;> rfl
    rwa [eq] at back
  · exact done

abbrev Small := Fin 2 × Fin 3
def embed (g : Small → Bool) : Assignment := fun z =>
  if r : z.1.val<2 then if h : z.2.val<3 then g (⟨z.1.val,r⟩,⟨z.2.val,h⟩) else false
  else false

theorem isolated {C B : LinClause Cell}
    (agrees : ∀ v, free v → (bad C v ↔ pairMiss v))
    (cover : ∀ v, bad C v → rowMiss v ∨ bad B v) (needs : ¬ ∀ v, bad C v → bad B v)
    {g : Small → Bool} (hg : bad C (embed g)) : g = fun _ => false := by
  have left (h : Fin 3) : g (0,h)=false := by
    have e := force_row agrees cover needs _ hg (⟨h.val,by omega⟩ : Fin 4) (by intro eq; have := congrArg Fin.val eq; simp at this; omega)
    simpa [embed,h.isLt] using e
  have one (i : Fin 5) (h : Fin 4) : embed g (i,h)=true → i=1 := by
    fin_cases i <;> fin_cases h <;> simp [embed,left]
  have ok : free (embed g) := fun i j h a b => (one i h a).trans (one j h b).symm
  have right (h : Fin 3) : g (1,h)=false := by
    have e := ((agrees _ ok).mp hg (⟨h.val,by omega⟩ : Fin 4) (by intro eq; have := congrArg Fin.val eq; simp at this; omega)).2
    simpa [embed,h.isLt] using e
  funext z
  rcases z with ⟨i,h⟩
  fin_cases i
  · exact left h
  · exact right h

/-- An indispensable direct use of the raw row demand to derive a physical
linear clause representing the two-owner, three-hole box needs six equations. -/
theorem six (C B : LinClause Cell) (agrees : ∀ v, free v → (bad C v ↔ pairMiss v))
    (cover : ∀ v, bad C v → rowMiss v ∨ bad B v) (needs : ¬ ∀ v, bad C v → bad B v) : 6 ≤ C.card := by
  let sig (g : Small → Bool) (q : ↥C) := parity q.val.1 (embed g)
  have z := (agrees zero (by decide +kernel)).mpr (by decide +kernel)
  have inj : Function.Injective sig := by
    intro a b eq
    let ab : Small → Bool := fun u => a u ^^ b u
    have emb : mix zero (embed a) (embed b) = embed ab := by
      funext u
      simp only [mix,zero,embed,ab]
      split <;> (try split) <;> simp
    have badmix : bad C (mix zero (embed a) (embed b)) := by
      rintro ⟨q,hq,sat⟩
      have e : parity q.1 (embed a) = parity q.1 (embed b) := congrFun eq ⟨q,hq⟩
      have sat0 := (eqsat_iff _ _).mp sat
      rw [mix_parity,e] at sat0
      have red : parity q.1 zero = q.2 := by
        cases u : parity q.1 (embed b) <;> simpa [u] using sat0
      exact z ⟨q,hq,(eqsat_iff _ _).mpr red⟩
    rw [emb] at badmix
    have hz := isolated agrees cover needs badmix
    funext u
    have eu := congrFun hz u
    change (a u ^^ b u) = false at eu
    cases ea : a u <;> cases eb : b u <;> simp_all
  have card := Fintype.card_le_of_injective sig inj
  have bound : 64 ≤ 2^C.card := by simpa [Small] using card
  by_contra! h
  have small : 2^C.card ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end PEqualNP.Outside.L_pcx_179.PairFold
