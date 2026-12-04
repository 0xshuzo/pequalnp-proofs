import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_181.MatchingRows
open scoped BigOperators
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem false_res {C D R : LinClause V} (h : IsLinResolvent C D R)
    (a : V → Bool) (hR : ¬ LinClauseSat a R) :
    ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := by
  obtain ⟨f, hC, hD, rfl⟩ := h
  by_cases hf : Odd (f.filter (fun v => a v = true)).card
  · left
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    have := hs.1 hf
    cases this
  · right
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    exact hf (hs.2 rfl)



theorem falseAncestor {F : Set (LinClause V)} {pi : List (LinClause V)}
    (d : IsLinDerivation F pi) (a : V → Bool) : ∀ R ∈ pi,
    ¬ LinClauseSat a R → ∃ Q ∈ pi, Q ∈ F ∧ ¬ LinClauseSat a Q := by
  induction d with
  | nil => simp
  | @ax ps C d hC ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨_,List.Mem.head _,hC,hf⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
  | @res ps C D A d hc hd rule ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · obtain h | h := false_res rule a hf
      · obtain ⟨Q,hq,hF,hn⟩ := ih C hc h
        exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
      · obtain ⟨Q,hq,hF,hn⟩ := ih D hd h
        exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
  | @weak ps C A d hc rule ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · obtain ⟨Q,hq,hF,hn⟩ := ih C hc (fun hh => hf (rule a hh))
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩

abbrev Cell := Fin 5 × Fin 4
abbrev Formula := linOfClause '' PHP 5 4
def demand (i : Fin 5) : Clause Cell := Finset.univ.image (fun h : Fin 4 => ((i,h),true))
def board (p : Equiv.Perm (Fin 4)) (z : Cell) : Bool :=
  Fin.cases false (fun i => decide (p i = z.2)) z.1

theorem single (v : Cell) (s : Bool) (a : Cell → Bool) :
    LinEqSat a ({v},s) ↔ a v = s := by
  cases h : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, h]

theorem embed {a : Cell → Bool} {c : Clause Cell} (yes : ClauseSat a c) :
    LinClauseSat a (linOfClause c) := by
  obtain ⟨⟨v,s⟩,mem,hs⟩ := yes
  exact ⟨({v},s), Finset.mem_image.mpr ⟨(v,s),mem,rfl⟩, (single _ _ _).mpr hs⟩

theorem column (p : Equiv.Perm (Fin 4)) (i j : Fin 5) (k : Fin 4)
    (hi : board p (i,k) = true) (hj : board p (j,k) = true) : i = j := by
  cases i using Fin.cases with
  | zero => simp [board] at hi
  | succ a =>
    cases j using Fin.cases with
    | zero => simp [board] at hj
    | succ b =>
      have u : p a = k := by simpa [board] using hi
      have v : p b = k := by simpa [board] using hj
      exact congrArg Fin.succ (p.injective (u.trans v.symm))

theorem uniqueBad (p : Equiv.Perm (Fin 4)) {q : LinClause Cell}
    (mem : q ∈ Formula) (bad : ¬LinClauseSat (board p) q) : q = linOfClause (demand 0) := by
  obtain ⟨c,hc,rfl⟩ := mem
  rcases hc with ⟨i,rfl⟩ | ⟨i,j,k,ne,rfl⟩
  · cases i using Fin.cases with
    | zero => rfl
    | succ a =>
      exfalso; apply bad; apply embed
      exact ⟨((a.succ,p a),true),Finset.mem_image.mpr ⟨p a,Finset.mem_univ _,rfl⟩,by simp [board]⟩
  · exfalso; apply bad; apply embed
    cases hi : board p (i,k) with
    | false => exact ⟨((i,k),false),by simp,hi⟩
    | true =>
      cases hj : board p (j,k) with
      | false => exact ⟨((j,k),false),by simp,hj⟩
      | true => exact (ne (column p i j k hi hj)).elim

theorem everyMatching {pi : List (LinClause Cell)} (d : IsLinDerivation Formula pi)
    (missing : linOfClause (demand 0) ∉ pi) (f : Finset Cell) (s : Bool)
    (occurs : ({(f,s)} : LinClause Cell) ∈ pi) (p : Equiv.Perm (Fin 4)) :
    LinEqSat (board p) (f,s) := by
  by_contra bad
  have hc : ¬LinClauseSat (board p) ({(f,s)} : LinClause Cell) := by
    rintro ⟨z,hz,ok⟩; obtain rfl := Finset.mem_singleton.mp hz; exact bad ok
  obtain ⟨Q,hQ,hF,hbad⟩ := falseAncestor d _ _ occurs hc
  exact missing (uniqueBad p hF hbad ▸ hQ)

def coeff (f : Finset Cell) (i j : Fin 4) : ZMod 2 :=
  if (i.succ,j) ∈ f then 1 else 0

theorem matchingCount (f : Finset Cell) (p : Equiv.Perm (Fin 4)) :
    (↑(f.filter (fun z => board p z = true)).card : ZMod 2) = ∑ i, coeff f i (p i) := by
  classical
  let G : Finset (Fin 4) := Finset.univ.filter (fun i => (i.succ,p i) ∈ f)
  let cell : Fin 4 → Cell := fun i => (i.succ,p i)
  have hg : f.filter (fun z => board p z = true) = G.image cell := by
    ext z
    obtain ⟨r,h⟩ := z
    cases r using Fin.cases with
    | zero => simp [G, cell,board]
    | succ i =>
      constructor
      · intro hz
        obtain ⟨hf,ht⟩ := Finset.mem_filter.mp hz
        have eq : p i = h := by simpa [board] using ht
        subst h
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hf⟩,rfl⟩
      · intro hz
        obtain ⟨j,hj,hp⟩ := Finset.mem_image.mp hz
        have e1 : j.succ = i.succ := congrArg Prod.fst hp
        obtain rfl : j = i := Fin.succ_inj.mp e1
        have e2 : p j = h := congrArg Prod.snd hp
        subst h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,by simp [board]⟩
  have hj : Function.Injective cell := by
    intro i j he
    exact Fin.succ_inj.mp (congrArg Prod.fst he)
  rw [hg,Finset.card_image_of_injective G hj]
  calc
    (↑G.card : ZMod 2) = ∑ _i ∈ G, (1 : ZMod 2) := by simp
    _ = ∑ i, coeff f i (p i) := by simp [G,coeff,Finset.sum_filter]

theorem matchingCost {pi : List (LinClause Cell)} (d : IsLinDerivation Formula pi)
    (missing : linOfClause (demand 0) ∉ pi) (f : Finset Cell) (s : Bool)
    (occurs : ({(f,s)} : LinClause Cell) ∈ pi) (p : Equiv.Perm (Fin 4)) :
    (∑ i, coeff f i (p i)) = if s then (1 : ZMod 2) else 0 := by
  have eq := everyMatching d missing f s occurs p
  let n := (f.filter (fun z => board p z = true)).card
  change Odd n ↔ s = true at eq
  rw [Nat.odd_iff] at eq
  rw [← matchingCount]
  change (↑n : ZMod 2) = _
  cases s with
  | false =>
    have hn : n % 2 = 0 := by simp at eq; omega
    simpa [ZMod.natCast_mod] using congrArg (fun z : Nat => (z : ZMod 2)) hn
  | true =>
    have hn : n % 2 = 1 := eq.mpr rfl
    simpa [ZMod.natCast_mod] using congrArg (fun z : Nat => (z : ZMod 2)) hn
end PEqualNP.Outside.L_pcx_181.MatchingRows
