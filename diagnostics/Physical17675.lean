import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17675.Match
open PEqualNP.HeptadCover
abbrev J := Fin 3
abbrev M := J → J → Bool
def tab (a b c d e f g h i : Bool) : M := ![![a,b,c],![d,e,f],![g,h,i]]
def num (m : M) (p l : Bool) : Nat :=
1 * (m 0 0).toNat + 2 * (m 0 1).toNat + 4 * (m 0 2).toNat + 8 * (m 1 0).toNat + 16 * (m 1 1).toNat + 32 * (m 1 2).toNat + 64 * (m 2 0).toNat + 128 * (m 2 1).toNat + 256 * (m 2 2).toNat + 512*p.toNat + 1024*l.toNat
def samples (i : Nat) : List Nat := match i with
  | 273 => [56,49,42,35,28]
  | 275 => [56,42,35,28,14]
  | 277 => [56,42,28,21,14]
  | 279 => [56,42,28,14,7]
  | 281 => [56,49,35,28,21]
  | 285 => [56,34,28,21,7]
  | 305 => [56,49,28,21,14]
  | 307 => [56,33,28,14,7]
  | 309 => [56,28,21,14,7]
  | 313 => [56,49,28,21,7]
  | 337 => [56,49,42,35,21]
  | 339 => [56,42,35,20,7]
  | 345 => [56,49,35,21,7]
  | 369 => [56,49,21,10,7]
  | 371 => [56,33,20,10,7]
  | 401 => [56,49,42,35,14]
  | 403 => [56,42,35,14,7]
  | 405 => [56,42,17,14,7]
  | 409 => [56,49,35,12,7]
  | 413 => [56,34,17,12,7]
  | 465 => [56,49,42,35,7]
  | 785 => [56,49,42,35,28]
  | 821 => [56,28,21,14,3]
  | 857 => [56,49,35,21,6]
  | 915 => [56,42,35,14,5]
  | 1297 => [49,42,35,28,21]
  | 1303 => [48,42,28,14,7]
  | 1337 => [49,40,28,21,7]
  | 1489 => [49,42,35,24,7]
  | 1809 => [49,42,35,28,21]
  | _ => []

def sample (m : M) (p l : Bool) (j : Fin 5) := (samples (num m p l)).getD j.val 0
abbrev pt (s : Nat) (i : J) := s.testBit i.val=true
abbrev ln (s : Nat) (i : J) := s.testBit (3+i.val)=true
abbrev shape (m : M) (p l : Bool) :=
  (∀ i, m i i=true) ∧
  (∀ i i' j j', i≠i' → j≠j' → m i j=true → m i j'=true → m i' j=true → m i' j'=false) ∧
  (p=true → ∀ j, (∀ i, m i j=true) ∨ (Finset.univ.filter (fun i => m i j=true)).card≤1) ∧
  (l=true → ∀ i, (∀ j, m i j=true) ∨ (Finset.univ.filter (fun j => m i j=true)).card≤1)
abbrev good (m : M) (p l : Bool) (s : Nat) :=
  (∀ i j, pt s i → ln s j → m i j=false) ∧
  (p=true → ¬∀ i, pt s i) ∧ (l=true → ¬∀ j, ln s j)
abbrev certifies (m : M) (p l : Bool) := shape m p l →
  (∀ y : Fin 5, good m p l (sample m p l y)) ∧
  ∀ i j : Fin 5, i≠j → ∃ v : J,
    (pt (sample m p l i) v ∨ pt (sample m p l j) v) ∧
    (ln (sample m p l i) v ∨ ln (sample m p l j) v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem casesTrue : ∀ b c d f g h p l : Bool, certifies (tab true b c d true f g h true) p l := by decide +kernel
theorem complete (m : M) (p l : Bool) : certifies m p l := by
  intro hs
  let other := tab true (m 0 1) (m 0 2) (m 1 0) true (m 1 2) (m 2 0) (m 2 1) true
  have eq : other=m := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hs.1 _).symm
  have h : certifies other p l := casesTrue _ _ _ _ _ _ _ _
  exact (eq ▸ h) hs

abbrev V := Fin 13 ⊕ Fin 13
abbrev I := Fin 13
def row (P L : J → I) (s : Nat) : Finset V :=
  ((Finset.univ.filter fun i => pt s i).image P).disjSum ((Finset.univ.filter fun i => ln s i).image L)
def flag (P L : J → I) (j : J) : Finset V := {Sum.inl (P j), Sum.inr (L j)}
def lit (A S : Finset V) := ∃ v∈A, v∈S
theorem noMatching (m : M) (p l : Bool) (hs : shape m p l) (P L : J → I) (arms : Fin 4 → Finset V)
    (pos : ∀ z t, lit (arms t) (flag P L z))
    (neg : ∀ s : Nat, good m p l s → ¬∀ t, lit (arms t) (row P L s)) : False := by
  classical
  obtain ⟨vg,separate⟩ := complete m p l hs
  have ev (j : Fin 5) : ∃ t : Fin 4, ¬lit (arms t) (row P L (sample m p l j)) := by
    simpa only [not_forall] using neg _ (vg j)
  choose color bad using ev
  have inj : Function.Injective color := by
    intro i j eq
    by_contra ne
    obtain ⟨z,hp,hl⟩ := separate i j ne
    obtain ⟨v,vm,vf⟩ := pos z (color i)
    have vcase : v=Sum.inl (P z) ∨ v=Sum.inr (L z) := by simpa [flag] using vf
    have part (s : Nat) : (pt s z → Sum.inl (P z)∈row P L s) ∧ (ln s z → Sum.inr (L z)∈row P L s) := by
      constructor <;> intro h
      · have hm : P z ∈ (Finset.univ.filter fun i => pt s i).image P := Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
        simpa [row] using hm
      · have hm : L z ∈ (Finset.univ.filter fun i => ln s i).image L := Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
        simpa [row] using hm
    have hit : v∈row P L (sample m p l i) ∨ v∈row P L (sample m p l j) := by
      rcases vcase with rfl|rfl
      · exact hp.imp (part _).1 (part _).1
      · exact hl.imp (part _).2 (part _).2
    rcases hit with hi|hj
    · exact bad i ⟨v,vm,hi⟩
    · exact bad j ⟨v,eq ▸ vm,hj⟩
  have n:=Fintype.card_le_of_injective color inj
  norm_num at n
end PEqualNP.Outside.L_meta_17675.Match
namespace PEqualNP.Outside.L_meta_17675.Match
open PEqualNP.HeptadCover
def matrix (P L : J → I) : M := fun i j => decide (P i ∈ singerLines3 (L j))
abbrev col (P : J → I) := ∃ t : I, ∀ i, P i ∈ singerLines3 t
abbrev concur (L : J → I) := ∃ u : I, ∀ j, u ∈ singerLines3 (L j)
abbrev Good (s : Finset V) := (∀ p ∈ s.toLeft, ∀ l ∈ s.toRight, p ∉ singerLines3 l) ∧ s.toRight.card≤3 ∧
  (∀ l, (s.toLeft ∩ singerLines3 l).card≤2) ∧ (∀ p : I, (s.toRight.filter fun l => p∈singerLines3 l).card≤2)

set_option maxHeartbeats 0 in
theorem unique : ∀ p q a b : I, p≠q → a≠b → p ∈ singerLines3 a → p ∈ singerLines3 b →
  q ∈ singerLines3 a → q ∉ singerLines3 b := by decide +kernel

theorem shapeFor (P L : J → I) (ip : Function.Injective P) (il : Function.Injective L)
    (ed : ∀ i, P i ∈ singerLines3 (L i)) : shape (matrix P L) (decide (col P)) (decide (concur L)) := by
  refine ⟨fun i => decide_eq_true (ed i),?_,?_,?_⟩
  · intro i i' j j' hn hm h1 h2 h3
    exact decide_eq_false (unique _ _ _ _ (ip.ne hn) (il.ne hm) (of_decide_eq_true h1) (of_decide_eq_true h2) (of_decide_eq_true h3))
  · intro hc j
    obtain ⟨t,ht⟩ := of_decide_eq_true hc
    by_cases eq : L j=t
    · exact Or.inl (fun i => decide_eq_true (by rw [eq];exact ht i))
    · apply Or.inr
      apply Finset.card_le_one.mpr
      intro i hi k hk
      by_contra hn
      have ii := of_decide_eq_true (Finset.mem_filter.mp hi).2
      have kk := of_decide_eq_true (Finset.mem_filter.mp hk).2
      exact unique _ _ _ _ (ip.ne hn) eq ii (ht i) kk (ht k)
  · intro hc i
    obtain ⟨u,hu⟩ := of_decide_eq_true hc
    by_cases eq : P i=u
    · exact Or.inl (fun j => decide_eq_true (by rw [eq];exact hu j))
    · apply Or.inr
      apply Finset.card_le_one.mpr
      intro j hj k hk
      by_contra hn
      have jj := of_decide_eq_true (Finset.mem_filter.mp hj).2
      have kk := of_decide_eq_true (Finset.mem_filter.mp hk).2
      exact unique _ _ _ _ eq (il.ne hn) jj kk (hu j) (hu k)

theorem atMostTwo {s : Finset J} {f : J → I} {T : Finset I}
    (ban : ¬∀ i : J, i∈s ∧ f i∈T) : (s.image f ∩ T).card≤2 := by
  classical
  obtain ⟨i,h⟩ := not_forall.mp ban
  have sub : s.image f ∩ T ⊆ ((Finset.univ : Finset J).erase i).image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    have ne : y≠i := by rintro rfl; exact h ⟨hy,(Finset.mem_inter.mp hx).2⟩
    exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_image_le
    _ = 2 := by simp

theorem planeGood (P L : J → I) (s : Nat) (hs : good (matrix P L) (decide (col P)) (decide (concur L)) s) :
    Good (row P L s) := by
  classical
  let A := Finset.univ.filter fun i : J => pt s i
  let B := Finset.univ.filter fun i : J => ln s i
  have hl : (row P L s).toLeft=A.image P := by simp [row,A]
  have hr : (row P L s).toRight=B.image L := by simp [row,B]
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp l hm
    rw [hl] at hp
    rw [hr] at hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    exact of_decide_eq_false (hs.1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · rw [hr]
    calc _ ≤ B.card := Finset.card_image_le
         _ ≤ Fintype.card J := Finset.card_le_univ B
         _ = 3 := by decide
  · intro l
    rw [hl]
    apply atMostTwo
    intro all
    exact hs.2.1 (decide_eq_true ⟨l,fun i => (all i).2⟩) (fun i => (Finset.mem_filter.mp (all i).1).2)
  · intro p
    rw [hr]
    let T := Finset.univ.filter fun l => p∈singerLines3 l
    have eq : (B.image L).filter (fun l => p∈singerLines3 l) = B.image L ∩ T := by ext l;simp [T]
    rw [eq]
    apply atMostTwo
    intro all
    exact hs.2.2 (decide_eq_true ⟨p,fun i => (Finset.mem_filter.mp (all i).2).2⟩) (fun i => (Finset.mem_filter.mp (all i).1).2)

theorem planeNoThree (arms : Fin 4 → Finset V) (P L : J → I) (ip : Function.Injective P) (il : Function.Injective L)
    (inc : ∀ i, P i∈singerLines3 (L i)) (accept : ∀ z t, lit (arms t) (flag P L z))
    (reject : ∀ s : Finset V, Good s → ¬∀ t, lit (arms t) s) : False :=
  noMatching _ _ _ (shapeFor P L ip il inc) P L arms accept (fun s hs => reject _ (planeGood P L s hs))

theorem monotoneGood {s t : Finset V} (st : s⊆t) (ht : Good t) : Good s := by
  have L : s.toLeft ⊆ t.toLeft := by intro p hp;simpa using st (show Sum.inl p∈s by simpa using hp)
  have R : s.toRight ⊆ t.toRight := by intro p hp;simpa using st (show Sum.inr p∈s by simpa using hp)
  refine ⟨fun p hp l hl => ht.1 p (L hp) l (R hl),(Finset.card_le_card R).trans ht.2.1,?_,?_⟩
  · intro l
    apply (Finset.card_le_card _).trans (ht.2.2.1 l)
    intro x hx
    exact Finset.mem_inter.mpr ⟨L (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩
  · intro p
    have h : (s.toRight.filter fun l => p ∈ singerLines3 l) ⊆ t.toRight.filter fun l => p∈singerLines3 l := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨R (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
    exact (Finset.card_le_card h).trans (ht.2.2.2 p)

theorem pairNoThree (arms : Fin 4 → Finset V) (P L : J → I) (ip : Function.Injective P) (il : Function.Injective L)
    (inc : ∀ i, P i∈singerLines3 (L i)) (accept : ∀ z t, lit (arms t) (flag P L z))
    (sep : ∀ s t : Finset V, s.card≤2 → t.card≤2 → Good (s∪t) →
      lit (arms 0) s → lit (arms 1) s → lit (arms 2) t → ¬lit (arms 3) t) : False := by
  apply planeNoThree arms P L ip il inc accept
  intro U hU each
  obtain ⟨a,aa,au⟩ := each 0
  obtain ⟨b,bb,bu⟩ := each 1
  obtain ⟨c,cc,cu⟩ := each 2
  obtain ⟨d,dd,du⟩ := each 3
  have card (x y : V) : ({x,y} : Finset V).card≤2 := by
    exact (Finset.card_insert_le x {y}).trans (by simp)
  have sub : ({a,b} ∪ {c,d} : Finset V) ⊆ U := by
    intro v hv
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with (rfl|rfl)|(rfl|rfl) <;> assumption
  exact sep {a,b} {c,d} (card ..) (card ..) (monotoneGood sub hU) ⟨a,aa,by simp⟩ ⟨b,bb,by simp⟩ ⟨c,cc,by simp⟩ ⟨d,dd,by simp⟩
end PEqualNP.Outside.L_meta_17675.Match
