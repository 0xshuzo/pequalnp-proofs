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
theorem casesTrue : ∀ b c d f g h p l : Bool, certifies (tab true b c d true f g h true) p l := by
  intro b c d f g h p l
  cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> cases p <;> cases l <;>
    unfold certifies shape good pt ln <;> decide +kernel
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
