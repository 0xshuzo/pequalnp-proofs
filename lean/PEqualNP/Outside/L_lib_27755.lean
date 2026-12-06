import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_27755

def formula : List (List ℕ) :=
  [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]]

abbrev Pos := Fin 34 × Fin 3
def idx (k : Pos) := 3 * k.1.val + k.2.val
def lit (k : Pos) := (formula.getD k.1 []).getD k.2 0
def ev (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)
def image (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def pull (A : ℕ → Bool) (f : ℕ → ℕ) (v : ℕ) := ev A (f v)

theorem image_var (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

theorem pull_flip (A : ℕ → Bool) (f : ℕ → ℕ) (z : ℕ → Bool) (l : ℕ) :
    ev (fun x => pull A f x != z x) l = (ev A (image f l) != z (l / 2)) := by
  unfold ev
  rw [image_var]
  dsimp only [pull, ev, image]
  generalize f (l / 2) = t
  have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases ht with ht | ht <;> rcases hl with hl | hl <;>
    cases A (t / 2) <;> cases z (l / 2) <;> simp [ht, hl, Nat.add_mod]

def delMask (d : Fin 34) : ℕ :=
  [67807052,206128046,102163720,102163848,42485536,172493600,172491552,42485554,139076384,172493568,90343496,101623112,58726400,42485552,180885792,172497184,59250688,157288512,42484512,190842944,42473760,101623688,172507936,42551090,60824688,72000320,195042416,172499744,90605640,59791360,59250976,60823552,59774976,4891456].getD d 0

theorem deletion : ∀ t d : Fin 34, d ≠ t → ∀ h : Bool, ∃ p : Fin 3,
    ev (delMask t).testBit (lit (d,p)) = h := by decide +kernel

def anchor (k : Pos) := (1914164833126184544003208716581 : ℕ).testBit (idx k)

def anchorPos (j : Fin 33) : Pos :=
  let n := [0,2,5,8,13,16,17,18,23,25,27,31,33,35,37,39,41,42,43,49,54,55,56,59,63,67,73,75,88,91,93,99,100].getD j 0
  (Fin.ofNat 34 (n / 3), Fin.ofNat 3 n)

theorem anchors : ∀ d p, anchor (d,p) = true → ∃ j, anchorPos j = (d,p) := by decide +kernel

def sw : Pos := (8,0)

def mask (k : Pos) (b : Bool) : ℕ :=
  if b then
    match idx k with
    | 21 => 157292658
    | 24 | 76 | 101 => 157423728
    | 74 => 60824688
    | _ => 0
  else
    [0,67807052,0,21531478,21662544,0,110552328,102163720,0,102163848,102163848,102163848,110187554,0,21531486,110384264,0,0,0,28507230,172491552,42485554,42485554,0,0,0,139076384,0,27826290,206128014,90343496,0,90343496,0,101623112,0,101098824,0,101098824,0,224467042,0,0,0,181426176,172497184,206657678,172497184,103195976,0,3335518,157288512,42657586,157288512,0,0,0,190847088,9103154,0,43014144,21668720,176691488,0,101623688,101623624,128228424,0,172507936,42551090,42551090,42551090,206234510,0,60824688,0,206218048,72000320,195042416,195042416,195042416,172499744,172499744,172499744,90605640,90605640,90605640,4891504,0,34252592,110380168,0,59422000,0,67823438,1238366,59775024,59774976,102147400,0,0,139109184].getD (idx k) 0

set_option synthInstance.maxSize 1024 in
theorem splitCert : ∀ a : Fin 34, ∀ q : Fin 3, ∀ b : Bool,
    let i := (a,q)
    anchor i = false → (i = sw → b = true) → (b = true → lit sw / 2 = lit i / 2) →
    ∀ d : Fin 34, ∀ h : Bool, ∃ p : Fin 3, ∀ z : Bool,
      let k := (d,p)
      (k = i → z = true) → (k = sw → z = b) →
      (anchor k = true → z = false) → (lit k / 2 ≠ lit i / 2 → z = false) →
      (ev (mask i b).testBit (lit k) != z) = h := by
  dsimp only
  decide +kernel

theorem impossible {n : ℕ} (cap : n ≤ 34) (g : Fin n → Fin 34)
    (s : Fin n → Fin 3 → ℕ) (f : ℕ → ℕ)
    (mapped : ∀ c p, image f (s c p) = lit (g c,p))
    (bound : ∀ c p, s c p / 2 < n)
    (covers : ∀ v : Fin n, ∃ c p, s c p / 2 = v.val)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : Fin n, ∀ h : Bool, ∃ p : Fin 3, ev A (s c p) = h) : False := by
  classical
  have sur : Function.Surjective g := by
    intro t
    by_contra missing
    apply bad
    refine ⟨fun x => pull (delMask t).testBit f x != false, ?_⟩
    intro c h
    obtain ⟨p,hp⟩ := deletion t (g c) (fun e => missing ⟨c,e⟩) h
    refine ⟨p, ?_⟩
    rw [pull_flip _ _ (fun _ => false), mapped]
    simpa using hp
  have lower := Fintype.card_le_of_surjective g sur
  simp only [Fintype.card_fin] at lower
  have hn := Nat.le_antisymm cap lower
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨sur, by simpa only [Fintype.card_fin] using hn⟩)
  let varAt (k : Pos) : Fin n := ⟨s (e.symm k.1) k.2 / 2, bound _ _⟩
  have same {k i : Pos} (h : varAt k = varAt i) : lit k / 2 = lit i / 2 := by
    have aux (j : Pos) : lit j / 2 = f (varAt j) / 2 := by
      have hm := mapped (e.symm j.1) j.2
      change image f _ = lit (e (e.symm j.1), j.2) at hm
      rw [e.apply_symm_apply] at hm
      change lit (j.1,j.2) / 2 = f (s (e.symm j.1) j.2 / 2) / 2
      rw [← hm, image_var]
    rw [aux k, aux i, h]
  have miss : ¬ Function.Surjective (fun j => varAt (anchorPos j)) := by
    intro h
    have hc := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨v,hv⟩ := not_forall.mp miss
  obtain ⟨c,q,hq⟩ := covers v
  let i : Pos := (e c,q)
  have hi : varAt i = v := Fin.ext (by simpa [varAt,i] using hq)
  let z (u : ℕ) : Bool := decide (u = v.val)
  have hz (k : Pos) : z (varAt k) = true ↔ varAt k = v := by simp [z,Fin.ext_iff]
  have ha (k : Pos) (hk : anchor k = true) : z (varAt k) = false := by
    obtain ⟨j,hj⟩ := anchors k.1 k.2 hk
    cases h : z (varAt k) with
    | false => rfl
    | true => exact False.elim (hv ⟨j, (congrArg varAt hj).trans ((hz k).mp h)⟩)
  have hai : anchor i = false := by
    cases h : anchor i with
    | false => rfl
    | true => have := ha i h; simp [(hz i).mpr hi] at this
  let b := z (varAt sw)
  have cert := splitCert i.1 i.2 b hai
    (fun h => (hz sw).mpr (h ▸ hi)) (fun h => same (((hz sw).mp h).trans hi.symm))
  apply bad
  refine ⟨fun x => pull (mask i b).testBit f x != z x, ?_⟩
  intro row h
  obtain ⟨p,hp⟩ := cert (e row) h
  let k : Pos := (e row,p)
  have res := hp (z (varAt k)) (fun he => (hz k).mpr ((congrArg varAt he).trans hi))
    (fun he => congrArg (fun j => z (varAt j)) he) (ha k) (by
      intro diff
      cases hval : z (varAt k) with
      | false => rfl
      | true => exact False.elim (diff (same (((hz k).mp hval).trans hi.symm))))
  refine ⟨p, ?_⟩
  rw [pull_flip, mapped]
  change (ev (mask i b).testBit (lit (e row,p)) != z (s row p / 2)) = h
  change (ev (mask i b).testBit (lit (e row,p)) != z (s (e.symm (e row)) p / 2)) = h at res
  rwa [e.symm_apply_apply] at res

end PEqualNP.Outside.L_lib_27755

open PEqualNP.Outside.L_lib_27755

theorem PEqualNP.Outside.L_lib_27755 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 34)) := by
  classical
  intro claim
  obtain ⟨cp,f,⟨hsq,hbad,_,hmap⟩,cap⟩ := claim formula rfl
  let r (c : Fin cp.length) := cp.getD c []
  have maps (c : Fin cp.length) : ∃ d : Fin 34, (r c).map (image f) = formula.getD d [] := by
    obtain ⟨d,hd,he⟩ := hmap c c.isLt
    exact ⟨⟨d,hd⟩,he⟩
  choose g hg using maps
  have three : ∀ d : Fin 34, (formula.getD d []).length = 3 := by decide +kernel
  have len (c) : (r c).length = 3 := by
    simpa only [List.length_map, three] using congrArg List.length (hg c)
  let s (c : Fin cp.length) (p : Fin 3) := (r c).getD p 0
  apply impossible cap g s f
  · intro c p
    change image f ((r c).getD p 0) = (formula.getD (g c) []).getD p 0
    rw [← hg, List.getD_eq_getElem _ _ (by simp [len]),
      List.getD_eq_getElem _ _ (by simp [len]), List.getElem_map]
  · intro c p
    exact hsq.1 c c.isLt p (show p.val < (r c).length by rw [len]; exact p.isLt)
  · intro v
    obtain ⟨c,hc,p,hp,he⟩ := hsq.2 v v.isLt
    let cc : Fin cp.length := ⟨c,hc⟩
    change p < (r cc).length at hp
    rw [len] at hp
    exact ⟨cc,⟨p,hp⟩,he⟩
  · rintro ⟨A,hA⟩
    apply hbad
    refine ⟨A, ?_⟩
    intro c hc
    let cc : Fin cp.length := ⟨c,hc⟩
    obtain ⟨p,hp⟩ := hA cc false
    obtain ⟨q,hq⟩ := hA cc true
    have lt (j : Fin 3) : j.val < (r cc).length := by rw [len]; exact j.isLt
    exact ⟨p,lt p,q,lt q,show ev A (s cc p) ≠ ev A (s cc q) by simp [hp,hq]⟩
