import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26103_aux


private def image (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  2 * (f (x / 2) / 2) + (f (x / 2) % 2 + x % 2) % 2

private def value (A : ℕ → Bool) (x : ℕ) : Bool :=
  A (x / 2) != (x % 2 == 1)

private def pull (A : ℕ → Bool) (f : ℕ → ℕ) (i : ℕ) : Bool :=
  value A (f i)

private theorem value_image (A : ℕ → Bool) (f : ℕ → ℕ) (x : ℕ) :
    value A (image f x) = value (pull A f) x := by
  let y := f (x / 2)
  have h₁ : (2 * (y / 2) + (y % 2 + x % 2) % 2) / 2 = y / 2 := by omega
  have h₂ : (2 * (y / 2) + (y % 2 + x % 2) % 2) % 2 =
      (y % 2 + x % 2) % 2 := by omega
  change (A ((2 * (y / 2) + (y % 2 + x % 2) % 2) / 2) !=
      ((2 * (y / 2) + (y % 2 + x % 2) % 2) % 2 == 1)) =
      ((A (y / 2) != (y % 2 == 1)) != (x % 2 == 1))
  rw [h₁,h₂]
  rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy | hy <;>
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
    cases h : A (y / 2) <;> simp [h,hy,hx]

private def good (A : ℕ → Bool) (xs : List ℕ) : Prop :=
  ∃ p, p < xs.length ∧ ∃ q, q < xs.length ∧ value A (xs.getD p 0) ≠ value A (xs.getD q 0)

private theorem good_preimage (A : ℕ → Bool) (f : ℕ → ℕ) (xs : List ℕ)
    (h : good A (xs.map (image f))) : good (pull A f) xs := by
  obtain ⟨p,hp,q,hq,hd⟩ := h
  simp only [List.length_map] at hp hq
  have getImage (j : ℕ) (hj : j < xs.length) :
      (xs.map (image f)).getD j 0 = image f (xs.getD j 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
  rw [getImage p hp,getImage q hq,value_image,value_image] at hd
  exact ⟨p,hp,q,hq,hd⟩

private theorem main (Cl Cp : List (List ℕ)) (f : ℕ → ℕ)
    (minimal : ∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, ∀ d : ℕ,
      d < Cl.length → d ≠ c → good A (Cl.getD d []))
    (bad : ¬∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → good A (Cp.getD c []))
    (onto : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < Cl.length ∧
      (Cp.getD c []).map (image f) = Cl.getD d []) :
    (∀ d : ℕ, d < Cl.length → ∃ c : ℕ, c < Cp.length ∧
      (Cp.getD c []).map (image f) = Cl.getD d []) ∧ Cl.length ≤ Cp.length := by
  classical
  have hits (d : ℕ) (hd : d < Cl.length) :
      ∃ c : ℕ, c < Cp.length ∧ (Cp.getD c []).map (image f) = Cl.getD d [] := by
    by_contra notHit
    obtain ⟨A,hA⟩ := minimal d hd
    apply bad
    refine ⟨pull A f,fun c hc => ?_⟩
    obtain ⟨i,hi,he⟩ := onto c hc
    have ne : i ≠ d := fun e => notHit ⟨c,hc,he.trans (congrArg (fun j => Cl.getD j []) e)⟩
    exact good_preimage A f _ (he.symm ▸ hA i hi ne)
  have unique (i j : Fin Cl.length) (e : Cl.getD i.val [] = Cl.getD j.val []) : i = j := by
    by_contra ne
    have nd : j.val ≠ i.val := fun e => ne (Fin.ext e.symm)
    obtain ⟨A,hA⟩ := minimal i.val i.isLt
    have g : good A (Cl.getD i.val []) := e.symm ▸ hA j.val j.isLt nd
    apply bad
    refine ⟨pull A f,fun c hc => ?_⟩
    obtain ⟨k,hk,he⟩ := onto c hc
    apply good_preimage A f _
    rw [he]
    by_cases E : k = i.val
    · simpa only [E] using g
    · exact hA k hk E
  choose c cs using fun i : Fin Cl.length => hits i.val i.isLt
  let pick (i : Fin Cl.length) : Fin Cp.length := ⟨c i,(cs i).1⟩
  have inj : Function.Injective pick := by
    intro i j h
    have e : c i = c j := congrArg Fin.val h
    apply unique
    rw [←(cs i).2,←(cs j).2,e]
  exact ⟨hits,by simpa using Fintype.card_le_of_injective pick inj⟩

def F : List (List ℕ) := [[0, 6, 10], [0, 7, 8], [0, 9, 10], [1, 2, 4], [2, 5, 8], [3, 4, 6], [3, 5, 10], [7, 8, 10]]
def deletionMasks : List ℕ := [0, 21, 24, 1, 5, 3, 7, 11]
def properMasks : List ℕ := [33068383056488660918359725916965058582481296432917885060808812204418706214942979892291426763404022234657778546651683132664409451458113165336761898292382944832996834962849010233489329855734237226247987966501116215712843570465950990823320106311472659130965436081661166685841396150642361577964837323040524709501137735504646549974566006029518975427670389239818842464616196362482168648704, 1832121133058832603140453610951638910899248591714896347289626822097049949344046622772394365089642730559057485560267461292981955418425070863613043272487978486223225997906273163493862937915467180286277317339449582935956401096245867931288781313451473412115522152860167009838232664170253654849245989694502600816508526074743236244239896406430793991823213869580474232694479257600, 3053535221758796367141587035804011224364420400720315161667613071029873021141568772556534082577886349829389466287097997904107183032757453829545954748392411510807681754948867736647774504281061904994016713459038494440804750419206064783157125586977311745692675911923415252900073916531338715952600940953138753480807788991921676702835382266957524955731793684396499551302503628800, 181622052116414347472587127778278174842602645118958100601548214150312650180086186558914465180936171191748201249992851858488528724194876398681959559322395127376248494422738359732675410169608997930873659637218121703522345702493784152083675753053119984429165832645064373335654756061379897863673020940688644575486790929601373332318060594956551469394777920498772819511426099586801626436608, 3280627717768544284287709633351999220559845246511134667195665873724366112489956069251226715387859588363413300616255741327484642918050471955927729765138697877850580887716419061041280541106164478921427366429193257498993207970326097322898446028765906514690423973986576892115293278941495858018576095228704746589943644009274259050466265880909096196765868966857024527223676948453230564352, 630787650416866806142907030734399149585221517674101605423827473438597620144544318964730971995248634824043927182389599395327622425653639967137422801732157529243416539326230195931581408647406809387730993214137511381386064322503733786901004046445975318567730449784209636674367362449549699103085244995996469583619572926518962725636334761593644430431358287993237843679460416247372028313600]


def len (c : ℕ) : ℕ := (F.getD c []).length
def code (c p : ℕ) : ℕ := (F.getD c []).getD p 0
def var (c p : ℕ) : ℕ := code c p/2

def shape : Prop := ∀ c : Fin 8, len c.val=3 ∧
  ∀ p : Fin 3, var c.val p.val < 6 ∧
    ∀ q : Fin 3, q ≠ p → var c.val q.val ≠ var c.val p.val

theorem shape_ok : shape := by unfold shape; decide +kernel

theorem rows_distinct : ∀ c d : Fin 8,F.getD c.val []=F.getD d.val [] → c=d := by decide +kernel

theorem vars_used : ∀ v : Fin 6,∃ c : Fin 8,∃ p : Fin 3,var c.val p.val=v.val := by
  decide +kernel

theorem F_len : F.length=8 := rfl

def packBits (a : ℕ→Bool) : ℕ→ℕ
  | 0 => 0
  | n+1 => if a n then 2^n + packBits a n else packBits a n

theorem packBits_lt (a : ℕ→Bool) (n : ℕ) : packBits a n < 2^n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits,pow_succ]
    split <;> omega

theorem packBits_apply (a : ℕ→Bool) (n i : ℕ) (hi : i<n) : (packBits a n).testBit i = a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := packBits_lt a n
    by_cases h : i=n
    · subst i
      have h0 := Nat.testBit_eq_false_of_lt hn
      cases hb : a n
      · simpa [packBits,hb] using h0
      · simp [packBits,hb,Nat.testBit_two_pow_add_eq,h0]
    · have hlt : i<n := by omega
      cases hb : a n
      · simpa [packBits,hb] using ih hlt
      · simpa [packBits,hb,Nat.testBit_two_pow_add_gt hlt (packBits a n)] using ih hlt

def bitRead (a : ℕ) : ℕ→Bool := a.testBit

def distinctPair (P : ℕ→Bool) (c : ℕ) : Bool :=
  ((P 0) != (P 1)) || ((P 0) != (P 2))

theorem distinctPair_iff (P : ℕ→Bool) (c : ℕ) (hc : c<8) :
    distinctPair P c=true ↔ ∃ p<len c,∃ q<len c,P p≠P q := by
  have hl := (shape_ok ⟨c,hc⟩).1
  rw [show len c=3 from hl]
  simp only [distinctPair,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro (h|h)
    · exact ⟨0,by decide,1,by decide,h⟩
    · exact ⟨0,by decide,2,by decide,h⟩
  · rintro ⟨p,hp,q,hq,hneq⟩
    by_contra h
    push Not at h
    interval_cases p <;> interval_cases q <;> simp_all <;> aesop

theorem F_unsat_checked : ∀ a : Fin 64,
    ∃ c : Fin 8, distinctPair (fun p => value (bitRead a.val) (code c.val p)) c.val=false := by
  decide +kernel

theorem F_bad : ¬ ∃ a : ℕ→Bool, ∀ c<F.length, good a (F.getD c []) := by
  rintro ⟨A,hA⟩
  let a : Fin 64 := ⟨packBits A 6,packBits_lt A 6⟩
  obtain ⟨c,hc⟩ := F_unsat_checked a
  obtain ⟨p,hp,q,hq,hd⟩ := hA c.val (by rw [F_len]; exact c.isLt)
  have hread (j : ℕ) (hj : j<len c.val) : value (bitRead a.val) (code c.val j) = value A (code c.val j) := by
    have hJ : j<3 := by simpa only [(shape_ok c).1] using hj
    have hv : code c.val j/2<6 := (shape_ok c).2 ⟨j,hJ⟩ |>.1
    unfold value bitRead
    rw [packBits_apply A 6 _ hv]
  have h := (distinctPair_iff (fun j => value (bitRead a.val) (code c.val j)) c.val c.isLt).mpr
    ⟨p,hp,q,hq,by rwa [hread p hp,hread q hq]⟩
  rw [hc] at h
  contradiction

theorem F_deletions_checked : ∀ (c d : Fin 8), d≠c →
    distinctPair (fun p => value (bitRead (deletionMasks.getD c.val 0)) (code d.val p)) d.val=true := by
  decide +kernel

theorem F_min : ∀ c<F.length,∃ A : ℕ→Bool,∀ d<F.length,d ≠ c → good A (F.getD d []) := by
  intro c hc
  refine ⟨bitRead (deletionMasks.getD c 0),fun d hd he => ?_⟩
  rw [F_len] at hc hd
  exact (distinctPair_iff _ _ hd).mp (F_deletions_checked ⟨c,hc⟩ ⟨d,hd⟩
    (fun h => he (congrArg Fin.val h)))

def owns (x c : ℕ) : Bool := (List.range 3).any (fun p => var c p==x)

def proper (x : ℕ) (g : ℕ→Bool) : Bool :=
  ((List.range 8).any (fun c => g c && owns x c)) &&
  ((List.range 8).any (fun c => !g c && owns x c))

def flipValue (A : ℕ→Bool) (x : ℕ) (g : ℕ→Bool) (c p : ℕ) : Bool :=
  value A (code c p) != (g c && (var c p==x))

def packedModel (x m : ℕ) : ℕ := (properMasks.getD x 0 >>> (5*m)) % 32

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
theorem no_split_checked : ∀ (x : Fin 6) (m : Fin 256), proper x.val (bitRead m.val)=true →
    ∀ c : Fin 8,
      distinctPair (flipValue (bitRead (packedModel x.val m.val)) x.val (bitRead m.val) c.val) c.val=true := by
  intro x
  fin_cases x <;> decide +kernel

theorem proper_semantic {x : ℕ} {g : ℕ→Bool}
    (h₁ : ∃ c<8, g c=true ∧ ∃ p<len c,var c p=x)
    (h₂ : ∃ c<8, g c=false ∧ ∃ p<len c,var c p=x) : proper x g=true := by
  simp only [proper,Bool.and_eq_true,List.any_eq_true,List.mem_range,owns,beq_iff_eq]
  obtain ⟨c,hc,hg,p,hp,he⟩ := h₁
  obtain ⟨d,hd,hG,q,hq,hE⟩ := h₂
  refine ⟨⟨c,hc,hg,p,?_,he⟩,⟨d,hd,by simp [hG],q,?_,hE⟩⟩
  · simpa only [(shape_ok ⟨c,hc⟩).1] using hp
  · simpa only [(shape_ok ⟨d,hd⟩).1] using hq

theorem flipped_hasModel {x : ℕ} (hx : x<6) {g : ℕ→Bool} (h : proper x g=true) :
    ∃ A : ℕ→Bool, ∀ c<8,∃ p<len c,∃ q<len c,flipValue A x g c p ≠ flipValue A x g c q := by
  let m : Fin 256 := ⟨packBits g 8,packBits_lt g 8⟩
  have hag (c : ℕ) (hc : c<8) : bitRead m.val c=g c := packBits_apply g 8 c hc
  have hp : proper x (bitRead m.val)=true := by
    simp only [proper,Bool.and_eq_true,List.any_eq_true,List.mem_range] at h ⊢
    obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h
    exact ⟨⟨p,hp,by rwa [hag p hp]⟩,⟨q,hq,by rwa [hag q hq]⟩⟩
  let A := bitRead (packedModel x m.val)
  refine ⟨A,fun c hc => ?_⟩
  have he := no_split_checked ⟨x,hx⟩ m hp ⟨c,hc⟩
  change distinctPair (flipValue A x (bitRead m.val) c) c=true at he
  obtain ⟨p,hp,q,hq,hd⟩ := (distinctPair_iff _ _ hc).mp he
  refine ⟨p,hp,q,hq,?_⟩
  simpa only [flipValue,hag c hc] using hd


def Sq (C : List (List ℕ)) : Prop :=
  (∀ c<C.length,∀ p<(C.getD c []).length,(C.getD c []).getD p 0/2<C.length) ∧
  (∀ v<C.length,∃ c<C.length,∃ p<(C.getD c []).length,(C.getD c []).getD p 0/2=v)

theorem F_shape (c : ℕ) (hc : c<F.length) :
    (len c=2 ∨ len c=3) ∧
      ∀ p<len c,var c p<6 ∧ ∀ q<p,var c q≠var c p := by
  rw [F_len] at hc
  let d : Fin 8 := ⟨c,hc⟩
  have h := shape_ok d
  have hlen : len c=3 := h.1
  refine ⟨Or.inr hlen,fun p hp => ?_⟩
  have hp' : p<3 := by rwa [hlen] at hp
  obtain ⟨hb,hd⟩ := h.2 ⟨p,hp'⟩
  refine ⟨hb,fun q hq => ?_⟩
  exact hd ⟨q,by omega⟩ (fun e => by have := congrArg Fin.val e; change q=p at this; omega)

theorem F_uses : ∀ v<6,∃ c<F.length,∃ p<len c,var c p=v := by
  intro v hv
  obtain ⟨c,p,h⟩ := vars_used ⟨v,hv⟩
  exact ⟨c.val,by rw [F_len]; exact c.isLt,p.val,by rw [(shape_ok c).1]; exact p.isLt,h⟩

theorem read_not_low (C : List ℕ) (p : ℕ) (h : p<C.length) (f : ℕ→ℕ) :
    (C.map (image f)).getD p 0 = image f (C.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getD_eq_getElem _ _ h]

theorem image_var (f : ℕ→ℕ) (l : ℕ) : image f l/2=f (l/2)/2 := by
  unfold image
  omega

theorem read_flip (A : ℕ→Bool) (f : ℕ→ℕ) (u l : ℕ) :
    value (fun v => pull A f v != (v==u)) l =
      (value A (image f l) != (l/2==u)) := by
  rw [value_image]
  exact (show ∀ a b c : Bool, ((a != b) != c)=((a != c) != b) by decide) _ _ _

theorem no_fold (C : List (List ℕ)) (f : ℕ→ℕ) (hSz : C.length≤F.length)
    (hSq : Sq C)
    (hBad : ¬∃ A : ℕ→Bool,∀ c<C.length,good A (C.getD c []))
    (hMaps : ∀ c<C.length,∃ d<F.length,(C.getD c []).map (image f)=F.getD d []) :
    False := by
  classical
  obtain ⟨hits,hLower⟩ := main F C f F_min hBad hMaps
  have hSize : C.length=8 := by rw [F_len] at hLower hSz; omega
  let L := fun c : Fin C.length => C.getD c.val []
  choose dest hDest using fun c : Fin C.length => hMaps c.val c.isLt
  let dst (c : Fin C.length) : Fin 8 := ⟨dest c,by rw [←F_len]; exact (hDest c).1⟩
  have hMaps' (c : Fin C.length) : (L c).map (image f)=F.getD (dst c).val [] := (hDest c).2
  have dst_surj : Function.Surjective dst := by
    intro d
    obtain ⟨c,hc,he⟩ := hits d.val (by rw [F_len]; exact d.isLt)
    refine ⟨⟨c,hc⟩,rows_distinct _ _ ?_⟩
    exact (hMaps' ⟨c,hc⟩).symm.trans he
  have dst_inj : Function.Injective dst :=
    ((Fintype.bijective_iff_surjective_and_card dst).mpr ⟨dst_surj,by simp [hSize]⟩).1
  have get_map (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      image f ((L c).getD p 0)=code (dst c).val p := by
    have he := read_not_low (L c) p hp f
    rw [hMaps' c] at he
    exact he.symm
  have lengths (c : Fin C.length) : (L c).length=len (dst c).val := by
    simpa only [List.length_map,len] using congrArg List.length (hMaps' c)
  have get_var (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      f ((L c).getD p 0/2)/2=var (dst c).val p := by
    have h := congrArg (fun j : ℕ => j/2) (get_map c p hp)
    rwa [image_var] at h
  have var_bound (v : Fin C.length) : f v.val/2<6 := by
    obtain ⟨c,hc,p,hp,he⟩ := hSq.2 v.val v.isLt
    have hx := get_var ⟨c,hc⟩ p hp
    have he' : (L ⟨c,hc⟩).getD p 0/2=v.val := he
    rw [he'] at hx
    rw [hx]
    exact ((F_shape _ (by rw [F_len]; exact (dst ⟨c,hc⟩).isLt)).2 p (by
      rw [←lengths ⟨c,hc⟩]; exact hp)).1
  let vp (v : Fin C.length) : Fin 6 := ⟨f v.val/2,var_bound v⟩
  have notInj : ¬Function.Injective vp := by
    intro h
    have hc := Fintype.card_le_of_injective vp h
    simpa [hSize] using hc
  obtain ⟨u,v,huv,hne⟩ := Function.not_injective_iff.mp notInj
  let x := (vp u).val
  have hvx : f v.val/2=x := congrArg Fin.val huv.symm
  let mark (d : ℕ) : Bool := decide (∃ c : Fin C.length, (dst c).val=d ∧
    ∃ p<(L c).length,(L c).getD p 0/2=u.val)
  obtain ⟨a,ha,ip,hip,hiu⟩ := hSq.2 u.val u.isLt
  obtain ⟨b,hb,iq,hiq,hiv⟩ := hSq.2 v.val v.isLt
  let ia : Fin C.length := ⟨a,ha⟩
  let ib : Fin C.length := ⟨b,hb⟩
  have hasLeft (c : Fin C.length) (p : ℕ) (hp : p<(L c).length)
      (he : (L c).getD p 0/2=u.val) : mark (dst c).val=true :=
    decide_eq_true ⟨c,rfl,p,hp,he⟩
  have same_row_unique (c : Fin C.length) (p q : ℕ) (hp : p<(L c).length) (hq : q<(L c).length)
      (he : var (dst c).val p=var (dst c).val q) : p=q := by
    have hh := shape_ok (dst c)
    have hp' : p<3 := by rwa [lengths c,hh.1] at hp
    have hq' : q<3 := by rwa [lengths c,hh.1] at hq
    by_contra hne
    exact (hh.2 ⟨q,hq'⟩).2 ⟨p,hp'⟩ (fun h => hne (congrArg Fin.val h)) he
  have hasRight (c : Fin C.length) (p : ℕ) (hp : p<(L c).length)
      (he : (L c).getD p 0/2=v.val) : mark (dst c).val=false := by
    apply decide_eq_false
    rintro ⟨d,hd,q,hq,hQu⟩
    have hc : d=c := dst_inj (Fin.ext hd)
    subst d
    have h := get_var c p hp
    have h' := get_var c q hq
    rw [he,hvx] at h
    rw [hQu] at h'
    change x=var (dst c).val q at h'
    have hP := same_row_unique c p q hp hq (h.symm.trans h')
    apply hne
    apply Fin.ext
    rw [←hQu,←he,hP]
  have markproper : proper x mark=true := by
    apply proper_semantic
    · refine ⟨(dst ia).val,(dst ia).isLt,hasLeft ia ip hip hiu,ip,by rwa [←lengths ia],?_⟩
      have h := get_var ia ip hip
      change (L ia).getD ip 0/2=u.val at hiu
      rw [hiu] at h
      exact h.symm
    · refine ⟨(dst ib).val,(dst ib).isLt,hasRight ib iq hiq hiv,iq,by rwa [←lengths ib],?_⟩
      have h := get_var ib iq hiq
      change (L ib).getD iq 0/2=v.val at hiv
      rw [hiv,hvx] at h
      exact h.symm
  obtain ⟨A,hA⟩ := flipped_hasModel (vp u).isLt markproper
  let B (w : ℕ) := pull A f w != (w==u.val)
  have flip_bit (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      ((L c).getD p 0/2==u.val) = (mark (dst c).val && (var (dst c).val p==x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Bool.and_eq_true]
    constructor
    · intro he
      have h := get_var c p hp
      rw [he] at h
      exact ⟨hasLeft c p hp he,h.symm⟩
    · rintro ⟨hm,hx⟩
      change decide _ = true at hm
      obtain ⟨d,hd,q,hq,hQu⟩ := of_decide_eq_true hm
      have hc : d=c := dst_inj (Fin.ext hd)
      subst d
      have hx' := get_var c q hq
      rw [hQu] at hx'
      have h := same_row_unique c p q hp hq (hx.trans hx')
      rwa [h]
  have equalValues (c : Fin C.length) (p : ℕ) (hp : p<(L c).length) :
      value B ((L c).getD p 0) = flipValue A x mark (dst c).val p := by
    unfold B flipValue
    rw [read_flip,get_map c p hp,flip_bit c p hp]
  apply hBad
  refine ⟨B,fun c hc => ?_⟩
  let j : Fin C.length := ⟨c,hc⟩
  obtain ⟨p,hp,q,hq,he⟩ := hA (dst j).val (dst j).isLt
  rw [←lengths j] at hp hq
  exact ⟨p,hp,q,hq,by rwa [equalValues j p hp,equalValues j q hq]⟩


end PEqualNP.Outside.L_lib_26103_aux


theorem PEqualNP.Outside.L_lib_26103 :
    ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  n ≤ 6 →
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
  bad Cl → minl Cl → Cl.length = n + 2 →
  ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) := by
  open PEqualNP.Outside.L_lib_26103_aux in
  intro H
  have h := H F 6
  dsimp only at h
  obtain ⟨Cp,g,⟨hLen,hCut⟩,hSq,hBad⟩ := h (by decide) F_shape F_uses F_bad F_min rfl
  let f (v : ℕ) := 2*g v
  have e (l : ℕ) : image f l = 2 * g (l/2) + l%2 := by
    unfold image f
    omega
  apply no_fold Cp f hLen.le hSq hBad
  intro c hc
  refine ⟨c, hLen ▸ hc,?_⟩
  have ef : image f = fun l => 2 * g (l/2) + l%2 := funext e
  rw [ef]
  exact hCut c hc
