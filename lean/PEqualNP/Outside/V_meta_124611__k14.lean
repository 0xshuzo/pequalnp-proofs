import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124611__k14_aux
alias AA := Bool.and_eq_true
alias AB := Bool.and_eq_true_iff
alias AC := Bool.and_false
alias AD := Bool.and_self
alias AE := Bool.eq_false_iff
alias AF := Bool.false_eq_true
alias AG := Bool.not_eq_true'
alias AH := Bool.not_false
alias AI := Bool.not_true
alias AJ := Bool.or_eq_true
alias AK := Bool.or_eq_true_iff
alias AL := Finset.card_insert_le
alias AM := Finset.card_insert_of_notMem
alias AN := Finset.card_pair
alias AO := Finset.card_singleton
alias AP := Finset.card_union_le
alias AQ := Finset.disjoint_left
alias AR := Finset.disjoint_right
alias AS := Finset.erase_subset
alias AT := Finset.filter_insert
alias AU := Finset.image_insert
alias AV := Finset.insert_comm
alias AW := Finset.insert_eq_of_mem
alias AX := Finset.insert_subset
alias AY := Finset.insert_subset_insert
alias AZ := Finset.mem_erase
alias Ba := Finset.mem_filter
alias Bb := Finset.mem_image_of_mem
alias Bc := Finset.mem_insert
alias Bd := Finset.mem_insert_of_mem
alias Be := Finset.mem_insert_self
alias Bf := Finset.mem_singleton
alias Bg := Finset.mem_singleton_self
alias Bh := Finset.mem_union
alias Bi := Finset.mem_union_left
alias Bj := Finset.mem_union_right
alias Bk := Finset.pair_comm
alias Bl := Finset.singleton_subset_iff
alias Bm := Finset.subset_insert
alias Bn := Finset.subset_union_right
alias Bo := Finset.union_subset_union_right
alias Bp := List.all_eq_true
alias Bq := List.any_eq_true
alias Br := List.append_assoc
alias Bs := List.append_of_mem
alias Bt := List.contains_iff_mem
alias Bu := List.eq_nil_of_length_eq_zero
alias Bv := List.filter_sublist
alias Bw := List.getD_cons_succ
alias Bx := List.getD_cons_zero
alias By := List.getD_eq_getElem
alias Bz := List.getElem_mem
alias BA := List.length_map
alias BB := List.map_map
alias BC := List.mem_append
alias BD := List.mem_cons_of_mem
alias BF := List.mem_filter
alias BG := List.mem_flatMap
alias BH := List.mem_map
alias BI := List.mem_sublists
alias BJ := List.mem_toFinset
alias BK := List.nodup_cons
alias BL := List.toFinset_card_of_nodup
alias BM := Nat.add_comm
alias BN := Nat.and_assoc
alias BO := Nat.and_comm
alias BP := Nat.and_self
alias BQ := Nat.beq_eq
alias BR := Nat.ble_eq
alias BS := Nat.div_lt_of_lt_mul
alias BT := Nat.eq_of_testBit_eq
alias BU := Nat.le_of_not_lt
alias BV := Nat.le_succ_of_le
alias BW := Nat.lt_of_succ_lt_succ
alias BX := Nat.mul_comm
alias BY := Nat.or_assoc
alias BZ := Nat.or_comm
alias Ca := Nat.or_zero
alias Cb := Nat.pow_succ
alias Cc := Nat.succ_le_succ
alias Cd := Nat.succ_lt_succ
alias Ce := Nat.testBit_div_two_pow
alias Cf := Nat.testBit_land
alias Cg := Nat.testBit_lor
alias Ch := Nat.testBit_mod_two_pow
alias Ci := Nat.testBit_two_pow
alias Cj := Nat.testBit_two_pow_sub_one
alias Ck := Nat.testBit_xor
alias Cl := Nat.xor_assoc
alias Cm := Nat.xor_self
alias Cn := Nat.zero_lt_succ
abbrev Co:=List (ℕ × ℕ)
abbrev Cp:=List (Nat × Nat)
abbrev Cq:=List ℕ
abbrev Cr:=List Nat
abbrev Cs:=Finset ℕ
abbrev Ct:=Finset Nat
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α → α → Finset α) (uop:α → Finset α) (goal:α)
def build:ℕ → ℕ → Finset α → Prop
 | 0,_,av => goal ∈ av
 | k+1,nu,av => build k nu av ∨
     (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ ∃ z ∈ bop a b,build k nu (insert z av)) ∨
     (∃ nu',nu = nu'+1 ∧ ∃ a ∈ av,∃ z ∈ uop a,build k nu' (insert z av))
def reachAv:ℕ → ℕ → Finset α → Finset α → Prop
 | 0,0,av0,av => av ⊆ av0
 | 0,_+1,_,_ => False
 | u+1,nu,av0,av => reachAv u nu av0 av ∨
     (∃ a ∈ av0,∃ b ∈ av0,a ≠ b ∧ ∃ z ∈ bop a b,reachAv u nu (insert z av0) av) ∨
     (∃ nu',nu = nu'+1 ∧ ∃ a ∈ av0,∃ z ∈ uop a,reachAv u nu' (insert z av0) av)
def Au (isU:Bool) (A:Finset α) (z:α):Prop:=
 if isU then (∃ a,A = {a} ∧ z ∈ uop a) else (∃ a b,a ≠ b ∧ A = {a,b} ∧ z ∈ bop a b)
def liveStep (s:Finset α) (isU:Bool) (z:α) (s':Finset α):Prop:=
 ∃ A Af:Finset α,Au bop uop isU A z ∧ z ∉ s ∧ s = A ∪ Af ∧ s' = insert z Af
def liveTrace:ℕ → List α → Finset α → Prop
 | _,[],s => s = {goal}
 | nu,z::zs,s => ∃ s' isU,liveStep bop uop s isU z s' ∧
     if isU then (∃ nu',nu = nu'+1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'
variable {bop uop goal}
lemma build_mono {k n nu:ℕ} {av:Finset α} (h:build bop uop goal k nu av) (An:k ≤ n) :
   build bop uop goal n nu av:=by
 induction An with
 | refl => exact h
 | step _ ih => exact Or.inl ih
lemma build_mono_u {k nu mu:ℕ} {av:Finset α} (h:build bop uop goal k nu av) (An:nu ≤ mu) :
   build bop uop goal k mu av:=by
 induction k generalizing nu mu av with
 | zero => exact h
 | succ k ih =>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨nu',rfl,a,ha,z,hz,tail⟩
   · exact Or.inl (ih skip An)
   · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail An⟩)
   · obtain ⟨mu',rfl⟩:∃ mu',mu = mu'+1:=⟨mu - 1,by omega⟩
     exact Or.inr (Or.inr ⟨mu',rfl,a,ha,z,hz,ih tail (by omega)⟩)
lemma build_subset {k nu:ℕ} {av1 av2:Finset α} (h:build bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
   build bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero => exact hsub h
 | succ k ih =>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨nu',hnu,a,ha,z,hz,tail⟩
   · exact Or.inl (ih skip hsub)
   · exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (AY z hsub)⟩)
   · exact Or.inr (Or.inr ⟨nu',hnu,a,hsub ha,z,hz,ih tail (AY z hsub)⟩)
lemma reachAv_subset_right {u nu:ℕ} {av0 av1 av2:Finset α}
   (h:reachAv bop uop u nu av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u nu av0 av2:=by
 induction u generalizing nu av0 with
 | zero =>
   cases nu with
   | zero => exact hsub.trans h
   | succ _ => exact False.elim h
 | succ u ih =>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨nu',hnu,a,ha,z,hz,tail⟩
   · exact Or.inl (ih skip)
   · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
   · exact Or.inr (Or.inr ⟨nu',hnu,a,ha,z,hz,ih tail⟩)
lemma reachAv_build {u nu_u m nu_m:ℕ} {av0 av:Finset α}
   (hr:reachAv bop uop u nu_u av0 av) (hb:build bop uop goal m nu_m av) :
   build bop uop goal (u+m) (nu_u+nu_m) av0:=by
 induction u generalizing nu_u av0 with
 | zero =>
   cases nu_u with
   | zero => simpa using build_subset hb hr
   | succ _ => exact False.elim hr
 | succ u ih =>
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨nu',rfl,a,ha,z,hz,tail⟩
   · exact Or.inl (ih skip)
   · exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
   · rw [Nat.succ_add]
     exact Or.inr (Or.inr ⟨nu'+nu_m,rfl,a,ha,z,hz,ih tail⟩)
lemma reachAv_snoc_noop {u nu:ℕ} {av0 av:Finset α} (h:reachAv bop uop u nu av0 av) :
   reachAv bop uop (u+1) nu av0 av:=Or.inl h
lemma reachAv_snoc_bop {u nu:ℕ} {av0 av:Finset α} (h:reachAv bop uop u nu av0 av)
   {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a ≠ b) (hz:z ∈ bop a b) :
   reachAv bop uop (u+1) nu av0 (insert z av):=by
 induction u generalizing nu av0 with
 | zero =>
   cases nu with
   | zero => exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,AY z h⟩)
   | succ _ => exact False.elim h
 | succ u ih =>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨nu',hnu,x,hx,w,hw,tail⟩
   · exact Or.inl (ih skip)
   · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · exact Or.inr (Or.inr ⟨nu',hnu,x,hx,w,hw,ih tail⟩)
lemma reachAv_snoc_uop {u nu:ℕ} {av0 av:Finset α} (h:reachAv bop uop u nu av0 av)
   {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
   reachAv bop uop (u+1) (nu+1) av0 (insert z av):=by
 induction u generalizing nu av0 with
 | zero =>
   cases nu with
   | zero => exact Or.inr (Or.inr ⟨0,rfl,a,h ha,z,hz,AY z h⟩)
   | succ _ => exact False.elim h
 | succ u ih =>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨nu',rfl,x,hx,w,hw,tail⟩
   · exact Or.inl (ih skip)
   · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · exact Or.inr (Or.inr ⟨nu'+1,rfl,x,hx,w,hw,ih tail⟩)
lemma liveStep_reachAv {u nu:ℕ} {av0 s s':Finset α} {isU:Bool} {z:α}
   (hr:reachAv bop uop u nu av0 s) (hs:liveStep bop uop s isU z s') :
   reachAv bop uop (u+1) (nu+if isU then 1 else 0) av0 s':=by
 rcases hs with ⟨A,Af,hok,_,hseq,rfl⟩
 have hsub:Af ⊆ s:=hseq ▸ Bn
 cases isU
 · simp only [Au,AF,↓reduceIte] at hok
   rcases hok with ⟨a,b,hab,rfl,hz⟩
   have ha:a ∈ s:=hseq ▸ Bi _ (by simp)
   have hb:b ∈ s:=hseq ▸ Bi _ (by simp)
   simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (AY z hsub)
 · simp only [Au,↓reduceIte] at hok
   rcases hok with ⟨a,rfl,hz⟩
   have ha:a ∈ s:=hseq ▸ Bi _ (by simp)
   simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (AY z hsub)
lemma liveTrace_mono_u {nu mu:ℕ} {zs:List α} {s:Finset α}
   (h:liveTrace bop uop goal nu zs s) (An:nu ≤ mu) :
   liveTrace bop uop goal mu zs s:=by
 induction zs generalizing nu mu s with
 | nil => exact h
 | cons z zs ih =>
   rcases h with ⟨s',isU,hst,htl⟩
   cases isU
   · exact ⟨s',false,hst,ih htl An⟩
   · rcases htl with ⟨nu',rfl,htl'⟩
     obtain ⟨mu',rfl⟩:∃ mu',mu = mu'+1:=⟨mu - 1,by omega⟩
     exact ⟨s',true,hst,⟨mu',rfl,ih htl' (by omega)⟩⟩
lemma compress_trace {k nu:ℕ} {av:Finset α} (h:build bop uop goal k nu av) :
   ∃ zs:List α,zs.length ≤ k ∧ ∃ s ⊆ av,liveTrace bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero => exact ⟨[],Nat.le_refl 0,{goal},Bl.mpr h,rfl⟩
 | succ k ih =>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨nu',rfl,a,ha,z,hz,tail⟩
   · obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
     exact ⟨zs,BV hlen,s,hs,htr⟩
   · obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
     by_cases sub:t ⊆ av
     · exact ⟨zs,BV hlen,t,sub,htr⟩
     · have hzmem:z ∈ t:=by
         by_contra hn; apply sub; intro u hu
         rcases Bc.mp (ht hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z ∉ av:=fun hh => sub ((AW hh) ▸ ht)
       let Af:=t.erase z
       have hrest:Af ⊆ av:=by
         intro u hu; have hu':=AZ.mp hu
         exact (Bc.mp (ht hu'.2)).resolve_left hu'.1
       let s:Finset α:=({a,b}:Finset α) ∪ Af
       have hs:s ⊆ av:=Finset.union_subset (AX ha (Bl.mpr hb)) hrest
       refine ⟨z::zs,Cc hlen,s,hs,insert z Af,false,
         ⟨{a,b},Af,⟨a,b,hab,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [Af,Finset.insert_erase hzmem] using htr
   · obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
     by_cases sub:t ⊆ av
     · exact ⟨zs,BV hlen,t,sub,liveTrace_mono_u htr (Nat.le_succ nu')⟩
     · have hzmem:z ∈ t:=by
         by_contra hn; apply sub; intro u hu
         rcases Bc.mp (ht hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z ∉ av:=fun hh => sub ((AW hh) ▸ ht)
       let Af:=t.erase z
       have hrest:Af ⊆ av:=by
         intro u hu; have hu':=AZ.mp hu
         exact (Bc.mp (ht hu'.2)).resolve_left hu'.1
       let s:Finset α:={a} ∪ Af
       have hs:s ⊆ av:=Finset.union_subset (Bl.mpr ha) hrest
       refine ⟨z::zs,Cc hlen,s,hs,insert z Af,true,
         ⟨{a},Af,⟨a,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,nu',rfl,?_⟩
       simpa [Af,Finset.insert_erase hzmem] using htr
lemma liveTrace_to_build {nu:ℕ} {zs:List α} {s:Finset α} (h:liveTrace bop uop goal nu zs s) :
   build bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil => change s = {goal} at h; rw [h]; exact Bg goal
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,_,hseq,rfl⟩,htl⟩
   have hsub:insert z Af ⊆ insert z s:=AY z (hseq ▸ Bn)
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,hab,rfl,hz⟩
     exact Or.inr (Or.inl ⟨a,hseq ▸ Bi _ (by simp),
       b,hseq ▸ Bi _ (by simp),hab,z,hz,build_subset (ih htl) hsub⟩)
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,hz⟩
     rcases htl with ⟨nu',rfl,htl'⟩
     exact Or.inr (Or.inr ⟨nu',rfl,a,hseq ▸ Bi _ (by simp),z,hz,build_subset (ih htl') hsub⟩)
lemma liveTrace_card {nu:ℕ} {zs:List α} {s:Finset α} (h:liveTrace bop uop goal nu zs s) :
   s.card ≤ zs.length+1:=by
 induction zs generalizing nu s with
 | nil => change s = {goal} at h; simp [h]
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,hout,rfl,rfl⟩,htl⟩
   have hzr:z ∉ Af:=fun hm => hout (Bj _ hm)
   have ht:(insert z Af).card ≤ zs.length+1:=by
     cases isU
     · exact ih htl
     · rcases htl with ⟨nu',_,htl'⟩; exact ih htl'
   rw [AM hzr] at ht
   have hu:=AP A Af
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,_,rfl,_⟩
     have h1:=AL a {b}; simp only [AO] at h1
     simp only [List.length_cons]; omega
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,_⟩
     simp only [AO,List.length_cons] at hu ⊢; omega
lemma liveTrace_separates (D:α → Prop) (hd:D goal)
   (hbop:∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
   (huop:∀ a,∀ z ∈ uop a,D z → D a)
   {nu:ℕ} {zs:List α} {s:Finset α} (h:liveTrace bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,_,rfl,rfl⟩,htl⟩
   obtain ⟨w,hw,hD⟩:∃ w ∈ insert z Af,D w:=by
     cases isU
     · exact ih htl
     · rcases htl with ⟨_,_,htl'⟩; exact ih htl'
   rcases Bc.mp hw with rfl | hw
   · cases isU
     · simp only [Au,AF,↓reduceIte] at hok
       rcases hok with ⟨a,b,_,rfl,hz⟩
       rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,Bi _ (by simp),ha⟩
       · exact ⟨b,Bi _ (by simp),hb⟩
     · simp only [Au,↓reduceIte] at hok
       rcases hok with ⟨a,rfl,hz⟩
       exact ⟨a,Bi _ (by simp),huop a w hz hD⟩
   · exact ⟨w,Bj _ hw,hD⟩
lemma liveTrace_zero_separates (D:α → Prop) (hd:D goal)
   (hbop:∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
   {zs:List α} {s:Finset α} (h:liveTrace bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,_,rfl,rfl⟩,htl⟩
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases Bc.mp hw with rfl | hw
     · rcases hok with ⟨a,b,_,rfl,hz⟩
       rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,Bi _ (by simp),ha⟩
       · exact ⟨b,Bi _ (by simp),hb⟩
     · exact ⟨w,Bj _ hw,hD⟩
   · rcases htl with ⟨_,h0,_⟩; simp at h0
lemma liveTrace_tight (D:α → Prop) (hd:D goal)
   (hbop:∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
   {nu:ℕ} {zs:List α} {s:Finset α} (h:liveTrace bop uop goal nu zs s) (hc:s.card = zs.length+1) :
   ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,hout,rfl,rfl⟩,htl⟩
   have hzr:z ∉ Af:=fun hm => hout (Bj _ hm)
   have hu:=AP A Af
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,_,rfl,hz⟩
     have ht:=liveTrace_card htl; rw [AM hzr] at ht
     have h1:=AL a {b}; simp only [AO] at h1
     have hcard':(insert z Af).card = zs.length+1:=by
       rw [AM hzr]; simp only [List.length_cons] at hc; omega
     obtain ⟨w,hw,hD⟩:=ih htl hcard'
     rcases Bc.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,Bi _ (by simp),ha⟩
       · exact ⟨b,Bi _ (by simp),hb⟩
     · exact ⟨w,Bj _ hw,hD⟩
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,_⟩
     rcases htl with ⟨_,_,htl'⟩
     have ht:=liveTrace_card htl'; rw [AM hzr] at ht
     simp only [AO,List.length_cons] at hu hc; omega
end Live
section Por
variable (bop:ℕ → ℕ → Cs) (uop:ℕ → Cs) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Cs) (isU:Bool) (z:ℕ) (s':Cs):Prop:=
 ∃ A Af:Cs,Au bop uop isU A z ∧ (ls=0 ∨ ls ∈ A ∨ ls < z) ∧
   z ∉ s ∧ s = A ∪ Af ∧ s' = insert z Af
def livePor:ℕ → ℕ → Cq → Cs → Prop
 | _,_,[],s => s = {goal}
 | nu,ls,z::zs,s => ∃ s' isU,liveStepPor bop uop ls s isU z s' ∧
     if isU then (∃ nu',nu = nu'+1 ∧ livePor nu' z zs s') else livePor nu z zs s'
variable {bop uop goal}
lemma livePor_to_trace {nu ls:ℕ} {zs:Cq} {s:Cs} (h:livePor bop uop goal nu ls zs s) :
   liveTrace bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil => exact h
 | cons z zs ih =>
   rcases h with ⟨s',isU,⟨A,Af,hok,_,hz,hs,hs'⟩,htl⟩
   cases isU
   · exact ⟨s',false,⟨A,Af,hok,hz,hs,hs'⟩,ih htl⟩
   · rcases htl with ⟨nu',rfl,htl'⟩
     exact ⟨s',true,⟨A,Af,hok,hz,hs,hs'⟩,nu',rfl,ih htl'⟩
lemma swap_or_shorten {s0 s1 s2:Cs} {u1 u2:Bool} {z1 z2:ℕ}
   (h1:liveStep bop uop s0 u1 z1 s1) (h2:liveStep bop uop s1 u2 z2 s2)
   (hnot:¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
   (∃ s' ⊆ s0,liveStep bop uop s' u1 z1 s2) ∨
   (z2 < z1 ∧ ∃ sm,liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1 ≠ z2:=fun he => hz2_1 (hs1 ▸ he ▸ Be _ _)
 have hcond:¬ (z1=0 ∨ z1 ∈ A2 ∨ z1 < z2):=fun hc =>
   hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm => hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
   have An:z2 ≤ z1:=BU (fun h => hcond (Or.inr (Or.inr h)))
   omega
 have hz1_r2:z1 ∈ r2:=by
   have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Be _ _
   exact (Bh.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2 = insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ r1:=fun hm => hz1_0 (hs0 ▸ Bj _ hm)
 have hr1_eq:r1 = A2 ∪ Q:=by
   ext x
   have Ax:x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):=by
     have:insert z1 r1 = A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
     rw [this,Finset.union_insert]
   by_cases hx:x = z1
   · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
   · simpa [Bc,hx] using Ax
 by_cases hz2_0:z2 ∈ s0
 · left
   have hz2_nr1:z2 ∉ r1:=fun hm => hz2_1 (hs1 ▸ Bd hm)
   have hz2_A1:z2 ∈ A1:=(Bh.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   · rw [hs0,hr1_eq]; exact Bo Bn
   · intro hm; exact hz1_0 (hs0 ▸ (Bo (hr1_eq ▸ Bn)) hm)
   · ext x; simp only [Bh,Bc]
     constructor
     · rintro (h | h)
       · exact Or.inl h
       · exact Or.inr (Or.inr h)
     · rintro (h | rfl | h)
       · exact Or.inl h
       · exact Or.inl hz2_A1
       · exact Or.inr h
   · rw [hs2,hr2_eq,AV]
 · right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
     ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
     ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   · rw [hs0,hr1_eq]; ext x; simp only [Bh]; tauto
   · intro hm; rcases Bc.mp hm with he | hm'
     · exact hne he
     · exact hz1_0 (hs0 ▸ (Bo (hr1_eq ▸ Bn)) hm')
   · rw [Finset.union_insert]
   · rw [hs2,hr2_eq,AV]
def listLex:Cq → Cq → Prop
 | [],[] => False
 | a::xs,b::ys => a < b ∨ (a = b ∧ listLex xs ys)
 | _,_ => False
lemma listLex_append_left (pfx:Cq) {xs ys:Cq} (h:listLex xs ys) :
   listLex (pfx ++ xs) (pfx ++ ys):=by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl,ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:Cq → Prop),
   (∃ xs,xs.length = t ∧ P xs) →
   ∃ xs,xs.length = t ∧ P xs ∧ ∀ ys,ys.length = t → P ys → ¬ listLex ys xs:=by
 intro t; induction t with
 | zero =>
   intro P ⟨xs,hlen,hP⟩
   have hx:xs = []:=Bu hlen
   subst hx
   exact ⟨[],rfl,hP,fun ys hly _ => by rw [Bu hly]; exact id⟩
 | succ t ih =>
   intro P hex
   classical
   have hex_hd:∃ a:ℕ,∃ tl:Cq,tl.length = t ∧ P (a::tl):=by
     rcases hex with ⟨xs,hlen,hP⟩
     cases xs with
     | nil => simp at hlen
     | cons a tl => exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
   let a0:=Nat.find hex_hd
   have ha0:∃ tl:Cq,tl.length = t ∧ P (a0::tl):=Nat.find_spec hex_hd
   obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl => P (a0::tl)) ha0
   refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex => ?_⟩
   cases ys with
   | nil => simp at hly
   | cons b yt =>
     rcases hlex with hlt | ⟨rfl,hlex'⟩
     · exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
     · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ → ℕ → Cs) (uop:ℕ → Cs):Cq → ℕ → Cs → ℕ → Cs → Prop
 | [],nu0,s0,nu1,s => nu1 = nu0 ∧ s = s0
 | z::zs,nu0,s0,nu2,s2 => ∃ sm isU nu1,liveStep bop uop s0 isU z sm ∧
     (if isU then nu0 = nu1+1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2
lemma traceReach_append {p q:Cq} {nu0 nu1 nu2:ℕ} {s0 s1 s2:Cs}
   (h1:traceReach bop uop p nu0 s0 nu1 s1) (h2:traceReach bop uop q nu1 s1 nu2 s2) :
   traceReach bop uop (p ++ q) nu0 s0 nu2 s2:=by
 induction p generalizing nu0 s0 with
 | nil => rcases h1 with ⟨rfl,rfl⟩; exact h2
 | cons z p ih =>
   rcases h1 with ⟨sm,isU,nu',hs,hnu,htr⟩
   exact ⟨sm,isU,nu',hs,hnu,ih htr⟩
lemma traceReach_snoc {p:Cq} {nu0 nu1 nu2:ℕ} {s0 s1 s2:Cs} {isU:Bool} {z:ℕ}
   (h1:traceReach bop uop p nu0 s0 nu1 s1) (h2:liveStep bop uop s1 isU z s2)
   (hnu:if isU then nu1 = nu2+1 else nu2 = nu1) :
   traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2:=
 traceReach_append h1 ⟨s2,isU,nu2,h2,hnu,rfl,rfl⟩
lemma traceReach_to_liveTrace {p q:Cq} {nu0 nu1:ℕ} {s0 s1:Cs}
   (h1:traceReach bop uop p nu0 s0 nu1 s1) (h2:liveTrace bop uop goal nu1 q s1) :
   liveTrace bop uop goal nu0 (p ++ q) s0:=by
 induction p generalizing nu0 s0 with
 | nil => rcases h1 with ⟨rfl,rfl⟩; exact h2
 | cons z p ih =>
   rcases h1 with ⟨sm,isU,nu',hs,hnu,htr⟩
   cases isU
   · simp only [AF,↓reduceIte] at hnu; subst hnu
     exact ⟨sm,false,hs,ih htr⟩
   · simp only [↓reduceIte] at hnu
     exact ⟨sm,true,hs,nu',hnu,ih htr⟩
lemma traceReach_reachAv {p:Cq} {nu0 nu1:ℕ} {av0 s0 s:Cs}
   (hsub:s0 ⊆ av0) (h:traceReach bop uop p nu0 s0 nu1 s) :
   ∃ nu_u:ℕ,nu_u+nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s:=by
 have h0:reachAv bop uop 0 0 av0 s0:=hsub
 have go:∀ (p:Cq) (u nu_u nua:ℕ) (s1 s2:Cs),
     reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
     ∃ nu_v:ℕ,nu_v+nu1 = nu_u+nua ∧ reachAv bop uop (u+p.length) nu_v av0 s2:=by
   intro p; induction p with
   | nil =>
     intro u nu_u nua s1 s2 hr ⟨rfl,rfl⟩
     exact ⟨nu_u,rfl,by simpa using hr⟩
   | cons z p ih =>
     intro u nu_u nua s1 s2 hr ⟨sm,isU,nub,hst,hnu,htr⟩
     have hr':=liveStep_reachAv hr hst
     obtain ⟨nu_v,heq,hres⟩:=ih (u+1) (nu_u+if isU then 1 else 0) nub sm s2 hr' htr
     refine ⟨nu_v,?_,by simpa [List.length_cons,Nat.add_assoc,BM,Nat.add_left_comm] using hres⟩
     cases isU <;> simp at hnu heq ⊢ <;> omega
 obtain ⟨nu_u,heq,hres⟩:=go p 0 0 nu0 s0 s h0 h
 exact ⟨nu_u,by omega,by simpa using hres⟩
lemma suffixFixed611 {t nu0:ℕ} {av0 s0:Cs} {full_zs:Cq} (hs0:s0 ⊆ av0)
   (hmin_len:∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal nu0 zs s)
   (hmin_lex:∀ ys,ys.length = t → (liveTrace bop uop goal nu0 ys s0) → ¬ listLex ys full_zs) :
   ∀ (sfx:Cq) (pfx:Cq) (nu:ℕ) (s:Cs),
     pfx ++ sfx = full_zs →
     full_zs.length = t →
     traceReach bop uop pfx nu0 s0 nu s →
     liveTrace bop uop goal nu sfx s →
     livePor bop uop goal nu (pfx.getLastD 0) sfx s:=by
 intro sfx; induction sfx with
 | nil => intro pfx nu s _ _ _ htr; exact htr
 | cons z2 sfx ih =>
   intro pfx nu s heq_full hlen hreach htr
   rcases htr with ⟨s_next,u2,hst2,htl⟩
   obtain ⟨nu_tl,hnu2,htr_tl⟩:∃ nu_tl:ℕ,(if u2 then nu = nu_tl+1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next:=by
     cases u2
     · exact ⟨nu,rfl,htl⟩
     · rcases htl with ⟨nu',rfl,htl'⟩; exact ⟨nu',rfl,htl'⟩
   have hpor2:liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next:=by
     cases hpeq:pfx.reverse with
     | nil =>
       have hp:pfx = []:=List.reverse_eq_nil_iff.mp hpeq
       subst hp
       rcases hst2 with ⟨A,Af,hok,hz,hs,hs'⟩
       exact ⟨A,Af,hok,Or.inl rfl,hz,hs,hs'⟩
     | cons z1 prev_rev =>
       have hp:pfx = prev_rev.reverse ++ [z1]:=by
         have:=congrArg List.reverse hpeq; simpa using this
       have hlast:pfx.getLastD 0 = z1:=by rw [hp]; simp
       rw [hlast]
       by_contra hnot
       have hsplit:∃ nu_p s_prev u1,traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
           liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu+1 else nu = nu_p):=by
         rw [hp] at hreach
         have go:∀ L (nu_cur:ℕ) (s_cur:Cs),
             traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
             ∃ nu_p s_prev u1,traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
               liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu+1 else nu = nu_p):=by
           intro L; induction L with
           | nil =>
             intro nu_cur s_cur hr
             simp only [List.nil_append] at hr
             rcases hr with ⟨sm,u1,nu1,hs1,hnu1,hsm⟩
             rcases hsm with ⟨rfl,rfl⟩
             exact ⟨nu_cur,s_cur,u1,⟨rfl,rfl⟩,hs1,by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
           | cons u us ihp =>
             intro nu_cur s_cur hr
             rcases hr with ⟨sm,uu,nuu,hsu,hnuu,htr_u⟩
             obtain ⟨nu_p,s_prev,u1,htr_p,hst1,hnu1⟩:=ihp nuu sm htr_u
             exact ⟨nu_p,s_prev,u1,⟨sm,uu,nuu,hsu,hnuu,htr_p⟩,hst1,hnu1⟩
         exact go prev_rev.reverse nu0 s0 hreach
       obtain ⟨nu_p,s_prev,u1,hr_prev,hst1,hnu1⟩:=hsplit
       rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
       · obtain ⟨nu_u,hnu_u,hr_av0⟩:=traceReach_reachAv hs0 hr_prev
         have hr_av:=reachAv_subset_right hr_av0 hs'sub
         have htr_short:liveTrace bop uop goal nu_p (z1::sfx) s':=by
           cases u1
           · rw [← hnu1]; refine ⟨s_next,false,hst_short,liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
           · refine ⟨s_next,true,hst_short,nu,hnu1,liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
         have hb_tl:build bop uop goal (1+sfx.length) nu_p s':=by
           simpa [BM] using liveTrace_to_build htr_short
         have hb_all:build bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu0 av0:=by
           simpa [hnu_u] using reachAv_build hr_av hb_tl
         obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=compress_trace hb_all
         have hlt_t:zs'.length < t:=by
           rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
         exact hmin_len zs' hlt_t s_w hs_w htr_w
       · let ys:=prev_rev.reverse ++ (z2::z1::sfx)
         have hnu_swap:∃ nu_m,(if u2 then nu_p = nu_m+1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl+1 else nu_tl = nu_m):=by
           cases u1 <;> cases u2 <;> simp only [AF,↓reduceIte] at hnu1 hnu2 ⊢
           · exact ⟨nu_p,rfl,by omega⟩
           · exact ⟨nu_tl,by omega,rfl⟩
           · exact ⟨nu_p,rfl,by omega⟩
           · exact ⟨nu_tl+1,by omega,rfl⟩
         obtain ⟨nu_m,hnu_a,hnu_b⟩:=hnu_swap
         have htr_sub:liveTrace bop uop goal nu_p (z2::z1::sfx) s_prev:=by
           cases u2 <;> cases u1 <;> simp only [AF,↓reduceIte] at hnu_a hnu_b ⊢
           · exact ⟨sm,false,hst_a,s_next,false,hst_b,hnu_a ▸ hnu_b ▸ htr_tl⟩
           · exact ⟨sm,false,hst_a,s_next,true,hst_b,nu_tl,hnu_a ▸ hnu_b,htr_tl⟩
           · exact ⟨sm,true,hst_a,nu_m,hnu_a,s_next,false,hst_b,hnu_b ▸ htr_tl⟩
           · exact ⟨sm,true,hst_a,nu_m,hnu_a,s_next,true,hst_b,nu_tl,hnu_b,htr_tl⟩
         have htr_ys:liveTrace bop uop goal nu0 ys s0:=
           traceReach_to_liveTrace hr_prev htr_sub
         have hlen_ys:ys.length = t:=by
           rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
         have hlex:listLex ys full_zs:=by
           have heq:full_zs = prev_rev.reverse ++ (z1::z2::sfx):=by rw [← heq_full,hp]; simp
           rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
         exact hmin_lex ys hlen_ys htr_ys hlex
   have hreach':traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next:=
     traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
   have heq':(pfx ++ [z2]) ++ sfx = full_zs:=by simpa [Br] using heq_full
   have hlast':(pfx ++ [z2]).getLastD 0 = z2:=by simp
   have htl_por:=ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
   rw [hlast'] at htl_por
   cases u2
   · simp only [AF,↓reduceIte] at hnu2; subst hnu2
     exact ⟨s_next,false,hpor2,htl_por⟩
   · simp only [↓reduceIte] at hnu2
     exact ⟨s_next,true,hpor2,nu_tl,hnu2,htl_por⟩
lemma exists_min_por {k nu:ℕ} {av0:Cs} (h:build bop uop goal k nu av0) :
   ∃ zs:Cq,zs.length ≤ k ∧ ∃ s ⊆ av0,livePor bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=compress_trace h
 have hex:∃ t:ℕ,∃ zs:Cq,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal nu zs s:=
   ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:Cq,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal nu zs s:=by
   intro zs hlt s hs htr
   exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩:=
   exists_lex_min t (fun xs => ∃ s ⊆ av0,liveTrace bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have Am:=suffixFixed611 hs hmin_len (fun ys hlen tr => hlex_min ys hlen ⟨s,hs,tr⟩) zs [] nu s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using Am
end Por
section Lists
lemma ball_nil {α:Type} {P:α → Prop}:∀ x ∈ ([]:List α),P x:=fun _ h => nomatch h
lemma ball_cons {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
   ∀ x ∈ a::l,P x:=fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
lemma singleton_list_map {α:Type} {f:α → ℕ} {goal:ℕ} {ws:List α}
   (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset = {goal}) :
   ∃ a,ws = [a] ∧ f a = goal:=by
 have hc:=BL hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
   cases ws with
   | nil => exact ⟨w,rfl,by simpa using hs⟩
   | cons => simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a ≠ b) :
   ∃ l0 l1 post,ws = l0 ++ (a::(l1 ++ (b::post))) ∨ ws = l0 ++ (b::(l1 ++ (a::post))):=by
 induction ws with
 | nil => simp at ha
 | cons x xs ih =>
   simp only [List.mem_cons] at ha hb
   rcases ha with rfl | ha'
   · rcases hb with rfl | hb'
     · exact absurd rfl hab
     · obtain ⟨l1,post,rfl⟩:=Bs hb'
       exact ⟨[],l1,post,Or.inl rfl⟩
   · rcases hb with rfl | hb'
     · obtain ⟨l1,post,rfl⟩:=Bs ha'
       exact ⟨[],l1,post,Or.inr rfl⟩
     · obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
       · exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
       · exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b:ℕ):Nat.land a b = a &&& b:=rfl
lemma lor_eq (a b:ℕ):Nat.lor a b = a ||| b:=rfl
lemma xor_eq (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
lemma brec {α:Type} (f t:α) (c:Bool) :
   (Bool.rec (motive:=fun _ => α) f t c) = if c=true then t else f:=by
 cases c <;> rfl
def laneVal (x l:ℕ):ℕ:=(x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l:ℕ):laneVal x l = (x / 64 ^ l) % 64:=by
 unfold laneVal
 have h63:(63:ℕ)=2 ^ 6 - 1:=by decide
 have h64:(64:ℕ) ^ l=2 ^ (6 * l):=by
   have:(64:ℕ)=2 ^ 6:=by decide
   rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma laneVal_zero (x:ℕ):laneVal x 0 = x % 64:=by rw [laneVal_eq]; simp
lemma laneVal_succ (x l:ℕ):laneVal x (l+1) = laneVal (x / 64) l:=by
 rw [laneVal_eq,laneVal_eq,Nat.div_div_eq_div_mul,Cb,BX]
lemma laneVal_land (x y l:ℕ):laneVal (x &&& y) l = laneVal x l &&& laneVal y l:=by
 unfold laneVal
 apply BT; intro r
 simp only [Cf,Nat.testBit_shiftRight]
 cases x.testBit (6 * l+r) <;> cases y.testBit (6 * l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x ||| y) l = laneVal x l ||| laneVal y l:=by
 unfold laneVal
 apply BT; intro r
 simp only [Cf,Cg,Nat.testBit_shiftRight]
 cases x.testBit (6 * l+r) <;> cases y.testBit (6 * l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ),x < 64 ^ L → y < 64 ^ L →
   (∀ l < L,laneVal x l+laneVal y l < 64) →
   x+y < 64 ^ L ∧ ∀ l < L,laneVal (x+y) l = laneVal x l+laneVal y l:=by
 intro L; induction L with
 | zero =>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
 | succ L ih =>
   intro x y hx hy hsum
   have hx':x / 64 < 64 ^ L:=BS (by simpa [Cb,BX] using hx)
   have hy':y / 64 < 64 ^ L:=BS (by simpa [Cb,BX] using hy)
   have h0:x % 64+y % 64 < 64:=by simpa [laneVal_zero] using hsum 0 (Cn L)
   have htail:∀ l < L,laneVal (x / 64) l+laneVal (y / 64) l < 64:=fun l hl => by
     simpa [laneVal_succ] using hsum (l+1) (Cd hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hdiv:(x+y) / 64 = x / 64+y / 64:=by omega
   have hmod:(x+y) % 64 = x % 64+y % 64:=by omega
   refine ⟨?_,fun l hl => ?_⟩
   · have:64 ^ (L+1) = 64 * 64 ^ L:=by rw [Cb,BX]
     omega
   · cases l with
     | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
     | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (BW hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ),x < 64 ^ L → y < 64 ^ L →
   (∀ l < L,laneVal y l ≤ laneVal x l) →
   x - y < 64 ^ L ∧ ∀ l < L,laneVal (x - y) l = laneVal x l - laneVal y l:=by
 intro L; induction L with
 | zero =>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
 | succ L ih =>
   intro x y hx hy An
   have hx':x / 64 < 64 ^ L:=BS (by simpa [Cb,BX] using hx)
   have hy':y / 64 < 64 ^ L:=BS (by simpa [Cb,BX] using hy)
   have h0:y % 64 ≤ x % 64:=by simpa [laneVal_zero] using An 0 (Cn L)
   have htail:∀ l < L,laneVal (y / 64) l ≤ laneVal (x / 64) l:=fun l hl => by
     simpa [laneVal_succ] using An (l+1) (Cd hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hge_div:y / 64 ≤ x / 64:=by
     by_contra hlt
     have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
     have:∀ (k a b:ℕ),a < 64 ^ k → b < 64 ^ k → (∀ l < k,laneVal b l ≤ laneVal a l) → b ≤ a:=by
       intro k; induction k with
       | zero => intro a b ha hb _; simp at ha hb; omega
       | succ k ihk =>
         intro a b ha hb h
         have ha':a / 64 < 64 ^ k:=BS (by simpa [Cb,BX] using ha)
         have hb':b / 64 < 64 ^ k:=BS (by simpa [Cb,BX] using hb)
         have hhd:b % 64 ≤ a % 64:=by simpa [laneVal_zero] using h 0 (Cn k)
         have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l+1) (Cd hl))
         omega
     exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
   have hdiv:(x - y) / 64 = x / 64 - y / 64:=by omega
   have hmod:(x - y) % 64 = x % 64 - y % 64:=by omega
   refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl => ?_⟩
   cases l with
   | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
   | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (BW hl)
def packedGuard:ℕ → ℕ
 | 0 => 0
 | L+1 => 32+64 * packedGuard L
def packedBInit (K:ℕ):Co → ℕ
 | [] => 0
 | (_,lb)::Af => (32+K - lb)+64 * packedBInit K Af
lemma laneVal_guard_iff:∀ (L x:ℕ),x < 64 ^ L →
   (x &&& packedGuard L = packedGuard L ↔ ∀ l < L,32 ≤ laneVal x l):=by
 intro L; induction L with
 | zero =>
   intro x hx
   have hx0:x=0:=by simp at hx; omega
   subst hx0; simp [packedGuard]
 | succ L ih =>
   intro x hx
   have hx':x / 64 < 64 ^ L:=BS (by simpa [Cb,BX] using hx)
   have hsplit:∀ a b:ℕ,(a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):=by
     intro a b
     constructor
     · intro h; constructor
       · apply BT; intro r
         have h64:(64:ℕ)=2 ^ 6:=by decide
         rw [Cf,h64,Ch,Ch]
         by_cases hr:r < 6
         · simp only [hr,decide_true,Bool.true_and]; rw [← Cf,h]
         · simp [hr]
       · apply BT; intro r
         have h64:(64:ℕ)=2 ^ 6:=by decide
         rw [Cf,h64,Ce,Ce,← Cf,h]
     · rintro ⟨hlo,hhi⟩
       apply BT; intro r
       by_cases hr:r < 6
       · have h64:(64:ℕ)=2 ^ 6:=by decide
         have h1:=congrArg (fun n => n.testBit r) hlo
         rw [Cf,h64,Ch,Ch] at h1
         simp only [hr,decide_true,Bool.true_and] at h1
         rw [Cf]; exact h1
       · have h64:(64:ℕ)=2 ^ 6:=by decide
         have hr':r = (r - 6)+6:=by omega
         have h1:=congrArg (fun n => n.testBit (r - 6)) hhi
         rw [Cf,h64,Ce,Ce] at h1
         rw [hr',Cf]; exact h1
   rw [hsplit]
   unfold packedGuard
   have hm:(32+64 * packedGuard L) % 64 = 32:=by omega
   have hd:(32+64 * packedGuard L) / 64 = packedGuard L:=by omega
   rw [hm,hd,ih (x / 64) hx']
   have hbit32:∀ v < 64,(v &&& 32 = 32 ↔ 32 ≤ v):=by decide
   rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
   constructor
   · rintro ⟨h0,htl⟩ l hl
     cases l with
     | zero => rw [laneVal_zero]; exact h0
     | succ l => rw [laneVal_succ]; exact htl l (BW hl)
   · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Cn L),
       fun l hl => by simpa [laneVal_succ] using h (l+1) (Cd hl)⟩
lemma packedBInit_props (K:ℕ) (Ac:Co)
   (hK:K ≤ 30) (hLb:∀ p ∈ Ac,1 ≤ p.2 ∧ p.2 ≤ 31) :
   packedBInit K Ac < 64 ^ Ac.length ∧
   ∀ l < Ac.length,laneVal (packedBInit K Ac) l = 32+K - (Ac.getD l (0,0)).2:=by
 induction Ac with
 | nil => exact ⟨by simp [packedBInit],fun l hl => by simp at hl⟩
 | cons p Af ih =>
   have hp:=hLb p (by simp)
   obtain ⟨hlt,hl_eq⟩:=ih (fun q hq => hLb q (BD _ hq))
   have hval:32+K - p.2 < 64:=by omega
   unfold packedBInit
   refine ⟨?_,fun l hl => ?_⟩
   · simp only [List.length_cons,Cb,BX]; omega
   · cases l with
     | zero => rw [laneVal_zero]; simp only [Bx]; omega
     | succ l =>
       rw [laneVal_succ]
       have hdiv:((32+K - p.2)+64 * packedBInit K Af) / 64 = packedBInit K Af:=by omega
       rw [hdiv]; simpa [Bw] using hl_eq l (BW hl)
lemma lt_64_pow_land_left {x y L:ℕ} (hx:x < 64 ^ L):x &&& y < 64 ^ L:=
 lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u ||| v) ≤ 1 ∧ ((u ||| v)=1 → u=1 ∨ v=1):=by
 rcases (by omega:u=0 ∨ u=1) with rfl | rfl <;> rcases (by omega:v=0 ∨ v=1) with rfl | rfl <;> decide
lemma bit01_and {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u &&& v) ≤ 1 ∧ ((u &&& v)=1 → u=1 ∧ v=1):=by
 rcases (by omega:u=0 ∨ u=1) with rfl | rfl <;> rcases (by omega:v=0 ∨ v=1) with rfl | rfl <;> decide
lemma bit01_and_add {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
   (x=0 ∧ y=0 → (x &&& y)=0 ∧ x+y=0) ∧
   (x=1 ∨ y=1 → x+y = (x &&& y)+1):=by
 rcases (by omega:x=0 ∨ x=1) with rfl | rfl <;> rcases (by omega:y=0 ∨ y=1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
   ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):=by
 rcases (by omega:aa=0 ∨ aa=1) with rfl | rfl <;> rcases (by omega:ab=0 ∨ ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0 ∨ ba=1) with rfl | rfl <;> rcases (by omega:bb=0 ∨ bb=1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
   ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):=by
 rcases (by omega:aa=0 ∨ aa=1) with rfl | rfl <;> rcases (by omega:ab=0 ∨ ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0 ∨ ba=1) with rfl | rfl <;> rcases (by omega:bb=0 ∨ bb=1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
   ((u ||| x) ||| (v &&& y)) ≤ 1:=by
 rcases (by omega:u=0 ∨ u=1) with rfl | rfl <;> rcases (by omega:v=0 ∨ v=1) with rfl | rfl <;>
 rcases (by omega:x=0 ∨ x=1) with rfl | rfl <;> rcases (by omega:y=0 ∨ y=1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
   ((u &&& x) ||| (v ||| y)) ≤ 1:=by
 rcases (by omega:u=0 ∨ u=1) with rfl | rfl <;> rcases (by omega:v=0 ∨ v=1) with rfl | rfl <;>
 rcases (by omega:x=0 ∨ x=1) with rfl | rfl <;> rcases (by omega:y=0 ∨ y=1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L:ℕ} (hx:x < 64 ^ L) (hy:y < 64 ^ L):x ||| y < 64 ^ L:=by
 have h64:(64:ℕ) ^ L=2 ^ (6 * L):=by
   have:(64:ℕ)=2 ^ 6:=by decide
   rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Cs:=({a &&& b,a ||| b}:Cs).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a:ℕ):Cs:=({M ^^^ a}:Cs).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M:ℕ) (av:Cs) (x:ℕ):Prop:=x=0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b = bopM M b a:=by
 simp [bopM,BO,BZ,Bk]
lemma restrict_and (M a b:ℕ):(a &&& b) &&& M = (a &&& M) &&& (b &&& M):=by
 apply BT; intro r; simp only [Cf]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a ||| b) &&& M = (a &&& M) ||| (b &&& M):=by
 apply BT; intro r; simp only [Cf,Cg]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M' &&& M = M') (a:ℕ):(M ^^^ a) &&& M' = M' ^^^ (a &&& M'):=by
 apply BT; intro r
 have hm:=congrArg (fun n => n.testBit r) hsub
 simp only [Cf,Ck] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x:ℕ} (h:x &&& M = x):x ||| M = M:=by
 apply BT; intro r
 have hm:=congrArg (fun n => n.testBit r) h
 simp only [Cf,Cg] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Cs) {a b z:ℕ}
   (ha:inAvailM M' av (a &&& M')) (hb:inAvailM M' av (b &&& M'))
   (hz:z ∈ bopM M a b) :
   inAvailM M' av (z &&& M') ∨
   (∃ a' ∈ av,∃ b' ∈ av,a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):=by
 simp only [bopM,Ba,Bc,Bf] at hz
 by_cases h0:z &&& M'=0
 · exact Or.inl (Or.inl h0)
 · by_cases h1:z &&& M' = M'
   · exact Or.inl (Or.inr (Or.inl h1))
   · rcases hz.1 with rfl | rfl
     · rw [restrict_and] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · simp [ha0] at h0
       · left; rw [ha1,BO,restrict_and]; simpa [BP] using hb
       · rcases hb with hb0 | hb1 | hbm
         · simp [hb0] at h0
         · left; rw [hb1,BN,BP]; exact Or.inr (Or.inr ham)
         · by_cases he:a &&& M' = b &&& M'
           · left; rw [he,BP]; exact Or.inr (Or.inr hbm)
           · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
               Ba.mpr ⟨by simp,h0,h1⟩⟩
     · rw [restrict_or] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · left; rw [ha0,Nat.zero_or]; exact hb
       · rw [ha1,BZ,lor_M_of_sub (by rw [BN,BP])] at h1
         exact absurd rfl h1
       · rcases hb with hb0 | hb1 | hbm
         · left; rw [hb0,Ca]; exact Or.inr (Or.inr ham)
         · rw [hb1,lor_M_of_sub (by rw [BN,BP])] at h1
           exact absurd rfl h1
         · by_cases he:a &&& M' = b &&& M'
           · left; rw [he,Nat.or_self]; exact Or.inr (Or.inr hbm)
           · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
               Ba.mpr ⟨by simp,h0,h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M' &&& M = M') (av:Cs) {a z:ℕ}
   (ha:inAvailM M' av (a &&& M')) (hz:z ∈ uopM M a) :
   inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av,(z &&& M') ∈ uopM M' a'):=by
 simp only [uopM,Ba,Bf] at hz
 rcases hz with ⟨rfl,_⟩
 rw [restrict_xor hsub]
 rcases ha with ha0 | ha1 | ham
 · left; right; left; simp [ha0]
 · left; left; simp [ha1]
 · by_cases h0:M' ^^^ (a &&& M')=0
   · exact Or.inl (Or.inl h0)
   · by_cases h1:M' ^^^ (a &&& M') = M'
     · exact Or.inl (Or.inr (Or.inl h1))
     · exact Or.inr ⟨a &&& M',ham,Ba.mpr ⟨Bg _,h0,h1⟩⟩
def isFlatOn (M' w:ℕ):Bool:=decide (w &&& M'=0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):isFlatOn M' w=true ↔ (w &&& M'=0 ∨ w &&& M' = M'):=by
 unfold isFlatOn; simp
lemma liveTrace_proj_submat {M M' Aa:ℕ} (hsub:M' &&& M = M')
   (ht0:Aa &&& M' ≠ 0) (ht1:Aa &&& M' ≠ M') :
   ∀ {nu:ℕ} (zs:Cq) (s:Cs) (av:Cs),
     liveTrace (bopM M) (uopM M) Aa nu zs s →
     (∀ w ∈ s,inAvailM M' av (w &&& M')) →
     ∃ m nu_m,m+(s.filter (fun w => isFlatOn M' w=true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
       build (bopM M') (uopM M') (Aa &&& M') m nu_m av:=by
 intro nu zs; induction zs generalizing nu with
 | nil =>
   intro s av htr Al
   change s = {Aa} at htr; subst htr
   have hnf:isFlatOn M' Aa=false:=by
     cases h:isFlatOn M' Aa
     · rfl
     · rcases (isFlatOn_iff M' Aa).mp h with h0 | h1
       · exact absurd h0 ht0
       · exact absurd h1 ht1
   have hfc:({Aa}:Cs).filter (fun w => isFlatOn M' w=true) = ∅:=by
     ext x; simp only [Ba,Bf,Finset.notMem_empty,iff_false,not_and]
     rintro rfl; simp [hnf]
   refine ⟨0,0,by simp [hfc],Nat.zero_le _,?_⟩
   rcases Al Aa (Bg _) with h0 | h1 | hm
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hm
 | cons z zs ih =>
   intro s av htr Al
   rcases htr with ⟨s',isU,⟨A,Af,hok,hout,hs,rfl⟩,htl⟩
   have hzr:z ∉ Af:=fun hm => hout (hs ▸ Bj _ hm)
   have hinv_rest:∀ w ∈ Af,inAvailM M' av (w &&& M'):=fun w hw =>
     Al w (hs ▸ Bj _ hw)
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,hab,rfl,hz⟩
     have ha_mem:a ∈ s:=hs ▸ Bi _ (by simp)
     have hb_mem:b ∈ s:=hs ▸ Bi _ (by simp)
     have ha_inv:=Al a ha_mem
     have hb_inv:=Al b hb_mem
     have hcard_s:(s.filter (fun w => isFlatOn M' w=true)).card ≤
         (Af.filter (fun w => isFlatOn M' w=true)).card +
         (if isFlatOn M' a=true then 1 else 0)+(if isFlatOn M' b=true then 1 else 0):=by
       rw [hs,Finset.filter_union]
       have hu:=AP (({a,b}:Cs).filter (fun w => isFlatOn M' w=true))
         (Af.filter (fun w => isFlatOn M' w=true))
       have hpair:(({a,b}:Cs).filter (fun w => isFlatOn M' w=true)).card ≤
           (if isFlatOn M' a=true then 1 else 0)+(if isFlatOn M' b=true then 1 else 0):=by
         rw [AT,Finset.filter_singleton]
         split_ifs
         · exact le_trans (AL _ _) (by simp)
         · simp
         · simp
         · simp
       omega
     have hcard_s':((insert z Af).filter (fun w => isFlatOn M' w=true)).card =
         (Af.filter (fun w => isFlatOn M' w=true)).card+(if isFlatOn M' z=true then 1 else 0):=by
       rw [AT]
       split_ifs with hf
       · rw [AM (fun hm => hzr (Ba.mp hm).1)]
       · simp
     have hboth_flat:isFlatOn M' a=true → isFlatOn M' b=true → isFlatOn M' z=true:=by
       intro hfa hfb
       rw [isFlatOn_iff] at hfa hfb ⊢
       simp only [bopM,Ba,Bc,Bf] at hz
       rcases hz.1 with rfl | rfl
       · rw [restrict_and]
         rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
       · rw [restrict_or]
         rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     by_cases htriv:isFlatOn M' a=true ∨ isFlatOn M' b=true ∨ isFlatOn M' z=true
     · have hz_in:inAvailM M' av (z &&& M'):=by
         rcases htriv with hfa | hfb | hfz
         · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
           · simp only [bopM,Ba,Bc,Bf] at hz
             rcases hz.1 with rfl | rfl
             · rw [restrict_and,h0]; left; simp
             · rw [restrict_or,h0,Nat.zero_or]; exact hb_inv
           · simp only [bopM,Ba,Bc,Bf] at hz
             rcases hz.1 with rfl | rfl
             · rw [restrict_and,h1,BO,BN,BP]; exact hb_inv
             · rw [restrict_or,h1,BZ,lor_M_of_sub (by rw [BN,BP])]; right; left; rfl
         · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
           · simp only [bopM,Ba,Bc,Bf] at hz
             rcases hz.1 with rfl | rfl
             · rw [restrict_and,h0]; left; simp
             · rw [restrict_or,h0,Ca]; exact ha_inv
           · simp only [bopM,Ba,Bc,Bf] at hz
             rcases hz.1 with rfl | rfl
             · rw [restrict_and,h1,BN,BP]; exact ha_inv
             · rw [restrict_or,h1,lor_M_of_sub (by rw [BN,BP])]; right; left; rfl
         · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
           · exact Or.inl h0
           · exact Or.inr (Or.inl h1)
       have Al':∀ w ∈ insert z Af,inAvailM M' av (w &&& M'):=fun w hw =>
         (Bc.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',num',hm',hnum',hb'⟩:=ih (insert z Af) av htl Al'
       refine ⟨m',num',?_,hnum',hb'⟩
       simp only [List.length_cons]
       cases hfa:isFlatOn M' a <;> cases hfb:isFlatOn M' b
       · simp only [hfa,hfb,AF,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,AF,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,AF,↓reduceIte] at hcard_s hcard_s'; omega
       · have hfz:=hboth_flat hfa hfb
         simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
     · push Not at htriv
       obtain ⟨hfa,hfb,hfz⟩:=htriv
       have hfa':isFlatOn M' a=false:=AE.mpr hfa
       have hfb':isFlatOn M' b=false:=AE.mpr hfb
       have hfz':isFlatOn M' z=false:=AE.mpr hfz
       simp only [hfa',hfb',hfz',AF,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
       rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
       · have Al':∀ w ∈ insert z Af,inAvailM M' av (w &&& M'):=fun w hw =>
           (Bc.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',num',hm',hnum',hbm'⟩:=ih (insert z Af) av htl Al'
         exact ⟨m',num',by simp only [List.length_cons]; omega,hnum',hbm'⟩
       · have Al':∀ w ∈ insert z Af,inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
           intro w hw; rcases Bc.mp hw with rfl | hw'
           · exact Or.inr (Or.inr (Be _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact Or.inl h0
             · exact Or.inr (Or.inl h1)
             · exact Or.inr (Or.inr (Bd hm))
         obtain ⟨m',num',hm',hnum',hbm'⟩:=ih (insert z Af) (insert (z &&& M') av) htl Al'
         exact ⟨m'+1,num',by simp only [List.length_cons]; omega,hnum',
           Or.inr (Or.inl ⟨a',ha',b',hb',hab',z &&& M',hz',hbm'⟩)⟩
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,hz⟩
     rcases htl with ⟨nu',rfl,htl'⟩
     have ha_mem:a ∈ s:=hs ▸ Bi _ (by simp)
     have ha_inv:=Al a ha_mem
     have hzeq:z = M ^^^ a:=(Bf.mp (Ba.mp hz).1)
     have hflat_eq:isFlatOn M' z = isFlatOn M' a:=by
       rw [hzeq,Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,restrict_xor hsub]
       constructor
       · rintro (h0 | h1)
         · right; have:=congrArg (M' ^^^ ·) h0; simpa [← Cl] using this
         · left; have:=congrArg (M' ^^^ ·) h1; simpa [← Cl] using this
       · rintro (h0 | h1)
         · right; simp [h0]
         · left; simp [h1]
     have hcard_s:(s.filter (fun w => isFlatOn M' w=true)).card ≤
         (Af.filter (fun w => isFlatOn M' w=true)).card+(if isFlatOn M' a=true then 1 else 0):=by
       rw [hs,Finset.filter_union,Finset.filter_singleton]
       have hu:=AP (if isFlatOn M' a=true then {a} else ∅)
         (Af.filter (fun w => isFlatOn M' w=true))
       split_ifs at hu ⊢ <;> simp only [AO,Finset.card_empty] at hu <;> omega
     have hcard_s':((insert z Af).filter (fun w => isFlatOn M' w=true)).card =
         (Af.filter (fun w => isFlatOn M' w=true)).card+(if isFlatOn M' a=true then 1 else 0):=by
       rw [AT,hflat_eq]
       split_ifs with hf
       · rw [AM (fun hm => hzr (Ba.mp hm).1)]
       · simp
     by_cases hfa:isFlatOn M' a=true
     · have hz_in:inAvailM M' av (z &&& M'):=by
         rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
         · exact Or.inl h0
         · exact Or.inr (Or.inl h1)
       have Al':∀ w ∈ insert z Af,inAvailM M' av (w &&& M'):=fun w hw =>
         (Bc.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',num',hm',hnum',hb'⟩:=ih (insert z Af) av htl' Al'
       exact ⟨m',num',by simp only [List.length_cons]; omega,Nat.le_trans hnum' (Nat.le_succ _),hb'⟩
     · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
       · have Al':∀ w ∈ insert z Af,inAvailM M' av (w &&& M'):=fun w hw =>
           (Bc.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',num',hm',hnum',hb'⟩:=ih (insert z Af) av htl' Al'
         exact ⟨m',num',by simp only [List.length_cons]; omega,Nat.le_trans hnum' (Nat.le_succ _),hb'⟩
       · have Al':∀ w ∈ insert z Af,inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
           intro w hw; rcases Bc.mp hw with rfl | hw'
           · exact Or.inr (Or.inr (Be _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact Or.inl h0
             · exact Or.inr (Or.inl h1)
             · exact Or.inr (Or.inr (Bd hm))
         obtain ⟨m',num',hm',hnum',hb'⟩:=ih (insert z Af) (insert (z &&& M') av) htl' Al'
         exact ⟨m'+1,num'+1,by simp only [List.length_cons]; omega,Cc hnum',
           Or.inr (Or.inr ⟨num',rfl,a',ha',z &&& M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def enc:List Bool → ℕ
 | [] => 0
 | b::l => b.toNat+2 * enc l
lemma testBit_enc (l:List Bool) (i:ℕ):(enc l).testBit i = l.getD i false:=by
 induction l generalizing i with
 | nil => simp [enc]
 | cons b l ih =>
   cases i with
   | zero => simp only [enc,Nat.testBit_zero,Bx]; cases b <;> simp
   | succ i =>
     rw [Nat.testBit_add_one,Bw,← ih i]
     congr 1; simp only [enc]; cases b
     · simp
     · simp; omega
def loOf (Ab:Co) (w:ℕ):ℕ:=enc (Ab.map fun pq => w.testBit pq.1)
def hiOf (Ab:Co) (w:ℕ):ℕ:=enc (Ab.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α → Bool) (r:ℕ) :
   (l.map f).getD r false = if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 · simp [h]
 · simp [h]
lemma testBit_loOf (Ab:Co) (w r:ℕ) :
   (loOf Ab w).testBit r = if h:r < Ab.length then w.testBit Ab[r].1 else false:=by
 rw [loOf,testBit_enc,getD_map_bool]
lemma testBit_hiOf (Ab:Co) (w r:ℕ) :
   (hiOf Ab w).testBit r = if h:r < Ab.length then w.testBit Ab[r].2 else false:=by
 rw [hiOf,testBit_enc,getD_map_bool]
lemma loOf_and (Ab:Co) (a b:ℕ):loOf Ab (a &&& b) = loOf Ab a &&& loOf Ab b:=by
 apply BT; intro r; rw [Cf,testBit_loOf,testBit_loOf,testBit_loOf]
 split_ifs <;> simp
lemma loOf_or (Ab:Co) (a b:ℕ):loOf Ab (a ||| b) = loOf Ab a ||| loOf Ab b:=by
 apply BT; intro r; rw [Cg,testBit_loOf,testBit_loOf,testBit_loOf]
 split_ifs <;> simp
lemma hiOf_and (Ab:Co) (a b:ℕ):hiOf Ab (a &&& b) = hiOf Ab a &&& hiOf Ab b:=by
 apply BT; intro r; rw [Cf,testBit_hiOf,testBit_hiOf,testBit_hiOf]
 split_ifs <;> simp
lemma hiOf_or (Ab:Co) (a b:ℕ):hiOf Ab (a ||| b) = hiOf Ab a ||| hiOf Ab b:=by
 apply BT; intro r; rw [Cg,testBit_hiOf,testBit_hiOf,testBit_hiOf]
 split_ifs <;> simp
lemma loOf_xor {M:ℕ} {Ab:Co} (hM:∀ pq ∈ Ab,M.testBit pq.1=true) (a:ℕ) :
   loOf Ab (M ^^^ a) = (2 ^ Ab.length - 1) ^^^ loOf Ab a:=by
 apply BT; intro r
 rw [Ck,Cj,testBit_loOf,testBit_loOf]
 by_cases hr:r < Ab.length
 · simp [hr,Ck,hM _ (Bz hr)]
 · simp [hr]
lemma hiOf_xor {M:ℕ} {Ab:Co} (hM:∀ pq ∈ Ab,M.testBit pq.2=true) (a:ℕ) :
   hiOf Ab (M ^^^ a) = (2 ^ Ab.length - 1) ^^^ hiOf Ab a:=by
 apply BT; intro r
 rw [Ck,Cj,testBit_hiOf,testBit_hiOf]
 by_cases hr:r < Ab.length
 · simp [hr,Ck,hM _ (Bz hr)]
 · simp [hr]
def mkPairs (M Aa:ℕ) (cells:Cq):Co:=
 (cells.filter fun b => M.testBit b&&Aa.testBit b).flatMap fun p =>
   (cells.filter fun b => M.testBit b&&!Aa.testBit b).map fun q => (p,q)
lemma valid_mkPairs (M Aa:ℕ) (cells:Cq) :
   ∀ pq ∈ mkPairs M Aa cells,
     M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
     M.testBit pq.2=true ∧ Aa.testBit pq.2=false:=by
 intro pq hpq
 simp only [mkPairs,BG,BH,BF,AA,AG] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure W where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
abbrev Cu:=List W
structure St where
 ls:ℕ
 pz:ℕ
 ws:Cu
abbrev Cv:=List St
section FastEval
def st (n:ℕ) (f:ℕ → Bool):Bool:=
 Nat.rec (motive:=fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α:Type} (n:ℕ) (f:ℕ → α):α:=
 Nat.rec (motive:=fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
lemma st_eq (n:ℕ) (f:ℕ → Bool):st n f = f n:=by cases n <;> rfl
lemma stT_eq {α:Type} (n:ℕ) (f:ℕ → α):stT n f = f n:=by cases n <;> rfl
def orB (x y:Bool):Bool:=Bool.rec (motive:=fun _ => Bool) y true x
lemma orB_eq (x y:Bool):orB x y = (x||y):=by cases x <;> rfl
def porOk (ls a b s:ℕ):Bool:=
 Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool)
     (Bool.rec (motive:=fun _ => Bool)
       (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
       true (Nat.beq b ls))
     true (Nat.beq a ls))
   true (Nat.beq ls 0)
def porOk1 (ls a s:ℕ):Bool:=
 Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool)
     (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
     true (Nat.beq a ls))
   true (Nat.beq ls 0)
lemma porOk_of (ls a b s:ℕ) (h:ls=0 ∨ ls = a ∨ ls = b ∨ ls < s):porOk ls a b s=true:=by
 unfold porOk; simp only [brec]
 rcases h with rfl | h | h | hlt
 · simp
 · subst h; simp [BQ]
 · subst h; simp [BQ]
 · have hble:Nat.ble s ls=false:=by
     cases hb:Nat.ble s ls
     · rfl
     · have:=BR.mp hb; omega
   split_ifs <;> simp_all
lemma porOk1_of (ls a s:ℕ) (h:ls=0 ∨ ls = a ∨ ls < s):porOk1 ls a s=true:=by
 unfold porOk1; simp only [brec]
 rcases h with rfl | h | hlt
 · simp
 · subst h; simp [BQ]
 · have hble:Nat.ble s ls=false:=by
     cases hb:Nat.ble s ls
     · rfl
     · have:=BR.mp hb; omega
   split_ifs <;> simp_all
def wsep (d:Bool) (w:W):ℕ:=Bool.rec (motive:=fun _ => ℕ) w.s0 w.s1 d
def ncuts (d:Bool) (ws:Cu):ℕ:=
 List.rec (motive:=fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
lemma ncuts_nil (d:Bool):ncuts d []=0:=rfl
lemma ncuts_cons (d:Bool) (w:W) (ws:Cu):ncuts d (w::ws) = (wsep d w) ||| ncuts d ws:=rfl
lemma ncuts_append (d:Bool) (l1 l2:Cu):ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:=by
 induction l1 with
 | nil => simp [ncuts_nil]
 | cons x xs ih => simp [ncuts_cons,ih,BY]
lemma testBit_ncuts (d:Bool) (ws:Cu) (r:ℕ) :
   (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):=by
 induction ws with
 | nil => simp [ncuts_nil]
 | cons w ws ih => simp [ncuts_cons,ih]
def disjPairGo (m60:ℕ) (ws:Cu):ℕ → ℕ → Bool:=
 List.rec (motive:=fun _ => ℕ → ℕ → Bool)
   (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
   (fun w tl ih =>
     stT (Nat.land w.hi w.s1) (fun wA =>
     stT (ncuts true tl) (fun suf =>
     fun r0 sA =>
       Bool.rec (motive:=fun _ => Bool)
         (st (Nat.lor r0 w.s0) (fun r1 =>
          st (Nat.lor sA wA) (fun s1 =>
            Bool.rec (motive:=fun _ => Bool)
              (Bool.rec (motive:=fun _ => Bool)
                (orB
                  (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                  (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                (Nat.beq s1 sA))
              (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
              (Nat.beq r1 r0))))
         true (Nat.beq (Nat.lor r0 sA) m60))))
   ws
def disjPair (m60:ℕ) (ws:Cu):Bool:=
 Bool.rec (motive:=fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z:ℕ) (ws:Cu):Bool:=
 List.rec (motive:=fun _ => Bool) false
   (fun x _ ih => Bool.rec (motive:=fun _ => Bool) ih true (Nat.beq z x.tt))
   ws
lemma memW_eq (z:ℕ) (ws:Cu):memW z ws = (ws.map W.tt).contains z:=by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
   change Bool.rec (motive:=fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
   rw [brec,ih,List.map_cons,List.contains_cons]
   have hq:Nat.beq z x.tt = (z == x.tt):=rfl
   rw [hq]; cases z == x.tt <;> simp
def isFreshW (Ag z:ℕ) (ws:Cu):Bool:=
 Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool)
     (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
     false (Nat.beq z Ag))
   false (Nat.beq z 0)
lemma isFreshW_true {Ag z:ℕ} {ws:Cu} (h0:z ≠ 0) (h1:z ≠ Ag) (hm:z ∉ ws.map W.tt) :
   isFreshW Ag z ws=true:=by
 unfold isFreshW; simp only [brec,memW_eq]
 have b0:Nat.beq z 0=false:=by
   cases h:Nat.beq z 0
   · rfl
   · exact absurd (BQ.mp h) h0
 have b1:Nat.beq z Ag=false:=by
   cases h:Nat.beq z Ag
   · rfl
   · exact absurd (BQ.mp h) h1
 have bm:(ws.map W.tt).contains z=false:=by
   cases h:(ws.map W.tt).contains z
   · rfl
   · exact absurd (Bt.mp h) hm
 simp only [b0,b1,bm,AF,↓reduceIte]
def revK (xs acc:Cu) (k:Cu → Bool):Bool:=
 List.rec (motive:=fun _ => Cu → Bool) (fun acc => k acc)
   (fun x _ ih acc => ih (x::acc)) xs acc
lemma revK_eq (xs:Cu):∀ acc k,revK xs acc k = k (xs.reverse ++ acc):=by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x::acc) k = _; rw [ih]; simp
def isGoalW (Aa:ℕ) (ws:Cu):Bool:=
 List.rec (motive:=fun _ => Bool) false
   (fun a t _ => List.rec (motive:=fun _ => Bool) (Nat.beq a.tt Aa) (fun _ _ _ => false) t) ws
lemma isGoalW_eq (Aa:ℕ) (ws:Cu):isGoalW Aa ws = (ws.map W.tt == [Aa]):=by
 cases ws with
 | nil => rfl
 | cons a t =>
   cases t with
   | nil => simp [isGoalW]; rfl
   | cons _ _ => simp [isGoalW]
def reach1W (allowU:Bool) (Aa Ah:ℕ) (ws:Cu):Bool:=
 List.rec (motive:=fun _ => Bool) false
   (fun a t _ => List.rec (motive:=fun _ => Bool)
     (orB (Nat.beq a.tt Aa) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq a.tt Ah) allowU))
     (fun b t2 _ => List.rec (motive:=fun _ => Bool)
       (orB (Nat.beq (Nat.land a.tt b.tt) Aa) (Nat.beq (Nat.lor a.tt b.tt) Aa))
       (fun _ _ _ => false) t2)
     t)
   ws
def reach2W (allowU:Bool) (Ag Aa Ah:ℕ) (ws:Cu):Bool:=
 List.rec (motive:=fun _ => Bool) false
   (fun a t _ => List.rec (motive:=fun _ => Bool)
     (orB (Nat.beq a.tt Aa) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq a.tt Ah) allowU))
     (fun b t2 _ => List.rec (motive:=fun _ => Bool)
       (st (Nat.land a.tt b.tt) fun ab =>
        st (Nat.lor a.tt b.tt) fun aob =>
          orB (Nat.beq a.tt Aa)
          (orB (Nat.beq b.tt Aa)
          (orB (Nat.beq ab Aa)
          (orB (Nat.beq aob Aa)
            (Bool.rec (motive:=fun _ => Bool) false
              (orB (Nat.beq ab Ah)
              (orB (Nat.beq aob Ah)
                (st (Nat.xor Ag a.tt) fun na =>
                 st (Nat.xor Ag b.tt) fun nb =>
                   orB (Nat.beq (Nat.land na b.tt) Aa)
                   (orB (Nat.beq (Nat.lor na b.tt) Aa)
                   (orB (Nat.beq (Nat.land a.tt nb) Aa)
                        (Nat.beq (Nat.lor a.tt nb) Aa))))))
              allowU)))))
       (fun c t3 _ => List.rec (motive:=fun _ => Bool)
         (st (Nat.land a.tt b.tt) fun ab =>
          st (Nat.lor a.tt b.tt) fun aob =>
            orB (Nat.beq a.tt Aa)
            (orB (Nat.beq b.tt Aa)
            (orB (Nat.beq c.tt Aa)
            (orB (Nat.beq (Nat.land ab c.tt) Aa)
            (orB (Nat.beq (Nat.lor aob c.tt) Aa)
            (orB (Nat.beq (Nat.lor ab c.tt) Aa)
            (orB (Nat.beq (Nat.land aob c.tt) Aa)
            (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) Aa)
            (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) Aa)
            (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) Aa)
                 (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) Aa)))))))))))
         (fun _ _ _ => false) t3)
       t2)
     t)
   ws
def lenW (ws:Cu):ℕ:=
 List.rec (motive:=fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
lemma lenW_eq (ws:Cu):lenW ws = ws.length:=by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _+1 = _+1; rw [ih]
def callChk (m60:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → Cu → Bool) (ls z:ℕ) (c:Cu):Bool:=
 Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool) (next ls z c) (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
   (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
   chkT
def bOne (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool) (ws:Cu)
   (a b:W) (sa sb pmCut:ℕ) (pre mid post:Cu) (Aq:Bool):Bool:=
 st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) Aq) fun tt =>
   Bool.rec (motive:=fun _ => Bool) false
     (st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) Aq) fun x =>
      st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) Aq) fun y =>
      st (Nat.lor x y) fun zc =>
      st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
        Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) Aq) fun zlo =>
             st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) Aq) fun zhi =>
             st (Nat.xor zlo zhi) fun zs1 =>
             st (Nat.land zlo zs1) fun zs0 =>
             st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
              revK mid post fun m => revK pre m fun r =>
                orB
                  (Bool.rec (motive:=fun _ => Bool) false
                    (Bool.rec (motive:=fun _ => Bool) false
                      (callChk m60 false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz Ad) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
                      (Nat.beq baseZ m60))
                    (Nat.ble (Nat.sub sz 1) Ad))
                (orB
                  (Bool.rec (motive:=fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive:=fun _ => Bool) false
                        (Bool.rec (motive:=fun _ => Bool) false
                          (callChk m60 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz Ad) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) Ad) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
                          (Nat.beq (Nat.lor baseZ sa) m60))
                        (Nat.beq (Nat.land pza Ae) Ae))
                    (Nat.ble sz Ad))
                (orB
                  (Bool.rec (motive:=fun _ => Bool) false
                    (st (Nat.sub pz0 b.c) fun pzb =>
                      Bool.rec (motive:=fun _ => Bool) false
                        (Bool.rec (motive:=fun _ => Bool) false
                          (callChk m60 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz Ad) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) Ad) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
                          (Nat.beq (Nat.lor baseZ sb) m60))
                        (Nat.beq (Nat.land pzb Ae) Ae))
                    (Nat.ble sz Ad))
                  (Bool.rec (motive:=fun _ => Bool) false
                    (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                      Bool.rec (motive:=fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) Ad) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) Ad) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
                        (Nat.beq (Nat.land pzab Ae) Ae))
                    (Nat.ble (Nat.succ sz) Ad)))))
            (isFreshW Ag tt ws))
          (Nat.beq (Nat.land pz0 Ae) Ae))
     (porOk ls a.tt b.tt tt)
def bInner (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool) (ws:Cu)
   (a:W) (sa:ℕ) (pre:Cu) (Ar mid:Cu) (pmCut:ℕ):Bool:=
 List.rec (motive:=fun _ => Cu → ℕ → Bool) (fun _ _ => false)
   (fun b post ih mid pmCut =>
     st (wsep d b) fun sb =>
       Bool.rec (motive:=fun _ => Bool)
         (Bool.rec (motive:=fun _ => Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
           (bOne Ag m60 Ae d Ad sz ls pz next ws a b sa sb pmCut pre mid post true))
         true
         (bOne Ag m60 Ae d Ad sz ls pz next ws a b sa sb pmCut pre mid post false))
   Ar mid pmCut
def bOuter (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool) (ws:Cu)
   (Ar pre:Cu) (Ai:ℕ):Bool:=
 List.rec (motive:=fun _ => Cu → ℕ → Bool) (fun _ _ => false)
   (fun a Af ih pre Ai =>
     st (wsep d a) fun sa =>
       Bool.rec (motive:=fun _ => Bool) (ih (a::pre) (Nat.lor Ai sa)) true
         (bInner Ag m60 Ae d Ad sz ls pz next ws a sa pre Af [] Ai))
   Ar pre Ai
def uOne (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool) (ws:Cu)
   (a:W) (Ai:ℕ) (pre post:Cu):Bool:=
 st (Nat.xor Ag a.tt) fun tt =>
   Bool.rec (motive:=fun _ => Bool) false
     (st (Nat.sub pz a.c) fun pz0 =>
       Bool.rec (motive:=fun _ => Bool) false
         (Bool.rec (motive:=fun _ => Bool) false
           (st (Nat.xor m60 a.lo) fun zlo =>
            st (Nat.xor m60 a.hi) fun zhi =>
            st (Nat.land a.hi a.s1) fun zs0 =>
            st (Nat.lor (Nat.lor Ai (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
             revK pre post fun r =>
               orB
                 (Bool.rec (motive:=fun _ => Bool) false
                   (Bool.rec (motive:=fun _ => Bool) false
                     (callChk m60 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz Ad) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) Ad) d) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
                     (Nat.beq baseZ m60))
                   (Nat.ble sz Ad))
                 (Bool.rec (motive:=fun _ => Bool) false
                   (st (Nat.sub pz0 a.c) fun pza =>
                     Bool.rec (motive:=fun _ => Bool) false
                       (callChk m60 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) Ad) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) Ad) d) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
                       (Nat.beq (Nat.land pza Ae) Ae))
                   (Nat.ble (Nat.succ sz) Ad)))
           (isFreshW Ag tt ws))
         (Nat.beq (Nat.land pz0 Ae) Ae))
     (porOk1 ls a.tt tt)
def uAux (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool) (ws:Cu)
   (Ar pre:Cu) (Ai:ℕ):Bool:=
 List.rec (motive:=fun _ => Cu → ℕ → Bool) (fun _ _ => false)
   (fun a post ih pre Ai =>
     Bool.rec (motive:=fun _ => Bool) (ih (a::pre) (Nat.lor Ai (wsep d a))) true
       (uOne Ag m60 Ae d Ad sz ls pz next ws a Ai pre post))
   Ar pre Ai
def stepF (Ag Aa m60 Ae:ℕ) (nk:ℕ) (At As:ℕ → ℕ → Cu → Bool) (ls pz:ℕ) (ws:Cu):Bool:=
 st (lenW ws) fun sz =>
   st (Nat.succ nk) fun Ad =>
     orB (isGoalW Aa ws)
       (Bool.rec (motive:=fun _ => Bool)
         (orB (bOuter Ag m60 Ae true Ad sz ls pz At ws ws [] 0)
              (uAux Ag m60 Ae true Ad sz ls pz As ws ws [] 0))
         (Bool.rec (motive:=fun _ => Bool) false (bOuter Ag m60 Ae false Ad sz ls pz At ws ws [] 0)
           (Nat.beq (ncuts false ws) m60))
         (Nat.beq sz (Nat.succ Ad)))
def stepF0 (Ag Aa m60 Ae:ℕ) (nk:ℕ) (At:ℕ → ℕ → Cu → Bool) (ls pz:ℕ) (ws:Cu):Bool:=
 st (lenW ws) fun sz =>
   st (Nat.succ nk) fun Ad =>
     orB (isGoalW Aa ws)
       (Bool.rec (motive:=fun _ => Bool) false (bOuter Ag m60 Ae false Ad sz ls pz At ws ws [] 0)
         (Nat.beq (ncuts false ws) m60))
namespace ReadOnce605
structure Witness where
 a:Nat
 b:Nat
 p:Nat
 n:Nat
 m1:Nat
 q1:Nat
 m2:Nat
 q2:Nat
def onlyWire (ws:Cu) (a p n:Nat):Bool:=
 ws.all fun w => Nat.beq w.tt a||!(w.tt.testBit p&&!w.tt.testBit n)
def validate (t:Nat) (ws:Cu) (w:Witness):Bool:=
 !(Nat.beq w.a w.b)&&t.testBit w.p&&!t.testBit w.n &&
 !t.testBit w.m1&&t.testBit w.q1&&!t.testBit w.m2&&t.testBit w.q2 &&
 onlyWire ws w.a w.p w.m1&&onlyWire ws w.a w.q1 w.n &&
 onlyWire ws w.b w.p w.m2&&onlyWire ws w.b w.q2 w.n
structure Layout where
 width:Nat
 low:Nat
 high:Nat
 col:Nat
 rowLut:Nat
 colLut:Nat
 height:Nat
def tableCols (v:Nat):Nat → Nat → Nat × Nat
 | 0,_ => (0,0)
 | n+1,i =>
   let z:=tableCols v n (i+1)
   if v.testBit i then (z.1+1,i+64*z.2) else z
def autoLayout (m:Nat):Layout:=
 let pos:=tableCols (m &&& 440455019) 36 0
 let neg:=tableCols (m ^^^ (m &&& 440455019)) 36 0
 let w:=neg.1
 let h:=pos.1
 if w == 0||h == 0 then ⟨0,0,0,0,0,0,0⟩ else
   let low:=(1 <<< w)-1
   let col:=((1 <<< (w*h))-1)/low
   ⟨w,low,col <<< (w-1),col,pos.2,neg.2,h⟩
def atlas (m:Nat):Layout:=if m == 68719476735 then ⟨0x15,0x1fffff,0x4000020000100000800004000020000100000800004000020000100000800004000020000100000,0x40000200001000008000040000200001000008000040000200001000008000040000200001,0x1c6d958f38b289206143040,0x238a181f79d6985d551349140d307102,0xf⟩ else if m == 41439881638 then ⟨0x9,0x1ff,0x20100804020100,0x201008040201,0x64e2c8141,0x2381f75a44d1c2,0x6⟩ else if m == 25082033623 then ⟨0xc,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x71938a206040,0x8a07de69840d307102,0x8⟩ else if m == 385971671 then ⟨0x8,0xff,0x8080808080808080,0x101010101010101,0x71938a206040,0x69840d307102,0x8⟩ else if m == 511182750 then ⟨0x7,0x7f,0x4081020408102040,0x102040810204081,0x1c6d958a2480c1,0x1a5544c7102,0x9⟩ else if m == 494260253 then ⟨0x9,0x1ff,0x4020100804020100,0x40201008040201,0x1c6d63ce0c0,0x1a61551240c102,0x7⟩ else if m == 352408917 then ⟨0x6,0x3f,0x820820820,0x41041041,0x70e288180,0x69840c102,0x6⟩ else if m == 8255455 then ⟨0xa,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x58f38a248183040,0x5544d240d307102,0xa⟩ else if m == 6030807 then ⟨0x6,0x3f,0x820820820,0x41041041,0x58a206040,0x513487102,0x6⟩ else autoLayout m

structure Mark where
 tt:Nat
 mask:Nat
 rows:Nat
 cols:Nat
def rowCol (c:Layout) (q:Nat):Nat:=
 stT (Nat.lor q (q >>> c.width)) fun a =>
 stT (Nat.lor a (a >>> (2*c.width))) fun b =>
 stT (Nat.lor b (b >>> (4*c.width))) fun d =>
 Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low
def cellAt (lut i:Nat):Nat:=(lut >>> (6*i)) &&& 63
def witnessBetween (c:Layout) (a b:Mark):Option Witness:=
 stT (Nat.land a.rows b.rows) fun r =>
 if r == 0 then none else
   stT (Nat.land a.cols b.cols) fun col =>
   if col == 0 then none else
     stT (r.log2 / c.width) fun i =>
     stT col.log2 fun j =>
     stT (c.col <<< j) fun lone =>
     let cm:=c.low
     let fromP:=fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
     let fromN:=fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
     some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩
def clashes (c:Layout) (a:Mark):List Mark → Option Witness
 | [] => none
 | b::Af => match witnessBetween c a b with
   | some v => some v
   | none => clashes c a Af
def scan (c:Layout) (once:Nat):Cu → List Mark → Option Witness
 | [],_ => none
 | w::ws,seen =>
   stT (Nat.land w.s0 once) fun v =>
   if v == 0 then scan c once ws seen else
     let low:=c.high-c.col
     stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
     stT (rowCol c v) fun cs =>
     let a:Mark:=⟨w.tt,v,rows,cs⟩
     match clashes c a seen with
     | some hit => some hit
     | none => scan c once ws (a::seen)
def singles (ws:Cu):Nat → Nat → Nat:=
 List.rec (motive:=fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
   (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws
def hint (m:Nat) (ws:Cu):Option Witness:=
 let c:=atlas m
 if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []
def block (m t k:Nat) (ws:Cu):Bool:=
 Nat.ble 3 k&&Nat.beq (lenW ws) (Nat.succ k) &&
   (match hint m ws with | none => false | some v => validate t ws v)
structure Fall where
 a:Nat
 b:Nat
 c:Nat
 d:Nat
def falls (m t:Nat) (ws:Cu) (v:Fall):Bool:=
 (m.testBit v.a&&m.testBit v.b&&m.testBit v.c&&m.testBit v.d) &&
 (t.testBit v.a&&!t.testBit v.b&&t.testBit v.c&&!t.testBit v.d) &&
 ws.all (fun w => !(w.tt.testBit v.a&&!w.tt.testBit v.b) &&
   !(w.tt.testBit v.b&&!w.tt.testBit v.c)&&!(w.tt.testBit v.c&&!w.tt.testBit v.d))
def backwards (ws:Cu):Nat:=
 ws.foldr (fun w n => (w.hi &&& w.s1) ||| n) 0
def inspect (m t Ab:Nat) (ws:Cu):Bool:=
 st (Ab ^^^ ncuts false ws) fun f =>
 if f == 0 then false else
 let c:=atlas m
 let rows:=(c.high &&& (f ||| ((f &&& (c.high-c.col))+(c.high-c.col)))) >>> (c.width-1)
 let cols:=rowCol c f
 st ((Ab ^^^ backwards ws) &&& (rows*c.low) &&& (cols*c.col)) fun middle =>
 if middle == 0 then false else
 let i:=middle.log2 / c.width
 let j:=middle.log2 % c.width
 falls m t ws ⟨cellAt c.rowLut ((f &&& (c.col <<< j)).log2 / c.width),
   cellAt c.colLut j,cellAt c.rowLut i,cellAt c.colLut (((f >>> (i*c.width)) &&& c.low).log2)⟩
def boundary (m t nu k Ab:Nat) (ws:Cu):Bool:=
 nu == 1&&4 ≤ k&&inspect m t Ab ws
end ReadOnce605
namespace SlackTwo
structure Force where
 wire:Nat
 p:Nat
 n:Nat
 p':Nat
 n':Nat
structure Chain where
 l1:Nat
 h1:Nat
 l2:Nat
 h2:Nat
 forced:List Force
def pairOK (m t i j:Nat):Bool:=i < 64&&j < 64&&m.testBit i&&t.testBit i&&m.testBit j&&!t.testBit j
def only (ws:Cu) (w i j:Nat):Bool:=ws.all fun v => v.tt == w||v.tt.testBit i == v.tt.testBit j
def forceOK (m t:Nat) (ws:Cu) (v:Force):Bool:=
 pairOK m t v.p v.n&&pairOK m t v.p' v.n'&&v.wire.testBit v.p&&!v.wire.testBit v.n &&
 !v.wire.testBit v.p'&&v.wire.testBit v.n'&&only ws v.wire v.p v.n&&only ws v.wire v.p' v.n'
def ord (w i j:Nat):Bool:=!w.testBit i||w.testBit j
def diffOK (m t i j:Nat):Bool:=if t.testBit i then pairOK m t i j else pairOK m t j i
open ReadOnce605 (Layout atlas cellAt)
def uniqueDiff (ws:Cu):Nat → Nat → Nat:=
 List.rec (motive:=fun _ => Nat → Nat → Nat) (fun a b => Nat.xor a b)
   (fun w _ next a b => stT (Nat.lor a w.s1) fun u => stT (Nat.lor b (Nat.land a w.s1)) fun d => next u d) ws
def decodeEdge (c:Layout) (i:Nat):Nat × Nat:=
 (cellAt c.rowLut (i/c.width),cellAt c.colLut (i%c.width))
def fetchForced (c:Layout) (one:Nat):Cu → List Force → Nat → List Force × Nat
 | [],out,excluded => (out,excluded)
 | w::ws,out,excluded =>
   stT (Nat.land one w.s0) fun hi =>
   stT (Nat.land one (Nat.land w.s1 w.hi)) fun lo =>
   if hi == 0||lo == 0 then fetchForced c one ws out (Nat.lor excluded w.s1) else
     let pos:=decodeEdge c hi.log2
     let neg:=decodeEdge c lo.log2
     fetchForced c one ws (⟨w.tt,pos.1,pos.2,neg.1,neg.2⟩::out) excluded

namespace Anchor
open ReadOnce605 (Layout atlas rowCol cellAt)
structure Block where
 wire:Nat
 p:Nat
 n:Nat
 pos:Bool
 deriving DecidableEq
def blockOK (m t:Nat) (ws:Cu) (b:Block):Bool:=
 pairOK m t b.p b.n&&only ws b.wire b.p b.n &&
   b.wire.testBit b.p == !b.pos&&b.wire.testBit b.n == b.pos
def banned (bs:List Block) (w:Nat) (pos:Bool):Bool:=
 bs.any fun b => b.wire == w&&b.pos == pos
def apart (m t:Nat) (ws:Cu) (bs:List Block) (p n:Nat):Bool:=
 pairOK m t p n&&ws.all fun w =>
   (ord w.tt p n||banned bs w.tt true)&&(ord w.tt n p||banned bs w.tt false)
def leCell (ws:Cu) (i j:Nat):Bool:=ws.all fun w => ord w.tt i j
structure Triangle where
 blocks:List Block
 p:Nat
 n:Nat
 p':Nat
 n':Nat
 high:Bool
 deriving DecidableEq
def triangleOK (m t:Nat) (ws:Cu) (c:Triangle):Bool:=
 c.blocks.all (blockOK m t ws)&&apart m t ws c.blocks c.p c.n &&
   apart m t ws c.blocks c.p c.n'&&apart m t ws c.blocks c.p' c.n &&
   (if c.high then leCell ws c.n' c.p&&leCell ws c.p' c.n
   else leCell ws c.p c.n'&&leCell ws c.n c.p')
def singleMasks (ws:Cu):Nat → Nat → Nat:=
 List.rec (motive:=fun _ => Nat → Nat → Nat) (fun a b => Nat.xor a b)
   (fun w _ next a b => stT (Nat.lor a w.s1) fun u => stT (Nat.lor b (Nat.land a w.s1)) fun d => next u d) ws
def named (c:Layout) (side:Bool) (w j:Nat):Block:=
 let e:=j.log2
 ⟨w,cellAt c.rowLut (e/c.width),cellAt c.colLut (e%c.width),side⟩
def directions (c:Layout) (one:Nat):Cu → Nat → List Block → Nat × List Block
 | [],hit,bs => (hit,bs)
 | w::ws,hit,bs =>
   stT (w.hi &&& w.s1) fun back =>
   stT (one &&& w.s0) fun fw =>
   stT (one &&& back) fun bw =>
   let found:=if fw == 0 then bs else named c false w.tt fw::bs
   let found:=if bw == 0 then found else named c true w.tt bw::found
   let hit:=if fw == 0 then hit ||| back else hit
   let hit:=if bw == 0 then hit ||| w.s0 else hit
   directions c one ws hit found
def rowSets (c:Layout) (edges:Nat):Nat:=
 let low:=c.high - c.col
 (c.high &&& (edges ||| ((edges &&& low)+low))) >>> (c.width - 1)
def selectTriangle (c:Layout) (uncovered rise fall:Nat) (bs:List Block):Option Triangle:=
 let make (high:Bool) (rp cn:Nat) (choice:Nat):=Id.run do
   let i:=choice.log2 / c.width
   let j:=choice.log2 % c.width
   let p:=cellAt c.rowLut i
   let n:=cellAt c.colLut j
   let x:=cellAt c.colLut (((rp >>> (i*c.width)) &&& c.low).log2)
   let y:=cellAt c.rowLut ((cn &&& (c.col <<< j)).log2/c.width)
   let needed:=bs.filter fun b =>
     let u:=b.wire.testBit p
     let d:=b.wire.testBit n
     let v:=b.wire.testBit x
     let e:=b.wire.testBit y
     if b.pos then (u&&(!d||!v))||(e&&!d)
     else (d&&(!u||!e))||(v&&!u)
   return some ⟨needed,p,n,y,x,high⟩
 let twice (rows cols:Nat):=uncovered &&& (rowSets c rows*c.low) &&& (rowCol c cols*c.col)
 stT (twice rise fall) fun high => if high != 0 then make true rise fall high else
   stT (twice fall rise) fun low => if low != 0 then make false fall rise low else none
def hint (m:Nat) (ws:Cu):Option Triangle:=
 let c:=atlas m
 if c.width == 0 then none else
 stT (singleMasks ws 0 0) fun one => if one == 0 then none else
 let (hits,bs):=directions c one ws 0 []
 let full:=2^(c.width*c.height)-1
 stT (full ^^^ hits) fun miss => if miss == 0 then none else
 stT (miss ^^^ (miss &&& ncuts false ws)) fun fall => if fall == 0 then none else
 stT (miss ^^^ (miss &&& ReadOnce605.backwards ws)) fun rise => if rise == 0 then none else
 selectTriangle c miss rise fall bs
end Anchor
def prune (m t nu k:Nat) (ws:Cu):Bool:=
 Nat.beq nu 1&&Nat.ble 4 k&&Nat.beq (lenW ws+1) k &&
   (match Anchor.hint m ws with | none => false | some c => Anchor.triangleOK m t ws c)
end SlackTwo

class StateCut where
 test:Nat → Nat → Nat → Nat → Cu → Bool
 sound {m t nu k ls:Nat} {ws:Cu} {zs:Cr} :
   (ws.map W.tt).Nodup →
   livePor (bopM m) (uopM m) t nu ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k → test m t nu k ws ≠ true
instance emptyStateCut:StateCut where
 test:=fun _ _ _ _ _ => false
 sound:=by simp
variable [stateCut:StateCut]
def noptF (Ag Aa Ah m60 Ae:ℕ):ℕ → ℕ → ℕ → ℕ → Cu → Bool:=
 Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → Cu → Bool)
   (fun _ _ _ ws => isGoalW Aa ws)
   (fun k ih =>
     Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → Cu → Bool)
       (fun nu _ _ ws => reach1W (!Nat.beq nu 0) Aa Ah ws)
       (fun k1 _ =>
         Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → Cu → Bool)
           (fun nu _ _ ws => reach2W (!Nat.beq nu 0) Ag Aa Ah ws)
           (fun k2 _ nu ls pz ws =>
             if ((ReadOnce605.block Ag Aa (k2+3) ws||ReadOnce605.boundary Ag Aa nu (k2+3) m60 ws||SlackTwo.prune Ag Aa nu (k2+3) ws)||stateCut.test Ag Aa nu (k2+3) ws) then false else Bool.rec (motive:=fun _ => Bool)
               (stepF Ag Aa m60 Ae (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
               (stepF0 Ag Aa m60 Ae (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
               (Nat.beq nu 0))
           k1)
       k)
lemma quad_step (Ag Aa Ah m60 Ae k nu ls pz:Nat) (ws:Cu) :
 noptF Ag Aa Ah m60 Ae (k+3) nu ls pz ws =
   (if ((ReadOnce605.block Ag Aa (k+3) ws||ReadOnce605.boundary Ag Aa nu (k+3) m60 ws||SlackTwo.prune Ag Aa nu (k+3) ws)||stateCut.test Ag Aa nu (k+3) ws) then false else
     Bool.rec (motive:=fun _ => Bool)
       (stepF Ag Aa m60 Ae (k+2) (noptF Ag Aa Ah m60 Ae (k+2) nu) (noptF Ag Aa Ah m60 Ae (k+2) (Nat.sub nu 1)) ls pz ws)
       (stepF0 Ag Aa m60 Ae (k+2) (noptF Ag Aa Ah m60 Ae (k+2) 0) ls pz ws)
       (Nat.beq nu 0)):=rfl
def rOfW (pre mid post:Cu):Cu:=pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:Cu):Cv:=
 if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if disjPair m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
lemma callChk_eq (m60:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → Cu → Bool) (ls pz:ℕ) (c:Cu) :
   callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):=by
 unfold callChk keepChk; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (ws:Cu)
   (a b:W) (sa sb pmCut:ℕ) (r post:Cu) (Aq:Bool):Cv:=
 let tt:=if Aq then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !porOk ls a.tt b.tt tt then [] else
 let x:=if Aq then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if Aq then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 Ae) Ae then [] else
 if !isFreshW Ag tt ws then [] else
 let zlo:=if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:W:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) Ad&&Nat.beq baseZ m60 then keepChk m60 false (d&&Nat.beq sz Ad) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz Ad&&Nat.beq (Nat.land pza Ae) Ae&&Nat.beq (Nat.lor baseZ sa) m60
  then keepChk m60 (d&&Nat.beq sz Ad) (d&&Nat.beq (Nat.succ sz) Ad) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz Ad&&Nat.beq (Nat.land pzb Ae) Ae&&Nat.beq (Nat.lor baseZ sb) m60
  then keepChk m60 (d&&Nat.beq sz Ad) (d&&Nat.beq (Nat.succ sz) Ad) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) Ad&&Nat.beq (Nat.land pzab Ae) Ae
  then keepChk m60 (d&&Nat.beq (Nat.succ sz) Ad) (d&&Nat.beq (Nat.succ (Nat.succ sz)) Ad) tt pzab (nw::a::b::r) else [])
def kidsBInner (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (ws:Cu) (a:W) (sa:ℕ) (pre:Cu) :
   Cu → Cu → ℕ → Cv
 | [],_,_ => []
 | b::post,mid,pmCut =>
   let sb:=wsep d b
   let r:=rOfW pre mid post
   kidsBOne Ag m60 Ae d Ad sz ls pz ws a b sa sb pmCut r post false ++
   kidsBOne Ag m60 Ae d Ad sz ls pz ws a b sa sb pmCut r post true ++
   kidsBInner Ag m60 Ae d Ad sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def kidsBOuter (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (ws:Cu):Cu → Cu → ℕ → Cv
 | [],_,_ => []
 | a::Af,pre,Ai =>
   let sa:=wsep d a
   kidsBInner Ag m60 Ae d Ad sz ls pz ws a sa pre Af [] Ai ++
   kidsBOuter Ag m60 Ae d Ad sz ls pz ws Af (a::pre) (Nat.lor Ai sa)
def kidsUOne (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (ws:Cu) (a:W) (Ai:ℕ) (r post:Cu):Cv:=
 let tt:=Nat.xor Ag a.tt
 if !porOk1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 Ae) Ae then [] else
 if !isFreshW Ag tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:W:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor Ai (ncuts d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz Ad&&Nat.beq baseZ m60
  then keepChk m60 (d&&Nat.beq sz Ad) (d&&Nat.beq (Nat.succ sz) Ad) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) Ad&&Nat.beq (Nat.land pza Ae) Ae
  then keepChk m60 (d&&Nat.beq (Nat.succ sz) Ad) (d&&Nat.beq (Nat.succ (Nat.succ sz)) Ad) tt pza (nw::a::r) else [])
def kidsU (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (ws:Cu):Cu → Cu → ℕ → Cv
 | [],_,_ => []
 | a::post,pre,Ai =>
   kidsUOne Ag m60 Ae d Ad sz ls pz ws a Ai (pre.reverse ++ post) post ++
   kidsU Ag m60 Ae d Ad sz ls pz ws post (a::pre) (Nat.lor Ai (wsep d a))
def kidsLB (Ag m60 Ae:ℕ) (nk:ℕ) (st0:St):Cv:=
 let sz:=lenW st0.ws
 let Ad:=Nat.succ nk
 if Nat.beq sz (Nat.succ Ad) then
   if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter Ag m60 Ae false Ad sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
   kidsBOuter Ag m60 Ae true Ad sz st0.ls st0.pz st0.ws st0.ws [] 0
def kidsLU (Ag m60 Ae:ℕ) (nk:ℕ) (st0:St):Cv:=
 let sz:=lenW st0.ws
 let Ad:=Nat.succ nk
 if Nat.beq sz (Nat.succ Ad) then []
 else kidsU Ag m60 Ae true Ad sz st0.ls st0.pz st0.ws st0.ws [] 0
def kidsL0 (Ag m60 Ae:ℕ) (nk:ℕ) (st0:St):Cv:=
 let sz:=lenW st0.ws
 let Ad:=Nat.succ nk
 if Nat.beq (ncuts false st0.ws) m60 then
   kidsBOuter Ag m60 Ae false Ad sz st0.ls st0.pz st0.ws st0.ws [] 0
 else []
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
   (if c=true then l else []).any f = (c&&l.any f):=by
 cases c <;> simp
lemma bOne_eq (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool)
   (ws:Cu) (a b:W) (sa sb pmCut:ℕ) (pre mid post:Cu) (Aq:Bool) :
   bOne Ag m60 Ae d Ad sz ls pz next ws a b sa sb pmCut pre mid post Aq =
     (kidsBOne Ag m60 Ae d Ad sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post Aq).any
       (fun s => next s.ls s.pz s.ws):=by
 unfold bOne kidsBOne rOfW
 simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false) = (b1&&c):=by
   intro b1 c; cases b1 <;> simp
 cases Aq <;> simp only [↓reduceIte,AF]
 · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
   · simp
   · simp only [↓reduceIte,AI,AF]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) Ae) Ae
     · simp
     · simp only [↓reduceIte,AI,AF]
       cases isFreshW Ag (Nat.land a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,AI,AF,List.any_append,Bool.or_assoc,
           if_bool_any,hd,Bool.and_assoc]
 · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
   · simp
   · simp only [↓reduceIte,AI,AF]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) Ae) Ae
     · simp
     · simp only [↓reduceIte,AI,AF]
       cases isFreshW Ag (Nat.lor a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,AI,AF,List.any_append,Bool.or_assoc,
           if_bool_any,hd,Bool.and_assoc]
lemma bInner_eq (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool)
   (ws:Cu) (a:W) (sa:ℕ) (pre:Cu) :
   ∀ Ar mid pmCut,
     bInner Ag m60 Ae d Ad sz ls pz next ws a sa pre Ar mid pmCut =
       (kidsBInner Ag m60 Ae d Ad sz ls pz ws a sa pre Ar mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
 intro Ar; induction Ar with
 | nil => intro _ _; rfl
 | cons b post ih =>
   intro mid pmCut
   change st (wsep d b) (fun sb =>
     Bool.rec (motive:=fun _ => Bool)
       (Bool.rec (motive:=fun _ => Bool) (bInner Ag m60 Ae d Ad sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
         (bOne Ag m60 Ae d Ad sz ls pz next ws a b sa sb pmCut pre mid post true))
       true
       (bOne Ag m60 Ae d Ad sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
   rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
   simp only [kidsBInner,List.any_append]
   cases (kidsBOne Ag m60 Ae d Ad sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
   cases (kidsBOne Ag m60 Ae d Ad sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
lemma bOuter_eq (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool)
   (ws:Cu) :
   ∀ Ar pre Ai,
     bOuter Ag m60 Ae d Ad sz ls pz next ws Ar pre Ai =
       (kidsBOuter Ag m60 Ae d Ad sz ls pz ws Ar pre Ai).any (fun s => next s.ls s.pz s.ws):=by
 intro Ar; induction Ar with
 | nil => intro _ _; rfl
 | cons a Af ih =>
   intro pre Ai
   change st (wsep d a) (fun sa =>
     Bool.rec (motive:=fun _ => Bool)
       (bOuter Ag m60 Ae d Ad sz ls pz next ws Af (a::pre) (Nat.lor Ai sa)) true
       (bInner Ag m60 Ae d Ad sz ls pz next ws a sa pre Af [] Ai)) = _
   rw [st_eq,brec,ih,bInner_eq]
   simp only [kidsBOuter,List.any_append]
   cases (kidsBInner Ag m60 Ae d Ad sz ls pz ws a (wsep d a) pre Af [] Ai).any (fun s => next s.ls s.pz s.ws) <;> simp
lemma uOne_eq (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool)
   (ws:Cu) (a:W) (Ai:ℕ) (pre post:Cu) :
   uOne Ag m60 Ae d Ad sz ls pz next ws a Ai pre post =
     (kidsUOne Ag m60 Ae d Ad sz ls pz ws a Ai (pre.reverse ++ post) post).any
       (fun s => next s.ls s.pz s.ws):=by
 unfold uOne kidsUOne
 simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false) = (b1&&c):=by
   intro b1 c; cases b1 <;> simp
 cases porOk1 ls a.tt (Nat.xor Ag a.tt)
 · simp
 · simp only [↓reduceIte,AI,AF]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) Ae) Ae
   · simp
   · simp only [↓reduceIte,AI,AF]
     cases isFreshW Ag (Nat.xor Ag a.tt) ws
     · simp
     · simp only [↓reduceIte,AI,AF,List.any_append,if_bool_any,hd,Bool.and_assoc]
lemma uAux_eq (Ag m60 Ae:ℕ) (d:Bool) (Ad sz ls pz:ℕ) (next:ℕ → ℕ → Cu → Bool)
   (ws:Cu) :
   ∀ Ar pre Ai,
     uAux Ag m60 Ae d Ad sz ls pz next ws Ar pre Ai =
       (kidsU Ag m60 Ae d Ad sz ls pz ws Ar pre Ai).any (fun s => next s.ls s.pz s.ws):=by
 intro Ar; induction Ar with
 | nil => intro _ _; rfl
 | cons a post ih =>
   intro pre Ai
   change Bool.rec (motive:=fun _ => Bool)
     (uAux Ag m60 Ae d Ad sz ls pz next ws post (a::pre) (Nat.lor Ai (wsep d a))) true
     (uOne Ag m60 Ae d Ad sz ls pz next ws a Ai pre post) = _
   rw [brec,ih,uOne_eq]
   simp only [kidsU,List.any_append]
   cases (kidsUOne Ag m60 Ae d Ad sz ls pz ws a Ai (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
lemma stepF_eq (Ag Aa m60 Ae:ℕ) (nk:ℕ) (At As:ℕ → ℕ → Cu → Bool) (st0:St) :
   stepF Ag Aa m60 Ae nk At As st0.ls st0.pz st0.ws =
     (isGoalW Aa st0.ws||(kidsLB Ag m60 Ae nk st0).any (fun s => At s.ls s.pz s.ws) ||
       (kidsLU Ag m60 Ae nk st0).any (fun s => As s.ls s.pz s.ws)):=by
 unfold stepF kidsLB kidsLU
 simp only [st_eq,orB_eq,brec,bOuter_eq,uAux_eq,Bool.or_assoc]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 · simp
 · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
lemma stepF0_eq (Ag Aa m60 Ae:ℕ) (nk:ℕ) (At:ℕ → ℕ → Cu → Bool) (st0:St) :
   stepF0 Ag Aa m60 Ae nk At st0.ls st0.pz st0.ws =
     (isGoalW Aa st0.ws||(kidsL0 Ag m60 Ae nk st0).any (fun s => At s.ls s.pz s.ws)):=by
 unfold stepF0 kidsL0
 simp only [st_eq,orB_eq,brec,bOuter_eq]
 congr 1
 cases Nat.beq (ncuts false st0.ws) m60 <;> simp
lemma expand_refute (Ag Aa Ah m60 Ae k nu:ℕ) (L:Cv)
   (h1:L.all (fun s => !isGoalW Aa s.ws)=true)
   (hB:((L.flatMap (if Nat.beq nu 0 then kidsL0 Ag m60 Ae (k+2) else kidsLB Ag m60 Ae (k+2))).all
     (fun s => !noptF Ag Aa Ah m60 Ae (k+2) nu s.ls s.pz s.ws))=true)
   (hU:(if Nat.beq nu 0 then true else (L.flatMap (kidsLU Ag m60 Ae (k+2))).all
     (fun s => !noptF Ag Aa Ah m60 Ae (k+2) (Nat.sub nu 1) s.ls s.pz s.ws))=true) :
   L.all (fun s => !noptF Ag Aa Ah m60 Ae (k+3) nu s.ls s.pz s.ws)=true:=by
 rw [Bp]; intro s hs
 have hng:isGoalW Aa s.ws=false:=by simpa using Bp.mp h1 s hs
 rw [quad_step]
 by_cases hcut:((ReadOnce605.block Ag Aa (k+3) s.ws||ReadOnce605.boundary Ag Aa nu (k+3) m60 s.ws||SlackTwo.prune Ag Aa nu (k+3) s.ws)||stateCut.test Ag Aa nu (k+3) s.ws)=true
 · simp [hcut]
 rw [if_neg hcut]
 cases hnu:Nat.beq nu 0
 · simp only [AG]
   rw [stepF_eq,hng,Bool.false_or]
   cases hb:(kidsLB Ag m60 Ae (k+2) s).any (fun c => noptF Ag Aa Ah m60 Ae (k+2) nu c.ls c.pz c.ws)
   · cases hu:(kidsLU Ag m60 Ae (k+2) s).any (fun c => noptF Ag Aa Ah m60 Ae (k+2) (Nat.sub nu 1) c.ls c.pz c.ws)
     · rfl
     · exfalso
       obtain ⟨c,hc,hnc⟩:=Bq.mp hu
       simp only [hnu,AF,↓reduceIte] at hU
       have hm:c ∈ L.flatMap (kidsLU Ag m60 Ae (k+2)):=BG.mpr ⟨s,hs,hc⟩
       have hce:=Bp.mp hU c hm
       change (!noptF Ag Aa Ah m60 Ae (k+2) (Nat.sub nu 1) c.ls c.pz c.ws)=true at hce
       rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
       simp [hnc] at hce
   · exfalso
     obtain ⟨c,hc,hnc⟩:=Bq.mp hb
     simp only [hnu,AF,↓reduceIte] at hB
     have hm:c ∈ L.flatMap (kidsLB Ag m60 Ae (k+2)):=BG.mpr ⟨s,hs,hc⟩
     have:=Bp.mp hB c hm
     simp [hnc] at this
 · simp only [AG]
   rw [stepF0_eq,hng,Bool.false_or]
   cases h:(kidsL0 Ag m60 Ae (k+2) s).any (fun c => noptF Ag Aa Ah m60 Ae (k+2) 0 c.ls c.pz c.ws)
   · rfl
   · exfalso
     obtain ⟨c,hc,hnc⟩:=Bq.mp h
     simp only [hnu,↓reduceIte] at hB
     have hm:c ∈ L.flatMap (kidsL0 Ag m60 Ae (k+2)):=BG.mpr ⟨s,hs,hc⟩
     have:=Bp.mp hB c hm
     have hnu0:nu=0:=BQ.mp hnu
     simp [hnu0,hnc] at this
def sumC (ws:Cu):ℕ:=
 List.rec (motive:=fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 Ae Aj k:ℕ) (l:Cu):Bool:=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub Aj (sumC l)) Ae) Ae &&
 Nat.beq (ncuts (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
variable [stateCut:StateCut]
def bitLane (x L:ℕ) (P:ℕ → Prop):Prop:=
 x < 64 ^ L ∧ ∀ l < L,laneVal x l ≤ 1 ∧ (laneVal x l=1 → P l)
structure WWF (M:ℕ) (Ab:Co) (Ac:Co) (w:W):Prop where
 sub:w.tt &&& M = w.tt
 hlo:w.lo = loOf Ab w.tt
 hhi:w.hi = hiOf Ab w.tt
 hs1:w.s1 = w.lo ^^^ w.hi
 hs0:w.s0 = w.lo &&& w.s1
 ha:bitLane w.a Ac.length (fun l => w.tt &&& (Ac.getD l (0,0)).1=0)
 hb:bitLane w.b Ac.length (fun l => w.tt &&& (Ac.getD l (0,0)).1 = (Ac.getD l (0,0)).1)
 hc:w.c = w.a ||| w.b
lemma WWF_c_bitLane {M:ℕ} {Ab:Co} {Ac:Co} {w:W}
   (hw:WWF M Ab Ac w) :
   bitLane w.c Ac.length (fun l => isFlatOn (Ac.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1,fun l hl => ?_⟩
 rw [hw.hc,laneVal_lor]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=bit01_or ha1 hb1
 refine ⟨h1,fun he => (isFlatOn_iff _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 · exact Or.inl (haP ha)
 · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {Ab:Co} {Ac:Co} {w:W}
   (hw:WWF M Ab Ac w) (r:ℕ) :
   w.s0.testBit r = if h:r < Ab.length then (w.tt.testBit Ab[r].1&&!w.tt.testBit Ab[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Cf,Ck,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 · cases w.tt.testBit Ab[r].1 <;> cases w.tt.testBit Ab[r].2 <;> rfl
 · rfl
lemma WWF_testBit_sA {M:ℕ} {Ab:Co} {Ac:Co} {w:W}
   (hw:WWF M Ab Ac w) (r:ℕ) :
   (w.hi &&& w.s1).testBit r = if h:r < Ab.length then (!w.tt.testBit Ab[r].1&&w.tt.testBit Ab[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Cf,Ck,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 · cases w.tt.testBit Ab[r].1 <;> cases w.tt.testBit Ab[r].2 <;> rfl
 · rfl
lemma WWF_testBit_s1 {M:ℕ} {Ab:Co} {Ac:Co} {w:W}
   (hw:WWF M Ab Ac w) (r:ℕ) :
   w.s1.testBit r = if h:r < Ab.length then (w.tt.testBit Ab[r].1 != w.tt.testBit Ab[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Ck,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 · cases w.tt.testBit Ab[r].1 <;> cases w.tt.testBit Ab[r].2 <;> rfl
 · rfl
lemma WWF_and {M:ℕ} {Ab:Co} {Ac:Co} {a b:W}
   (ha:WWF M Ab Ac a) (hb:WWF M Ab Ac b) :
   let tt:=a.tt &&& b.tt
   let lo:=a.lo &&& b.lo
   let hi:=a.hi &&& b.hi
   let s1:=lo ^^^ hi
   let s0:=lo &&& s1
   let xa:=a.a ||| b.a
   let xb:=a.b &&& b.b
   WWF M Ab Ac ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [restrict_and,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,loOf_and]
 · rw [ha.hhi,hb.hhi,hiOf_and]
 · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1,fun l hl => ?_⟩
   rw [laneVal_lor]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=bit01_or u1 v1
   refine ⟨h1,fun he => ?_⟩
   dsimp only; rw [restrict_and]
   rcases h2 he with h | h
   · rw [uP h,Nat.zero_and]
   · rw [vP h,Nat.and_zero]
 · refine ⟨lt_64_pow_land_left ha.hb.1,fun l hl => ?_⟩
   rw [laneVal_land]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=bit01_and u1 v1
   refine ⟨h1,fun he => ?_⟩
   dsimp only; rw [restrict_and,uP (h2 he).1,vP (h2 he).2,BP]
lemma WWF_or {M:ℕ} {Ab:Co} {Ac:Co} {a b:W}
   (ha:WWF M Ab Ac a) (hb:WWF M Ab Ac b) :
   let tt:=a.tt ||| b.tt
   let lo:=a.lo ||| b.lo
   let hi:=a.hi ||| b.hi
   let s1:=lo ^^^ hi
   let s0:=lo &&& s1
   let xa:=a.a &&& b.a
   let xb:=a.b ||| b.b
   WWF M Ab Ac ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [restrict_or,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,loOf_or]
 · rw [ha.hhi,hb.hhi,hiOf_or]
 · refine ⟨lt_64_pow_land_left ha.ha.1,fun l hl => ?_⟩
   rw [laneVal_land]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=bit01_and u1 v1
   refine ⟨h1,fun he => ?_⟩
   dsimp only; rw [restrict_or,uP (h2 he).1,vP (h2 he).2]; rfl
 · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1,fun l hl => ?_⟩
   rw [laneVal_lor]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=bit01_or u1 v1
   refine ⟨h1,fun he => ?_⟩
   dsimp only; rw [restrict_or]
   rcases h2 he with h | h
   · rw [uP h,BZ,lor_M_of_sub (by rw [BN,BP])]
   · rw [vP h,lor_M_of_sub (by rw [BN,BP])]
lemma WWF_not {M:ℕ} {Ab:Co} {Ac:Co} {a:W}
   (hM_p:∀ pq ∈ Ab,M.testBit pq.1=true ∧ M.testBit pq.2=true)
   (hL_sub:∀ p ∈ Ac,p.1 &&& M = p.1)
   (ha:WWF M Ab Ac a) :
   let m60:=2 ^ Ab.length - 1
   let lo:=m60 ^^^ a.lo
   let hi:=m60 ^^^ a.hi
   WWF M Ab Ac ⟨M ^^^ a.tt,lo,hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · apply BT; intro r
   have hsub:=congrArg (fun n => n.testBit r) ha.sub
   simp only [Cf,Ck] at hsub ⊢
   revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
 · rw [ha.hlo,loOf_xor (fun pq h => (hM_p pq h).1)]
 · rw [ha.hhi,hiOf_xor (fun pq h => (hM_p pq h).2)]
 · rw [ha.hs1]
   apply BT; intro r
   simp only [Ck]
   cases (2 ^ Ab.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 · rw [ha.hs1,ha.hlo,ha.hhi]
   apply BT; intro r
   simp only [Cf,Ck,Cj,testBit_loOf,testBit_hiOf]
   by_cases hr:r < Ab.length
   · simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit Ab[r].1 <;> cases a.tt.testBit Ab[r].2 <;> rfl
   · simp [hr]
 · refine ⟨ha.hb.1,fun l hl => ?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he => ?_⟩
   have Ax:Ac.getD l (0,0) ∈ Ac:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact Bz hl
   dsimp only; rw [restrict_xor (hL_sub _ Ax),hP he,Cm]
 · refine ⟨ha.ha.1,fun l hl => ?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he => ?_⟩
   have Ax:Ac.getD l (0,0) ∈ Ac:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact Bz hl
   dsimp only; rw [restrict_xor (hL_sub _ Ax),hP he,Nat.xor_zero]
 · rw [ha.hc,BZ]
lemma flat_binary_closed {M:ℕ} {Ab:Co} {Ac:Co} {a b:W}
   (ha:WWF M Ab Ac a) (hb:WWF M Ab Ac b) (Aq:Bool) :
   ∀ l < Ac.length,
     let za:=if Aq then a.a &&& b.a else a.a ||| b.a
     let zb:=if Aq then a.b ||| b.b else a.b &&& b.b
     let zc:=za ||| zb
     laneVal (a.c &&& b.c) l ≤ laneVal zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases Aq <;> simp only [↓reduceIte,AF,laneVal_land,laneVal_lor]
 · exact bit01_closed_and h1 h2 h3 h4
 · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
   (hd:z.testBit p ≠ z.testBit q) :
   a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:=by
 simp only [bopM,Ba,Bc,Bf] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
   simp only [Cf,Cg] <;>
   cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
   (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p ≠ z.testBit q) :
   a.testBit p ≠ a.testBit q:=by
 simp only [uopM,Ba,Bf] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd; simp only [Ck,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
   (hd:z.testBit p=true ∧ z.testBit q=false) :
   (a.testBit p=true ∧ a.testBit q=false) ∨ (b.testBit p=true ∧ b.testBit q=false):=by
 simp only [bopM,Ba,Bc,Bf] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
   simp only [Cf,Cg] <;>
   cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
   (hd:z.testBit p=false ∧ z.testBit q=true) :
   (a.testBit p=false ∧ a.testBit q=true) ∨ (b.testBit p=false ∧ b.testBit q=true):=by
 simp only [bopM,Ba,Bc,Bf] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
   simp only [Cf,Cg] <;>
   cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M Aa:ℕ} {Ab:Co} {Ac:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   {nu:ℕ} {zs:Cq} {ws:Cu} (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (h:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset) :
   ncuts true ws=2 ^ Ab.length - 1:=by
 apply BT; intro r
 rw [testBit_ncuts,Cj]
 by_cases hr:r < Ab.length
 · simp only [hr,decide_true,Bq]
   have hpr:=hp _ (Bz hr)
   have hgd:Aa.testBit Ab[r].1 ≠ Aa.testBit Ab[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=liveTrace_separates (fun w => w.testBit Ab[r].1 ≠ w.testBit Ab[r].2)
     hgd (bopM_sep M Ab[r].1 Ab[r].2) (uopM_sep M Ab[r].1 Ab[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hd]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w => (wsep true w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=Bq.mp h1
     change w.s1.testBit r=true at hwr
     rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M Aa:ℕ} {Ab:Co} {Ac:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   {nu k:ℕ} {zs:Cq} {ws:Cu} (Ak:(ws.map W.tt).Nodup)
   (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (h:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset)
   (An:zs.length ≤ k) (hc:ws.length = k+1) :
   ncuts false ws=2 ^ Ab.length - 1:=by
 have hcard_le:=liveTrace_card h
 rw [BL Ak,BA,hc] at hcard_le
 have hzeq:zs.length = k:=by omega
 apply BT; intro r
 rw [testBit_ncuts,Cj]
 by_cases hr:r < Ab.length
 · simp only [hr,decide_true,Bq]
   have hpr:=hp _ (Bz hr)
   have hgd:Aa.testBit Ab[r].1=true ∧ Aa.testBit Ab[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=liveTrace_tight (fun w => w.testBit Ab[r].1=true ∧ w.testBit Ab[r].2=false)
     hgd (bopM_mon M Ab[r].1 Ab[r].2) h (by rw [BL Ak,BA,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [WWF_testBit_s0 (hwf w hw)]; simp [hr,hd.1,hd.2]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w => (wsep false w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=Bq.mp h1
     change w.s0.testBit r=true at hwr
     rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live_zero {M Aa:ℕ} {Ab:Co} {Ac:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   {zs:Cq} {ws:Cu} (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (h:liveTrace (bopM M) (uopM M) Aa 0 zs (ws.map W.tt).toFinset) :
   ncuts false ws=2 ^ Ab.length - 1:=by
 apply BT; intro r
 rw [testBit_ncuts,Cj]
 by_cases hr:r < Ab.length
 · simp only [hr,decide_true,Bq]
   have hpr:=hp _ (Bz hr)
   have hgd:Aa.testBit Ab[r].1=true ∧ Aa.testBit Ab[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=liveTrace_zero_separates (fun w => w.testBit Ab[r].1=true ∧ w.testBit Ab[r].2=false)
     hgd (bopM_mon M Ab[r].1 Ab[r].2) h
   obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [WWF_testBit_s0 (hwf w hw)]; simp [hr,hd.1,hd.2]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w => (wsep false w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=Bq.mp h1
     change w.s0.testBit r=true at hwr
     rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
lemma liveTrace_slack1_split {M Aa:ℕ} {Ab:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false) :
   ∀ {nu:ℕ} (zs:Cq) (s:Cs),liveTrace (bopM M) (uopM M) Aa nu zs s → s.card = zs.length →
   ∃ R S:Cs,R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
     ∀ r (hr:r < Ab.length),
       (∃ w ∈ R,w.testBit Ab[r].1=true ∧ w.testBit Ab[r].2=false) ∨
       (∃ w ∈ S,w.testBit Ab[r].1=false ∧ w.testBit Ab[r].2=true):=by
 intro nu zs; induction zs generalizing nu with
 | nil => intro s h hc; change s = {Aa} at h; simp [h] at hc
 | cons z zs ih =>
   intro s htr hc
   rcases htr with ⟨s',isU,⟨A,Af,hok,hout,hs,rfl⟩,htl⟩
   have hzr:z ∉ Af:=fun hm => hout (hs ▸ Bj _ hm)
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,hab,rfl,hz⟩
     have htcard:=liveTrace_card htl; rw [AM hzr] at htcard
     have hs':s = insert a (insert b Af):=by rw [hs]; ext x; simp
     by_cases hreuse:a ∈ Af ∨ b ∈ Af
     · have hrc:Af.card ≥ zs.length:=by
         rw [hs'] at hc; simp only [List.length_cons] at hc
         rcases hreuse with ha' | hb'
         · rw [AV,AW ha'] at hc
           have:=AL b Af; omega
         · rw [AW hb'] at hc
           have:=AL a Af; omega
       have ht_eq:(insert z Af).card = zs.length+1:=by
         rw [AM hzr]; omega
       refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
       have hpr:=hp _ (Bz hr)
       obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w => w.testBit Ab[r].1=true ∧ w.testBit Ab[r].2=false)
         ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M Ab[r].1 Ab[r].2) htl ht_eq
       rcases Bc.mp hw with rfl | hw'
       · rcases bopM_mon M Ab[r].1 Ab[r].2 a b w hz hd with h1 | h2
         · exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
         · exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
       · exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
     · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:=hreuse
       have hsc:s.card = Af.card+2:=by
         rw [hs',AM (by simp [hab,ha_nr]),AM hb_nr]
       have ht_eq:(insert z Af).card = zs.length:=by
         rw [AM hzr]; simp only [List.length_cons] at hc; omega
       obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z Af) htl ht_eq
       have hsubR:R'.erase z ⊆ Af:=fun u hu =>
         (Bc.mp (hR' (AZ.mp hu).2)).resolve_left (AZ.mp hu).1
       have hsubS:S'.erase z ⊆ Af:=fun u hu =>
         (Bc.mp (hS' (AZ.mp hu).2)).resolve_left (AZ.mp hu).1
       by_cases hzR:z ∈ R'
       · have hzS:z ∉ S':=AQ.mp hdisj hzR
         have hSrest:S' ⊆ Af:=fun u hu => (Bc.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
         refine ⟨insert a (insert b (R'.erase z)),S',
           hs' ▸ AY a (AY b hsubR),
           hSrest.trans (fun u hu => hs' ▸ by simp [hu]),?_,fun r hr => ?_⟩
         · rw [AQ]; intro u hu huS
           rcases Bc.mp hu with rfl | hu1
           · exact ha_nr (hSrest huS)
           · rcases Bc.mp hu1 with rfl | hu2
             · exact hb_nr (hSrest huS)
             · exact AQ.mp hdisj (AZ.mp hu2).2 huS
         · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
           · by_cases hwz:w = z
             · subst hwz
               rcases bopM_mon M Ab[r].1 Ab[r].2 a b w hz hw0 with h1 | h2
               · exact Or.inl ⟨a,by simp,h1⟩
               · exact Or.inl ⟨b,by simp,h2⟩
             · exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
           · exact Or.inr ⟨w,hw,hwA⟩
       · by_cases hzS:z ∈ S'
         · have hRrest:R' ⊆ Af:=fun u hu => (Bc.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
           refine ⟨R',insert a (insert b (S'.erase z)),
             hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
             hs' ▸ AY a (AY b hsubS),?_,fun r hr => ?_⟩
           · rw [AR]; intro u hu huR
             rcases Bc.mp hu with rfl | hu1
             · exact ha_nr (hRrest huR)
             · rcases Bc.mp hu1 with rfl | hu2
               · exact hb_nr (hRrest huR)
               · exact AR.mp hdisj (AZ.mp hu2).2 huR
           · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
             · exact Or.inl ⟨w,hw,hw0⟩
             · by_cases hwz:w = z
               · subst hwz
                 rcases bopM_anti M Ab[r].1 Ab[r].2 a b w hz hwA with h1 | h2
                 · exact Or.inr ⟨a,by simp,h1⟩
                 · exact Or.inr ⟨b,by simp,h2⟩
               · exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
         · have hRrest:R' ⊆ Af:=fun u hu => (Bc.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
           have hSrest:S' ⊆ Af:=fun u hu => (Bc.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
           exact ⟨R',S',hRrest.trans (fun u hu => hs' ▸ by simp [hu]),hSrest.trans (fun u hu => hs' ▸ by simp [hu]),hdisj,hcov⟩
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,hz⟩
     rcases htl with ⟨nu',_,htl'⟩
     have htcard:=liveTrace_card htl'; rw [AM hzr] at htcard
     have hs':s = insert a Af:=by rw [hs]; ext x; simp
     have ha_nr:a ∉ Af:=by
       intro hm; rw [hs',AW hm] at hc; simp only [List.length_cons] at hc; omega
     have hsc:s.card = Af.card+1:=by rw [hs',AM ha_nr]
     have ht_eq:(insert z Af).card = zs.length+1:=by
       rw [AM hzr]; simp only [List.length_cons] at hc; omega
     have hzeq:z = M ^^^ a:=Bf.mp (Ba.mp hz).1
     refine ⟨Af,{a},fun u hu => hs' ▸ by simp [hu],Bl.mpr (hs' ▸ by simp),
       Finset.disjoint_singleton_right.mpr ha_nr,fun r hr => ?_⟩
     have hpr:=hp _ (Bz hr)
     obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w => w.testBit Ab[r].1=true ∧ w.testBit Ab[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M Ab[r].1 Ab[r].2) htl' ht_eq
     rcases Bc.mp hw with rfl | hw'
     · right; refine ⟨a,Bg _,?_⟩
       rw [hzeq,Ck,Ck,hpr.1,hpr.2.2.1] at hd
       cases ha1:a.testBit Ab[r].1 <;> cases ha2:a.testBit Ab[r].2 <;> simp_all
     · exact Or.inl ⟨w,hw',hd⟩
lemma suf_eq_m60 {M:ℕ} {Ab:Co} {Ac:Co}
   (Af:Cu) (hwf:∀ w ∈ Af,WWF M Ab Ac w)
   (R S:Cs) (r0 sA:ℕ)
   (hR:R ⊆ (Af.map W.tt).toFinset) (hS:S ⊆ (Af.map W.tt).toFinset)
   (hcov:∀ r (hr:r < Ab.length),r0.testBit r=true ∨ sA.testBit r=true ∨
     (∃ u ∈ R,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
     (∃ u ∈ S,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true))
   (hhi:∀ r,Ab.length ≤ r → r0.testBit r=false ∧ sA.testBit r=false) :
   Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true Af)) (2 ^ Ab.length - 1)=true:=by
 rw [BQ,lor_eq,lor_eq]
 apply BT; intro r
 rw [Cg,Cg,testBit_ncuts,Cj]
 by_cases hr:r < Ab.length
 · simp only [hr,decide_true,AJ]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   · exact Or.inl (Or.inl h1)
   · exact Or.inl (Or.inr h2)
   · right; rw [Bq]
     obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
   · right; rw [Bq]
     obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
 · simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (BU hr)
   have h3:Af.any (fun w => (wsep true w).testBit r)=false:=by
     cases hq:Af.any (fun w => (wsep true w).testBit r)
     · rfl
     · exfalso; obtain ⟨w,hw,hwr⟩:=Bq.mp hq
       change w.s1.testBit r=true at hwr
       rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
   simp [h1,h2,h3]
lemma disjPairGo_of_split {M:ℕ} {Ab:Co} {Ac:Co} :
   ∀ (ws:Cu),(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M Ab Ac w) →
   ∀ (R S:Cs) (r0 sA:ℕ),
     R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
     (∀ r (hr:r < Ab.length),r0.testBit r=true ∨ sA.testBit r=true ∨
       (∃ u ∈ R,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
       (∃ u ∈ S,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true)) →
     (∀ r,Ab.length ≤ r → r0.testBit r=false ∧ sA.testBit r=false) →
     disjPairGo (2 ^ Ab.length - 1) ws r0 sA=true:=by
 intro ws; induction ws with
 | nil =>
   intro _ _ R S r0 sA hR hS _ hcov hhi
   have hR0:R = ∅:=Finset.subset_empty.mp (by simpa using hR)
   have hS0:S = ∅:=Finset.subset_empty.mp (by simpa using hS)
   subst hR0 hS0
   change Nat.beq (Nat.lor r0 sA) (2 ^ Ab.length - 1)=true
   rw [BQ,lor_eq]; apply BT; intro r
   rw [Cg,Cj]
   by_cases hr:r < Ab.length
   · simp only [hr,decide_true,AJ]
     rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
     · exact Or.inl h1
     · exact Or.inr h2
     · simp at hw
     · simp at hw
   · simp only [hr,decide_false]
     have ⟨h1,h2⟩:=hhi r (BU hr); simp [h1,h2]
 | cons w Af ih =>
   intro Ak hwf R S r0 sA hR hS hdisj hcov hhi
   have Ak':w.tt ∉ Af.map W.tt ∧ (Af.map W.tt).Nodup:=BK.mp Ak
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x ∈ Af,WWF M Ab Ac x:=fun x hx => hwf x (BD _ hx)
   change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true Af) (fun suf =>
     fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
       Bool.rec (Bool.rec (orB
         (Bool.rec false (disjPairGo (2 ^ Ab.length - 1) Af r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Ab.length - 1)))
         (Bool.rec false (disjPairGo (2 ^ Ab.length - 1) Af r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Ab.length - 1))))
         (Bool.rec false (disjPairGo (2 ^ Ab.length - 1) Af r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Ab.length - 1)))
         (Nat.beq s1 sA))
         (Bool.rec false (disjPairGo (2 ^ Ab.length - 1) Af r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Ab.length - 1)))
         (Nat.beq r1 r0))))
       true (Nat.beq (Nat.lor r0 sA) (2 ^ Ab.length - 1))))) r0 sA=true
   simp only [stT_eq,st_eq,brec]
   by_cases hdone:Nat.beq (Nat.lor r0 sA) (2 ^ Ab.length - 1)=true
   · simp only [hdone,↓reduceIte]
   · simp only [hdone,AF,↓reduceIte]
     have hsub_er:∀ (A:Cs),A ⊆ ((w::Af).map W.tt).toFinset → A.erase w.tt ⊆ (Af.map W.tt).toFinset:=by
       intro A hA u hu
       have hu':=AZ.mp hu
       have hm:=BJ.mp (hA hu'.2)
       exact BJ.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
     have hhi_r1:∀ r,Ab.length ≤ r → (Nat.lor r0 w.s0).testBit r=false ∧ sA.testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < Ab.length:=by omega
       rw [lor_eq,Cg,WWF_testBit_s0 hwf_w]; simp [h1,h2,hlt]
     have hhi_s1:∀ r,Ab.length ≤ r → r0.testBit r=false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < Ab.length:=by omega
       rw [lor_eq,Cg,land_eq,WWF_testBit_sA hwf_w]; simp [h1,h2,hlt]
     have hcov_R:w.tt ∉ S → ∀ r (hr:r < Ab.length),(Nat.lor r0 w.s0).testBit r=true ∨ sA.testBit r=true ∨
         (∃ u ∈ R.erase w.tt,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
         (∃ u ∈ S,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true):=by
       intro hwS r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; rw [lor_eq,Cg,h1]; rfl
       · right; left; exact h2
       · by_cases huw:u = w.tt
         · subst huw; left; rw [lor_eq,Cg,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
         · right; right; left; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
       · right; right; right; exact ⟨u,hu,hu1,hu2⟩
     have hcov_S:w.tt ∉ R → ∀ r (hr:r < Ab.length),r0.testBit r=true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true ∨
         (∃ u ∈ R,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
         (∃ u ∈ S.erase w.tt,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true):=by
       intro hwR r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; exact h1
       · right; left; rw [lor_eq,Cg,h2]; rfl
       · right; right; left; exact ⟨u,hu,hu1,hu2⟩
       · by_cases huw:u = w.tt
         · subst huw; right; left; rw [lor_eq,Cg,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
         · right; right; right; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
     by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0=true
     · simp only [hr1,↓reduceIte]
       have heq_r:Nat.lor r0 w.s0 = r0:=BQ.mp hr1
       have hcov':∀ r (hr:r < Ab.length),r0.testBit r=true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true ∨
           (∃ u ∈ R.erase w.tt,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
           (∃ u ∈ S.erase w.tt,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         · left; exact h1
         · right; left; rw [lor_eq,Cg,h2]; rfl
         · by_cases huw:u = w.tt
           · subst huw; left; rw [← heq_r,lor_eq,Cg,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
           · right; right; left; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
         · by_cases huw:u = w.tt
           · subst huw; right; left; rw [lor_eq,Cg,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
           · right; right; right; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
       have hsuf:=suf_eq_m60 Af hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
       simp only [hsuf,↓reduceIte]
       exact ih Ak'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (AS _ _) (AS _ _)) hcov' hhi_s1
     · simp only [hr1,AF,↓reduceIte]
       by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
       · simp only [hs1,↓reduceIte]
         have heq_s:Nat.lor sA (Nat.land w.hi w.s1) = sA:=BQ.mp hs1
         have hcov':∀ r (hr:r < Ab.length),(Nat.lor r0 w.s0).testBit r=true ∨ sA.testBit r=true ∨
             (∃ u ∈ R.erase w.tt,u.testBit Ab[r].1=true ∧ u.testBit Ab[r].2=false) ∨
             (∃ u ∈ S.erase w.tt,u.testBit Ab[r].1=false ∧ u.testBit Ab[r].2=true):=by
           intro r hr
           rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
           · left; rw [lor_eq,Cg,h1]; rfl
           · right; left; exact h2
           · by_cases huw:u = w.tt
             · subst huw; left; rw [lor_eq,Cg,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
             · right; right; left; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
           · by_cases huw:u = w.tt
             · subst huw; right; left; rw [← heq_s,lor_eq,Cg,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
             · right; right; right; exact ⟨u,AZ.mpr ⟨huw,hu⟩,hu1,hu2⟩
         have hsuf:=suf_eq_m60 Af hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
         simp only [hsuf,↓reduceIte]
         exact ih Ak'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) (hdisj.mono (AS _ _) (AS _ _)) hcov' hhi_r1
       · simp only [hs1,AF,↓reduceIte,orB_eq,AJ]
         by_cases hwS:w.tt ∈ S
         · right
           have hwR:w.tt ∉ R:=AR.mp hdisj hwS
           have hRrest:R ⊆ (Af.map W.tt).toFinset:=fun u hu =>
             BJ.mpr ((List.mem_cons.mp (BJ.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
           have hsuf:=suf_eq_m60 Af hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
           simp only [hsuf,↓reduceIte]
           exact ih Ak'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
             hRrest (hsub_er S hS) (hdisj.mono_right (AS _ _)) (hcov_S hwR) hhi_s1
         · left
           have hSrest:S ⊆ (Af.map W.tt).toFinset:=fun u hu =>
             BJ.mpr ((List.mem_cons.mp (BJ.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
           have hsuf:=suf_eq_m60 Af hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
           simp only [hsuf,↓reduceIte]
           exact ih Ak'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
             (hsub_er R hR) hSrest (hdisj.mono_left (AS _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M Aa:ℕ} {Ab:Co} {Ac:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   {nu k:ℕ} {zs:Cq} {ws:Cu} (Ak:(ws.map W.tt).Nodup)
   (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (h:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset)
   (An:zs.length ≤ k) (hc:ws.length = k) :
   disjPair (2 ^ Ab.length - 1) ws=true:=by
 unfold disjPair; rw [brec]
 by_cases h0:Nat.beq (ncuts false ws) (2 ^ Ab.length - 1)=true
 · simp only [h0,↓reduceIte]
 · simp only [h0,AF,↓reduceIte]
   have hcard_le:=liveTrace_card h
   rw [BL Ak,BA,hc] at hcard_le
   by_cases htight:zs.length+1 = k
   · exfalso
     have hcut0:=ncuts0_of_live hp Ak hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   · have hzeq:zs.length = k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
       liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [BL Ak,BA,hc,hzeq])
     exact disjPairGo_of_split ws Ak hwf R S 0 0 hR hS hdisj
       (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
lemma reach1W_complete {M Aa:ℕ} {nu:ℕ} {zs:Cq} {ws:Cu}
   (Ak:(ws.map W.tt).Nodup)
   (h:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset) (An:zs.length ≤ 1) :
   reach1W (!Nat.beq nu 0) Aa (M ^^^ Aa) ws=true:=by
 cases zs with
 | nil =>
   obtain ⟨a,rfl,ha⟩:=singleton_list_map Ak h
   simp [reach1W,orB_eq,ha]
 | cons z zs =>
   have hz0:zs = []:=Bu (by simp only [List.length_cons] at An; omega)
   subst hz0
   rcases h with ⟨s',isU,⟨A,Af,hok,hout,hs,rfl⟩,htl⟩
   have htl':insert z Af = {Aa}:=by
     cases isU
     · exact htl
     · rcases htl with ⟨_,_,htl'⟩; exact htl'
   have hzr:z ∉ Af:=fun hm => hout (hs ▸ Bj _ hm)
   have hr0:Af = ∅:=by
     have hc:=congrArg Finset.card htl'
     rw [AM hzr,AO] at hc
     exact Finset.card_eq_zero.mp (by omega)
   subst hr0
   have hzg:z = Aa:=Finset.singleton_injective (by simpa using htl')
   subst hzg
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,hab,rfl,hz⟩
     have hs':(ws.map W.tt).toFinset = {a,b}:=by simpa using hs
     have hlen:ws.length=2:=by
       rw [← BA W.tt,← BL Ak,hs',AN hab]
     match ws,hlen,hs' with
     | [x,y],_,hs' =>
       have hxy_fs:({x.tt,y.tt}:Cs) = {a,b}:=by simpa using hs'
       have hxy:(x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):=by
         have hx:x.tt ∈ ({a,b}:Cs):=hxy_fs ▸ by simp
         have hy:y.tt ∈ ({a,b}:Cs):=hxy_fs ▸ by simp
         simp only [Bc,Bf] at hx hy
         have hne:x.tt ≠ y.tt:=by simpa using (BK.mp Ak).1
         rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
           first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
       simp only [bopM,Ba,Bc,Bf] at hz
       rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2,← he]
       · rcases hz.1 with he | he
         · simp only [reach1W,orB_eq,AJ,BQ,land_eq]; left; rw [h1,h2,BO,← he]
         · simp only [reach1W,orB_eq,AJ,BQ,lor_eq]; right; rw [h1,h2,BZ,← he]
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,hz⟩
     rcases htl with ⟨nu',rfl,_⟩
     have hnu_pos:Nat.beq (nu'+1) 0=false:=rfl
     have hs':(ws.map W.tt).toFinset = {a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=singleton_list_map Ak hs'
     simp only [uopM,Ba,Bf] at hz
     have hae:a = M ^^^ z:=by
       have:=congrArg (M ^^^ ·) hz.1; simpa [← Cl] using this.symm
     simp [reach1W,orB_eq,hnu_pos,hx,hae]
lemma reach2W_complete {M Aa:ℕ} {nu:ℕ} {zs:Cq} {ws:Cu}
   (Ak:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws,w.tt &&& M = w.tt) (ht0:Aa ≠ 0) (ht1:Aa ≠ M)
   (h:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset) (An:zs.length ≤ 2) :
   reach2W (!Nat.beq nu 0) M Aa (M ^^^ Aa) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a &&& M = a → (M ^^^ a) &&& a=0 ∧ (M ^^^ a) ||| a = M:=by
   intro a ha; constructor
   · apply BT; intro r
     have hr:=congrArg (fun n => n.testBit r) ha
     simp only [Cf,Ck,Nat.zero_testBit] at hr ⊢
     revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
   · apply BT; intro r
     have hr:=congrArg (fun n => n.testBit r) ha
     simp only [Cf,Cg,Ck] at hr ⊢
     revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 · have hr1:=reach1W_complete Ak h h1
   cases ws with
   | nil => simp [reach1W] at hr1
   | cons a t =>
     cases t with
     | nil => simpa [reach2W,reach1W] using hr1
     | cons b t2 =>
       cases t2 with
       | nil =>
         simp only [reach1W,orB_eq,AJ,BQ] at hr1
         simp only [reach2W,st_eq,orB_eq,AJ,BQ]
         rcases hr1 with h | h
         · right; right; left; exact h
         · right; right; right; left; exact h
       | cons _ _ => simp [reach1W] at hr1
 · have hlen2:zs.length=2:=by omega
   have hcard_ws:=liveTrace_card h
   rw [BL Ak,BA,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
     rcases h with ⟨s1,u1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,htl1⟩
     obtain ⟨nu1,hnu1,s2,u2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl2⟩ :
         ∃ nu1,(if u1 then nu = nu1+1 else nu1 = nu) ∧
           ∃ s2 u2,liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
             (if u2 then ∃ nu2,nu1 = nu2+1 ∧ s2 = {Aa} else s2 = {Aa}):=by
       cases u1
       · rcases htl1 with ⟨s2,u2,hs2,htl2⟩
         cases u2
         · exact ⟨nu,rfl,s2,false,hs2,htl2⟩
         · rcases htl2 with ⟨nu2,rfl,htl2'⟩; exact ⟨nu2+1,rfl,s2,true,hs2,nu2,rfl,htl2'⟩
       · rcases htl1 with ⟨nu1,rfl,s2,u2,hs2,htl2⟩
         exact ⟨nu1,rfl,s2,u2,hs2,htl2⟩
     have htl:insert z2 rest2 = {Aa}:=by
       cases u2
       · exact htl2
       · rcases htl2 with ⟨_,_,htl'⟩; exact htl'
     have hzr2:z2 ∉ rest2:=fun hm => hout2 (hs1 ▸ Bj _ hm)
     have hr20:rest2 = ∅:=by
       have hc:=congrArg Finset.card htl
       rw [AM hzr2,AO] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr20
     have hz2g:z2 = Aa:=Finset.singleton_injective (by simpa using htl)
     subst z2
     have hs1':insert z1 rest1 = A2:=by simpa using hs1
     have hzr1:z1 ∉ rest1:=fun hm => hout1 (hs0 ▸ Bj _ hm)
     have hws_ne:ws ≠ []:=by
       intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
       cases u1
       · simp only [Au,AF,↓reduceIte] at hok1
         rcases hok1 with ⟨a,_,_,rfl,_⟩
         exact absurd (hs0 ▸ Bi _ (by simp):a ∈ (∅:Cs)) (Finset.notMem_empty a)
       · simp only [Au,↓reduceIte] at hok1
         rcases hok1 with ⟨a,rfl,_⟩
         exact absurd (hs0 ▸ Bi _ (by simp):a ∈ (∅:Cs)) (Finset.notMem_empty a)
     match ws,hcard_ws,hws_ne with
     | [x],_,_ =>
       have hxfs:({x.tt}:Cs) = A1 ∪ rest1:=by simpa using hs0
       cases u1
       · simp only [Au,AF,↓reduceIte] at hok1
         rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         exfalso
         have ha:a ∈ ({x.tt}:Cs):=hxfs ▸ Bi _ (by simp)
         have hb:b ∈ ({x.tt}:Cs):=hxfs ▸ Bi _ (by simp)
         simp only [Bf] at ha hb; exact hab (ha.trans hb.symm)
       · simp only [Au,↓reduceIte] at hok1
         rcases hok1 with ⟨a,rfl,hz1⟩
         have hxa:x.tt = a:=by
           have ha:a ∈ ({x.tt}:Cs):=hxfs ▸ Bi _ (by simp)
           exact (Bf.mp ha).symm
         have hz1_eq:z1 = M ^^^ a:=Bf.mp (Ba.mp hz1).1
         have hr1_sub:rest1 ⊆ {a}:=by
           intro u hu; have:u ∈ ({x.tt}:Cs):=hxfs ▸ Bj _ hu
           simpa [hxa] using this
         cases u2
         · simp only [Au,AF,↓reduceIte] at hok2
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           exfalso
           have hsub2:({u,v}:Cs) ⊆ {z1,a}:=hs1' ▸ AY z1 hr1_sub
           have hu:u = z1 ∨ u = a:=by simpa using hsub2 (by simp)
           have hv:v = z1 ∨ v = a:=by simpa using hsub2 (by simp)
           have huv_pair:(u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):=by
             rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
               first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
           have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
           simp only [bopM,Ba,Bc,Bf] at hz2
           rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (BO _ _ ▸ hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (BZ _ _ ▸ hz1_eq ▸ hza.2))
         · simp only [Au,↓reduceIte] at hok2
           rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1 = u:=Bf.mp (hs1' ▸ Be z1 rest1)
           have hz2_eq:Aa = M ^^^ z1:=by
             have:=Bf.mp (Ba.mp hz2).1
             rwa [← hu_eq] at this
           have hxt:x.tt = Aa:=by rw [hz2_eq,hz1_eq,← Cl,Cm,Nat.zero_xor,hxa]
           simp [reach2W,orB_eq,hxt]
     | [x,y],_,_ =>
       have hndxy:x.tt ≠ y.tt:=by simpa using (BK.mp Ak).1
       have hxyfs:({x.tt,y.tt}:Cs) = A1 ∪ rest1:=by simpa using hs0
       simp only [reach2W,st_eq,orB_eq,AJ,BQ,land_eq,lor_eq,xor_eq]
       have hmem_xy:∀ u,u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:=fun u hu => by
         rw [← hxyfs] at hu; simpa only [Bc,Bf] using hu
       cases u1
       · simp only [Au,AF,↓reduceIte] at hok1
         rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         have hab_xy:(a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):=by
           have ha:=hmem_xy a (Bi _ (by simp))
           have hb:=hmem_xy b (Bi _ (by simp))
           rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
             first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hz1_op:z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:=by
           simp only [bopM,Ba,Bc,Bf] at hz1
           rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact hz1.1
           · rcases hz1.1 with h | h
             · left; rw [h,BO]
             · right; rw [h,BZ]
         cases u2
         · simp only [Au,AF,↓reduceIte] at hok2
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hz1_uv:z1 = u ∨ z1 = v:=by
             have:z1 ∈ ({u,v}:Cs):=hs1' ▸ Be _ _
             simpa using this
           have hother:∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v ∈ rest1:=(Bc.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Cs)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (Bj _ hv),Or.inl ⟨rfl,rfl⟩⟩
             · have hu:u ∈ rest1:=(Bc.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Cs)))).resolve_left huv
               exact ⟨u,hmem_xy u (Bj _ hu),Or.inr ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [bopM,Ba,Bc,Bf] at hz2
           have htz:Aa = z1 &&& w ∨ Aa = z1 ||| w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,BO]
               · right; rw [h,BZ]
           have habsorb:∀ p q:ℕ,(p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
               (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:=fun p q => by
             refine ⟨?_,?_,?_,?_⟩ <;> (apply BT; intro r; simp only [Cf,Cg]; cases p.testBit r <;> cases q.testBit r <;> rfl)
           rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
           · right; right; left; rw [h,(habsorb x.tt y.tt).1]
           · left; rw [h,(habsorb x.tt y.tt).2.1]
           · right; right; left; rw [h,BO x.tt y.tt,(habsorb y.tt x.tt).1,BO]
           · right; left; rw [h,BO x.tt y.tt,(habsorb y.tt x.tt).2.1]
           · left; rw [h,(habsorb x.tt y.tt).2.2.1]
           · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
           · right; left; rw [h,BZ x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
           · right; right; right; left; rw [h,BZ x.tt y.tt,(habsorb y.tt x.tt).2.2.2,BZ]
         · simp only [Au,↓reduceIte] at hok2
           rcases hok2 with ⟨u,rfl,hz2⟩
           rcases htl2 with ⟨nu2,hnu2,_⟩
           obtain ⟨nup,rfl⟩:∃ nup,nu = nup+1:=⟨nu2,hnu1.symm.trans hnu2⟩
           have hnu_pos:Nat.beq (nup+1) 0=false:=rfl
           rw [hnu_pos]
           simp only [AH,AJ,BQ]
           have hu_eq:z1 = u:=Bf.mp (hs1' ▸ Be z1 rest1)
           have hz2_eq:z1 = M ^^^ Aa:=by
             have h1:=Bf.mp (Ba.mp hz2).1
             rw [← hu_eq] at h1
             have:=congrArg (M ^^^ ·) h1; simpa [← Cl] using this.symm
           rcases hz1_op with he | he
           · right; right; right; right; left; exact he.symm.trans hz2_eq
           · right; right; right; right; right; left; exact he.symm.trans hz2_eq
       · simp only [Au,↓reduceIte] at hok1
         rcases hok1 with ⟨a,rfl,hz1⟩
         have ha_xy:a = x.tt ∨ a = y.tt:=hmem_xy a (Bi _ (by simp))
         have hz1_eq:z1 = M ^^^ a:=Bf.mp (Ba.mp hz1).1
         cases u2
         · simp only [Au,AF,↓reduceIte] at hok2
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           obtain ⟨nup,rfl⟩:∃ nup,nu = nup+1:=⟨nu1,hnu1⟩
           have hnu_pos:Nat.beq (nup+1) 0=false:=rfl
           rw [hnu_pos]
           simp only [AH,AJ,BQ]
           have hz1_uv:z1 = u ∨ z1 = v:=by
             have:z1 ∈ ({u,v}:Cs):=hs1' ▸ Be _ _
             simpa using this
           have hother:∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v ∈ rest1:=(Bc.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Cs)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (Bj _ hv),Or.inl ⟨rfl,rfl⟩⟩
             · have hu:u ∈ rest1:=(Bc.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Cs)))).resolve_left huv
               exact ⟨u,hmem_xy u (Bj _ hu),Or.inr ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [bopM,Ba,Bc,Bf] at hz2
           have htz:Aa = z1 &&& w ∨ Aa = z1 ||| w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,BO]
               · right; rw [h,BZ]
           rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
           · exfalso
             have hza:=hcomp_and_or x.tt (hsub x (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases htz with h | h
             · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
           · rcases htz with h | h
             · right; right; right; right; right; right; right; right; left; rw [BO]; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; right; right; rw [BZ]; exact (hz1_eq ▸ h).symm
           · exfalso
             have hza:=hcomp_and_or y.tt (hsub y (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
         · simp only [Au,↓reduceIte] at hok2
           rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1 = u:=Bf.mp (hs1' ▸ Be z1 rest1)
           have hz2_eq:Aa = M ^^^ z1:=by
             have h1:=Bf.mp (Ba.mp hz2).1
             rwa [← hu_eq] at h1
           have hat:a = Aa:=by rw [hz2_eq,hz1_eq,← Cl,Cm,Nat.zero_xor]
           rcases ha_xy with rfl | rfl
           · left; exact hat
           · right; left; exact hat
     | [x,y,w],_,_ =>
       have hnd3:x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:=by
         have h1:=BK.mp Ak
         have h2:=BK.mp h1.2
         exact ⟨fun he => h1.1 (by simp [he]),fun he => h1.1 (by simp [he]),fun he => h2.1 (by simp [he])⟩
       have h3fs:({x.tt,y.tt,w.tt}:Cs) = A1 ∪ rest1:=by simpa using hs0
       have hcard3:(A1 ∪ rest1).card = 3:=by
         rw [← h3fs,AM (by simp [hnd3.1,hnd3.2.1]),
             AM (by simp [hnd3.2.2]),AO]
       cases u1
       · simp only [Au,AF,↓reduceIte] at hok1
         rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         cases u2
         · simp only [Au,AF,↓reduceIte] at hok2
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hrcard:rest1.card=1:=by
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',AN huv]
             rw [AM hzr1] at hc2; omega
           obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
           subst hc_eq
           have huv_pair:(u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):=by
             have h1:u ∈ ({z1,c}:Cs):=hs1' ▸ by simp
             have h2:v ∈ ({z1,c}:Cs):=hs1' ▸ by simp
             simp only [Bc,Bf] at h1 h2
             rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
               first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
           have habc:({a,b,c}:Cs) = {x.tt,y.tt,w.tt}:=by
             rw [h3fs]; ext q; simp only [Bh,Bc,Bf]; tauto
           have ha_nc:a ≠ c:=by
             intro he; subst he
             have:({a,b}:Cs) ∪ {a} = {a,b}:=by ext q; simp
             rw [this] at hcard3; have:=AL a {b}; simp at this; omega
           have hb_nc:b ≠ c:=by
             intro he; subst he
             have:({a,b}:Cs) ∪ {b} = {a,b}:=by ext q; simp
             rw [this] at hcard3; have:=AL a {b}; simp at this; omega
           have hperm3:(c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                         (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                         (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):=by
             have ha:a ∈ ({x.tt,y.tt,w.tt}:Cs):=habc ▸ by simp
             have hb:b ∈ ({x.tt,y.tt,w.tt}:Cs):=habc ▸ by simp
             have hc':c ∈ ({x.tt,y.tt,w.tt}:Cs):=habc ▸ by simp
             simp only [Bc,Bf] at ha hb hc'
             rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
               first
               | exact absurd rfl hab
               | exact absurd rfl ha_nc
               | exact absurd rfl hb_nc
               | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
               | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
               | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
               | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
               | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
               | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
           simp only [bopM,Ba,Bc,Bf] at hz1 hz2
           have htz:Aa = z1 &&& c ∨ Aa = z1 ||| c:=by
             rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,BO]
               · right; rw [h,BZ]
           simp only [reach2W,st_eq,orB_eq,AJ,BQ,land_eq,lor_eq]
           have hl3:∀ p q r:ℕ,(p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
               (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
               (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:=fun p q r => by
             refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
               (apply BT; intro k; simp only [Cf,Cg];
                cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
           rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
             rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
           all_goals
             try (rw [BO y.tt x.tt] at h)
             try (rw [BZ y.tt x.tt] at h)
             try (rw [BO w.tt x.tt] at h)
             try (rw [BZ w.tt x.tt] at h)
             try (rw [BO w.tt y.tt] at h)
             try (rw [BZ w.tt y.tt] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
             simp [← h]
         · simp only [Au,↓reduceIte] at hok2
           rcases hok2 with ⟨u,rfl,_⟩
           exfalso
           have hc1:(insert z1 rest1).card=1:=by rw [hs1',AO]
           rw [AM hzr1] at hc1
           have hr0:rest1.card=0:=by omega
           have hu:=AP ({a,b}:Cs) rest1
           have h2:=AL a {b}; simp at h2; omega
       · simp only [Au,↓reduceIte] at hok1
         rcases hok1 with ⟨a,rfl,_⟩
         exfalso
         have hrcard:rest1.card ≤ 1:=by
           cases u2
           · simp only [Au,AF,↓reduceIte] at hok2
             rcases hok2 with ⟨u,v,huv,rfl,_⟩
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',AN huv]
             rw [AM hzr1] at hc2; omega
           · simp only [Au,↓reduceIte] at hok2
             rcases hok2 with ⟨u,rfl,_⟩
             have hc1:(insert z1 rest1).card=1:=by rw [hs1',AO]
             rw [AM hzr1] at hc1; omega
         have hu:=AP ({a}:Cs) rest1; rw [AO] at hu; omega
     | _::_::_::_::_,hc,_ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws:Cu) (l:ℕ):ℕ:=(ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {Ab:Co} {Ac:Co}
   {ws:Cu} (Ak:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   {l:ℕ} (hl:l < Ac.length) :
   sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (Ac.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil => simp [sumLaneC]
 | cons w Af ih =>
   have Ak':=BK.mp Ak
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x ∈ Af,WWF M Ab Ac x:=fun x hx => hwf x (BD _ hx)
   have iht:=ih Ak'.2 hwf_r
   have ⟨hc1,hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
   simp only [sumLaneC,List.map_cons,List.sum_cons,List.toFinset_cons,AT]
   have hnm:w.tt ∉ (Af.map W.tt).toFinset.filter (fun t => isFlatOn (Ac.getD l (0,0)).1 t=true):=
     fun hm => Ak'.1 (BJ.mp (Ba.mp hm).1)
   by_cases hf:isFlatOn (Ac.getD l (0,0)).1 w.tt=true
   · simp only [hf,↓reduceIte,AM hnm]; unfold sumLaneC at iht; omega
   · have Ay:laneVal w.c l=0:=by
       by_contra hne; exact hf (hcP (by omega))
     simp only [hf,Ay,Nat.zero_add]; exact iht
def LaneInv (avM_fn:ℕ → Cs) (Ac:Co) (nuL nu k pz:ℕ) (ws:Cu):Prop:=
 pz < 64 ^ Ac.length ∧
 ∀ l < Ac.length,
   let M_l:=(Ac.getD l (0,0)).1
   let lb_l:=(Ac.getD l (0,0)).2
   laneVal pz l ≤ 62 ∧
   ∃ u nu_u:ℕ,∃ av:Cs,
     nu_u+nu ≤ nuL ∧
     reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
     (∀ w ∈ ws,inAvailM M_l av (w.tt &&& M_l)) ∧
     laneVal pz l+lb_l+sumLaneC ws l = 32+u+k
lemma laneInv_guard {M Aa:ℕ} {avM_fn:ℕ → Cs} {Ab:Co} {Ac:Co}
   {nuL:ℕ}
   (hL_ok:∀ p ∈ Ac,p.1 &&& M = p.1 ∧ Aa &&& p.1 ≠ 0 ∧ Aa &&& p.1 ≠ p.1 ∧
     1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Aa &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
   {nu k pz:ℕ} {zs:Cq} {ws:Cu}
   (Ak:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (Al:LaneInv avM_fn Ac nuL nu k pz ws)
   (htr:liveTrace (bopM M) (uopM M) Aa nu zs (ws.map W.tt).toFinset) (An:zs.length ≤ k) :
   pz &&& packedGuard Ac.length = packedGuard Ac.length:=by
 rw [laneVal_guard_iff Ac.length pz Al.1]
 intro l hl
 have Ax:Ac.getD l (0,0) ∈ Ac:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact Bz hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ Ax
 obtain ⟨_,u,nu_u,av,hnu_le,hr_av,hav_ws,heq⟩:=Al.2 l hl
 have hav_fs:∀ t ∈ (ws.map W.tt).toFinset,inAvailM (Ac.getD l (0,0)).1 av (t &&& (Ac.getD l (0,0)).1):=by
   intro t ht; obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp ht); exact hav_ws w hw
 obtain ⟨m,num,hm_le,hnum_le,hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
 have hb_all:=build_mono_u (reachAv_build hr_av hb_m) (by omega:nu_u+num ≤ nuL)
 have hge_lb:(Ac.getD l (0,0)).2 ≤ u+m:=by
   by_contra hlt
   exact hno (build_mono hb_all (by omega))
 have hfc:=sumLaneC_le_filter Ak hwf hl
 omega
lemma mem_kidsBInner_app {Ag m60 Ae:ℕ} {d:Bool} {Ad sz ls pz:ℕ} {ws pre:Cu} {a b:W} :
   ∀ (l1 acc:Cu) (accCut:ℕ) (post:Cu) (c:St),
     (c ∈ kidsBOne Ag m60 Ae d Ad sz ls pz ws a b (wsep d a) (wsep d b)
           (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
      c ∈ kidsBOne Ag m60 Ae d Ad sz ls pz ws a b (wsep d a) (wsep d b)
           (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
     c ∈ kidsBInner Ag m60 Ae d Ad sz ls pz ws a (wsep d a) pre (l1 ++ (b::post)) acc accCut:=by
 intro l1; induction l1 with
 | nil =>
   intro acc accCut post c hc
   simp only [List.nil_append,kidsBInner,BC,List.reverse_nil,ncuts_nil,lor_eq,Ca] at hc ⊢
   rcases hc with h | h
   · exact Or.inl (Or.inl h)
   · exact Or.inl (Or.inr h)
 | cons y ys ih =>
   intro acc accCut post c hc
   simp only [List.cons_append,kidsBInner,BC]; right
   apply ih (y::acc) (Nat.lor accCut (wsep d y)) post c
   simpa [List.reverse_cons,Br,ncuts_cons,lor_eq,BY] using hc
lemma mem_kidsBOuter_app {Ag m60 Ae:ℕ} {d:Bool} {Ad sz ls pz:ℕ} {ws:Cu} {a b:W} :
   ∀ (l0 acc:Cu) (accCut:ℕ) (l1 post:Cu) (c:St),
     (c ∈ kidsBOne Ag m60 Ae d Ad sz ls pz ws a b (wsep d a) (wsep d b)
           (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
      c ∈ kidsBOne Ag m60 Ae d Ad sz ls pz ws a b (wsep d a) (wsep d b)
           (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
     c ∈ kidsBOuter Ag m60 Ae d Ad sz ls pz ws (l0 ++ (a::(l1 ++ (b::post)))) acc accCut:=by
 intro l0; induction l0 with
 | nil =>
   intro acc accCut l1 post c hc
   simp only [List.nil_append,kidsBOuter,BC,List.reverse_nil,ncuts_nil,lor_eq,Ca] at hc ⊢
   left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
   intro acc accCut l1 post c hc
   simp only [List.cons_append,kidsBOuter,BC]; right
   apply ih (y::acc) (Nat.lor accCut (wsep d y)) l1 post c
   simpa [List.reverse_cons,Br,ncuts_cons,lor_eq,BY] using hc
lemma mem_kidsU_app {Ag m60 Ae:ℕ} {d:Bool} {Ad sz ls pz:ℕ} {ws:Cu} {a:W} :
   ∀ (l0 acc:Cu) (accCut:ℕ) (post:Cu) (c:St),
     c ∈ kidsUOne Ag m60 Ae d Ad sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
     c ∈ kidsU Ag m60 Ae d Ad sz ls pz ws (l0 ++ (a::post)) acc accCut:=by
 intro l0; induction l0 with
 | nil =>
   intro acc accCut post c hc
   simp only [List.nil_append,kidsU,BC,List.reverse_nil,ncuts_nil,lor_eq,Ca] at hc ⊢
   left; exact hc
 | cons y ys ih =>
   intro acc accCut post c hc
   simp only [List.cons_append,kidsU,BC]; right
   apply ih (y::acc) (Nat.lor accCut (wsep d y)) post c
   simpa [List.reverse_cons,Br,ncuts_cons,lor_eq,BY] using hc
lemma sumLaneC_perm {l1 l2:Cu} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l = sumLaneC l2 l:=
 (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avM_fn:ℕ → Cs} {Ab:Co} {Ac:Co}
   {nuL nu k pz:ℕ} {ws r:Cu} {a b nw:W} (Aq:Bool)
   (hwf_a:WWF M Ab Ac a) (hwf_b:WWF M Ab Ac b)
   (hnw_tt:nw.tt = if Aq then a.tt ||| b.tt else a.tt &&& b.tt)
   (hnw_c:nw.c = (if Aq then a.a &&& b.a else a.a ||| b.a) ||| (if Aq then a.b ||| b.b else a.b &&& b.b))
   (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
   (hperm:ws.Perm (a::b::r))
   (Al:LaneInv avM_fn Ac nuL nu (k+1) pz ws)
   (hge32:∀ l < Ac.length,32 ≤ laneVal pz l)
   (Ao Ap:Bool) :
   let pz0:=(pz+(a.c &&& b.c)) - nw.c
   let pz':=match Ao,Ap with
     | false,false => pz0
     | true,false => pz0 - a.c
     | false,true => pz0 - b.c
     | true,true => (pz0 - a.c) - b.c
   let cws:=match Ao,Ap with
     | false,false => nw::r
     | true,false => nw::a::r
     | false,true => nw::b::r
     | true,true => nw::a::b::r
   LaneInv avM_fn Ac nuL nu k pz' cws ∧
   (pz0 < 64 ^ Ac.length ∧ ∀ l < Ac.length,laneVal pz0 l ≤ 62 ∧
     laneVal pz0 l+laneVal nw.c l = laneVal pz l+laneVal (a.c &&& b.c) l):=by
 have hac_bl:=WWF_c_bitLane hwf_a
 have hbc_bl:=WWF_c_bitLane hwf_b
 have habc_lt:a.c &&& b.c < 64 ^ Ac.length:=lt_64_pow_land_left hac_bl.1
 have hzc_lt:nw.c < 64 ^ Ac.length:=by
   rw [hnw_c]; cases Aq <;> simp only [↓reduceIte,AF]
   · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
   · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < Ac.length,laneVal nw.c l ≤ 1:=by
   intro l hl; rw [hnw_c]
   have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
   have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
   cases Aq <;> simp only [↓reduceIte,AF,laneVal_land,laneVal_lor]
   · exact bit01_le1_and h1 h2 h3 h4
   · exact bit01_le1_or h1 h2 h3 h4
 have habc_le1:∀ l < Ac.length,laneVal (a.c &&& b.c) l ≤ 1:=by
   intro l hl; rw [laneVal_land]
   have h1:=(hac_bl.2 l hl).1; have h2:=(hbc_bl.2 l hl).1
   exact (bit01_and h1 h2).1
 have hadd:=laneVal_add_packed Ac.length pz (a.c &&& b.c) Al.1 habc_lt (fun l hl => by
   have:=(Al.2 l hl).1; have:=habc_le1 l hl; omega)
 have hsub0:=laneVal_sub_packed Ac.length (pz+(a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
   rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
 have hcl:=flat_binary_closed hwf_a hwf_b Aq
 have hpz0_props:∀ l < Ac.length,laneVal ((pz+(a.c &&& b.c)) - nw.c) l ≤ 62 ∧
     31 ≤ laneVal ((pz+(a.c &&& b.c)) - nw.c) l ∧
     laneVal ((pz+(a.c &&& b.c)) - nw.c) l+laneVal nw.c l = laneVal pz l+laneVal (a.c &&& b.c) l:=by
   intro l hl
   rw [hsub0.2 l hl,hadd.2 l hl]
   have h62:=(Al.2 l hl).1
   have h32:=hge32 l hl
   have hcz:=hzc_le1 l hl
   have hle_cz:laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:=by rw [hnw_c]; exact hcl l hl
   omega
 have hstep_lane:∀ l (hl:l < Ac.length),
     let M_l:=(Ac.getD l (0,0)).1
     let lb_l:=(Ac.getD l (0,0)).2
     ∃ u' nu_u':ℕ,∃ av':Cs,
       nu_u'+nu ≤ nuL ∧
       reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
       (∀ w ∈ (nw::a::b::r),inAvailM M_l av' (w.tt &&& M_l)) ∧
       laneVal ((pz+(a.c &&& b.c)) - nw.c) l+lb_l+sumLaneC (nw::r) l = 32+u'+k:=by
   intro l hl
   obtain ⟨_,u,nu_u,av,hnu_le,hr_av,hav_ws,heq⟩:=Al.2 l hl
   have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
   have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:sumLaneC ws l = laneVal a.c l+laneVal b.c l+sumLaneC r l:=by
     rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
   have hsum_nwr:sumLaneC (nw::r) l = laneVal nw.c l+sumLaneC r l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons]
   have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
   have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
   by_cases hboth0:laneVal a.c l=0 ∧ laneVal b.c l=0
   · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
     · refine ⟨u+1,nu_u,av,hnu_le,reachAv_snoc_noop hr_av,?_,?_⟩
       · intro w hw; simp only [List.mem_cons] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact hz_in
         · rw [hwa]; exact hav_ws a ha_in
         · rw [hwb]; exact hav_ws b hb_in
         · exact hav_ws w (hr_in w hrw)
       · have hab0:laneVal (a.c &&& b.c) l=0:=by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
         omega
     · refine ⟨u+1,nu_u,insert (nw.tt &&& (Ac.getD l (0,0)).1) av,hnu_le,reachAv_snoc_bop hr_av ha' hb' hab' hz',?_,?_⟩
       · intro w hw; simp only [List.mem_cons] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact Or.inr (Or.inr (Be _ _))
         · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
           · exact Or.inl h0
           · exact Or.inr (Or.inl h1)
           · exact Or.inr (Or.inr (Bd hm))
         · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
           · exact Or.inl h0
           · exact Or.inr (Or.inl h1)
           · exact Or.inr (Or.inr (Bd hm))
         · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
           · exact Or.inl h0
           · exact Or.inr (Or.inl h1)
           · exact Or.inr (Or.inr (Bd hm))
       · have hab0:laneVal (a.c &&& b.c) l=0:=by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
         omega
   · have hone:laneVal a.c l=1 ∨ laneVal b.c l=1:=by omega
     have hz_in:inAvailM (Ac.getD l (0,0)).1 av (nw.tt &&& (Ac.getD l (0,0)).1):=by
       rcases hone with hca | hcb
       · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
         · rw [hnw_tt]; cases Aq <;> simp only [↓reduceIte,AF]
           · rw [restrict_and,h0]; left; simp
           · rw [restrict_or,h0,Nat.zero_or]; exact hav_ws b hb_in
         · rw [hnw_tt]; cases Aq <;> simp only [↓reduceIte,AF]
           · rw [restrict_and,h1,BO,BN,BP]; exact hav_ws b hb_in
           · rw [restrict_or,h1,BZ,lor_M_of_sub (by rw [BN,BP])]; right; left; rfl
       · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
         · rw [hnw_tt]; cases Aq <;> simp only [↓reduceIte,AF]
           · rw [restrict_and,h0]; left; simp
           · rw [restrict_or,h0,Ca]; exact hav_ws a ha_in
         · rw [hnw_tt]; cases Aq <;> simp only [↓reduceIte,AF]
           · rw [restrict_and,h1,BN,BP]; exact hav_ws a ha_in
           · rw [restrict_or,h1,lor_M_of_sub (by rw [BN,BP])]; right; left; rfl
     refine ⟨u,nu_u,av,hnu_le,hr_av,?_,?_⟩
     · intro w hw; simp only [List.mem_cons] at hw
       rcases hw with rfl | hwa | hwb | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · rw [hwb]; exact hav_ws b hb_in
       · exact hav_ws w (hr_in w hrw)
     · have hrel:=(bit01_and_add hca1 hcb1).2 hone
       rw [laneVal_land] at hpz0_eq
       omega
 refine ⟨?_,hsub0.1,fun l hl => ⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases Ao <;> cases Ap
 · refine ⟨hsub0.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',nu_u',av',hnu',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
 · have hsb:=laneVal_sub_packed Ac.length ((pz+(a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
     (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsb.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',nu_u',av',hnu',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
   have hsc:sumLaneC (nw::b::r) l = laneVal b.c l+sumLaneC (nw::r) l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=laneVal_sub_packed Ac.length ((pz+(a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',nu_u',av',hnu',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
   have hsc:sumLaneC (nw::a::r) l = laneVal a.c l+sumLaneC (nw::r) l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=laneVal_sub_packed Ac.length ((pz+(a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   have hsab:=laneVal_sub_packed Ac.length (((pz+(a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
     (fun l hl => by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsab.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',nu_u',av',hnu',hr',hav',?_⟩
   have hsc:sumLaneC (nw::a::b::r) l = laneVal a.c l+laneVal b.c l+sumLaneC (nw::r) l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M:ℕ} {avM_fn:ℕ → Cs} {Ab:Co} {Ac:Co}
   (hL_sub:∀ p ∈ Ac,p.1 &&& M = p.1)
   {nuL nu k pz:ℕ} {ws r:Cu} {a nw:W}
   (hwf_a:WWF M Ab Ac a)
   (hnw_tt:nw.tt = M ^^^ a.tt) (hnw_c:nw.c = a.c)
   (hz_uop:nw.tt ∈ uopM M a.tt)
   (hperm:ws.Perm (a::r))
   (Al:LaneInv avM_fn Ac nuL (nu+1) (k+1) pz ws)
   (hge32:∀ l < Ac.length,32 ≤ laneVal pz l)
   (Ao:Bool) :
   let pz0:=pz - a.c
   let pz':=if Ao then pz0 - a.c else pz0
   let cws:=if Ao then nw::a::r else nw::r
   LaneInv avM_fn Ac nuL nu k pz' cws ∧
   (pz0 < 64 ^ Ac.length ∧ ∀ l < Ac.length,laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):=by
 have hac_bl:=WWF_c_bitLane hwf_a
 have hsub0:=laneVal_sub_packed Ac.length pz a.c Al.1 hac_bl.1 (fun l hl => by
   have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
 have hstep_lane:∀ l (hl:l < Ac.length),
     let M_l:=(Ac.getD l (0,0)).1
     let lb_l:=(Ac.getD l (0,0)).2
     ∃ u' nu_u':ℕ,∃ av':Cs,
       nu_u'+nu ≤ nuL ∧
       reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
       (∀ w ∈ (nw::a::r),inAvailM M_l av' (w.tt &&& M_l)) ∧
       laneVal (pz - a.c) l+lb_l+sumLaneC (nw::r) l = 32+u'+k:=by
   intro l hl
   have Ax:Ac.getD l (0,0) ∈ Ac:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact Bz hl
   obtain ⟨_,u,nu_u,av,hnu_le,hr_av,hav_ws,heq⟩:=Al.2 l hl
   have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:sumLaneC ws l = laneVal a.c l+sumLaneC r l:=by
     rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]
   have hsum_nwr:sumLaneC (nw::r) l = laneVal a.c l+sumLaneC r l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons,hnw_c]
   have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
   rw [hsub0.2 l hl]
   by_cases hca0:laneVal a.c l=0
   · rcases restrict_step_uop (hL_sub _ Ax) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
     · refine ⟨u+1,nu_u,av,by omega,reachAv_snoc_noop hr_av,?_,by omega⟩
       intro w hw; simp only [List.mem_cons] at hw
       rcases hw with rfl | hwa | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · exact hav_ws w (hr_in w hrw)
     · refine ⟨u+1,nu_u+1,insert (nw.tt &&& (Ac.getD l (0,0)).1) av,by omega,reachAv_snoc_uop hr_av ha' hz',?_,by omega⟩
       intro w hw; simp only [List.mem_cons] at hw
       rcases hw with rfl | hwa | hrw
       · exact Or.inr (Or.inr (Be _ _))
       · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
         · exact Or.inl h0
         · exact Or.inr (Or.inl h1)
         · exact Or.inr (Or.inr (Bd hm))
       · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
         · exact Or.inl h0
         · exact Or.inr (Or.inl h1)
         · exact Or.inr (Or.inr (Bd hm))
   · have hca1':laneVal a.c l=1:=by omega
     have hz_in:inAvailM (Ac.getD l (0,0)).1 av (nw.tt &&& (Ac.getD l (0,0)).1):=by
       rw [hnw_tt,restrict_xor (hL_sub _ Ax)]
       rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
       · right; left; rw [h0,Nat.xor_zero]
       · left; rw [h1,Cm]
     refine ⟨u,nu_u,av,by omega,hr_av,?_,by omega⟩
     intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hrw
     · exact hz_in
     · rw [hwa]; exact hav_ws a ha_in
     · exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl => ⟨by rw [hsub0.2 l hl]; have:=(Al.2 l hl).1; omega,hsub0.2 l hl⟩⟩
 cases Ao <;> simp only [↓reduceIte,AF]
 · refine ⟨hsub0.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl]; have:=(Al.2 l hl).1; omega,u',nu_u',av',hnu',hr',
     fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
 · have hsa:=laneVal_sub_packed Ac.length (pz - a.c) a.c hsub0.1 hac_bl.1
     (fun l hl => by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl => ?_⟩
   obtain ⟨u',nu_u',av',hnu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(Al.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',nu_u',av',hnu',hr',hav',?_⟩
   have hsc:sumLaneC (nw::a::r) l = laneVal a.c l+sumLaneC (nw::r) l:=by
     simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma step_kidsL {M Aa:ℕ} {avM_fn:ℕ → Cs} {Ab:Co} {Ac:Co}
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   {nuL:ℕ}
   (hL_ok:∀ p ∈ Ac,p.1 &&& M = p.1 ∧ Aa &&& p.1 ≠ 0 ∧ Aa &&& p.1 ≠ p.1 ∧
     1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Aa &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
   {nu k ls pz:ℕ} {zs:Cq} {ws:Cu}
   (Ak:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Ab Ac w)
   (Al:LaneInv avM_fn Ac nuL nu (k+3) pz ws)
   (Am:livePor (bopM M) (uopM M) Aa nu ls zs (ws.map W.tt).toFinset)
   (An:zs.length ≤ k+3) (hng:ws.map W.tt ≠ [Aa]) :
   ∃ isU:Bool,∃ nu':ℕ,∃ c ∈
     (if Nat.beq nu 0 then kidsL0 M (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) ⟨ls,pz,ws⟩
      else if isU then kidsLU M (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) ⟨ls,pz,ws⟩
      else kidsLB M (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) ⟨ls,pz,ws⟩),
     (if isU then nu = nu'+1 else nu' = nu) ∧
     ∃ zs',zs = c.ls::zs' ∧ zs'.length ≤ k+2 ∧
       (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M Ab Ac w) ∧
       LaneInv avM_fn Ac nuL nu' (k+2) c.pz c.ws ∧
       livePor (bopM M) (uopM M) Aa nu' c.ls zs' (c.ws.map W.tt).toFinset:=by
 have htr:=livePor_to_trace Am
 cases zs with
 | nil =>
   obtain ⟨x,rfl,hx⟩:=singleton_list_map Ak Am
   exact absurd (by simp [hx]) hng
 | cons z zs' =>
   rcases Am with ⟨s',isU,⟨A,Af,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
   obtain ⟨nu',hnu_eq,htl_por'⟩:∃ nu',(if isU then nu = nu'+1 else nu' = nu) ∧
       livePor (bopM M) (uopM M) Aa nu' z zs' (insert z Af):=by
     cases isU
     · exact ⟨nu,rfl,htl_por⟩
     · rcases htl_por with ⟨nu',rfl,htl'⟩; exact ⟨nu',rfl,htl'⟩
   have htl_tr:=livePor_to_trace htl_por'
   have hzr:z ∉ Af:=fun hm => hout (hs ▸ Bj _ hm)
   have An':zs'.length ≤ k+2:=by simp only [List.length_cons] at An; omega
   have htr_card:=liveTrace_card htl_tr
   rw [AM hzr] at htr_card
   have hge32:∀ l < Ac.length,32 ≤ laneVal pz l:=
     (laneVal_guard_iff Ac.length pz Al.1).mp (laneInv_guard hL_ok Ak hwf Al htr An)
   let m60:=2 ^ Ab.length - 1
   let gd:=packedGuard Ac.length
   have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:Cu),
       (cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Ab Ac w) →
       (cws.map W.tt).toFinset = insert z Af →
       (chkT=true → cws.length = k+3) → (chkS=true → cws.length = k+2) →
       ⟨cls,cpz,cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold keepChk; cases chkT
     · simp only [AF,↓reduceIte]
       cases chkS
       · simp
       · have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) An' (hS rfl)
         simp [hd,m60]
     · have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) An' (hT rfl)
       simp [h0,m60]
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩
     simp only [AF,↓reduceIte] at hnu_eq
     subst nu'
     have ha_mem:a_tt ∈ ws.map W.tt:=BJ.mp (hs ▸ Bi _ (by simp))
     have hb_mem:b_tt ∈ ws.map W.tt:=BJ.mp (hs ▸ Bi _ (by simp))
     obtain ⟨wa,hwa_in,rfl⟩:=BH.mp ha_mem
     obtain ⟨wb,hwb_in,rfl⟩:=BH.mp hb_mem
     have hwab:wa ≠ wb:=fun he => hab_tt (congrArg W.tt he)
     have go:∀ {d:Bool} {a b:W} {l0 l1 post:Cu},
         ws = l0 ++ (a::(l1 ++ (b::post))) →
         (ws.map W.tt).toFinset = ({a.tt,b.tt}:Cs) ∪ Af →
         z ∈ bopM M a.tt b.tt →
         (ls=0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
         (∀ cws:Cu,(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Ab Ac w) →
           (cws.map W.tt).toFinset = insert z Af → ncuts d cws = m60) →
         ∃ c ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
           ∃ ys,z::zs' = c.ls::ys ∧ ys.length ≤ k+2 ∧
             (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M Ab Ac w) ∧
             LaneInv avM_fn Ac nuL nu (k+2) c.pz c.ws ∧
             livePor (bopM M) (uopM M) Aa nu c.ls ys (c.ws.map W.tt).toFinset:=by
       intro d a b l0 l1 post Az hset hz' hpor_ab hcut_c
       let r:=l0 ++ l1 ++ post
       have hperm:ws.Perm (a::b::r):=by
         rw [Az]
         have p1:(l0 ++ (a::(l1 ++ (b::post)))).Perm (a::(l0 ++ (l1 ++ (b::post)))):=List.perm_middle
         have p2:(l0 ++ (l1 ++ (b::post))).Perm (b::(l0 ++ l1 ++ post)):=by
           simpa [Br] using (List.perm_middle (l₁:=l0 ++ l1) (a:=b) (l₂:=post))
         exact p1.trans (p2.cons a)
       have hnd_abr:((a::b::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp Ak
       have ha_nr:a.tt ∉ r.map W.tt:=fun hm => (BK.mp hnd_abr).1 (BD _ hm)
       have hb_nr:b.tt ∉ r.map W.tt:=(BK.mp (BK.mp hnd_abr).2).1
       have hr_nd:(r.map W.tt).Nodup:=(BK.mp (BK.mp hnd_abr).2).2
       have hab':a.tt ≠ b.tt:=fun he => (BK.mp hnd_abr).1 (by simp [he])
       have hr_len:ws.length = r.length+2:=by simpa using hperm.length_eq
       have hwf_a:WWF M Ab Ac a:=hwf a (hperm.mem_iff.mpr (by simp))
       have hwf_b:WWF M Ab Ac b:=hwf b (hperm.mem_iff.mpr (by simp))
       have hwf_r:∀ w ∈ r,WWF M Ab Ac w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
       have hz_props:=Ba.mp hz'
       have hfr:isFreshW M z ws=true:=
         isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (BJ.mpr hm))
       have hpor_b:porOk ls a.tt b.tt z=true:=porOk_of ls a.tt b.tt z hpor_ab
       have hz_op:∃ Aq:Bool,z = if Aq then a.tt ||| b.tt else a.tt &&& b.tt:=by
         simp only [Bc,Bf] at hz_props
         rcases hz_props.1 with h | h
         · exact ⟨false,h⟩
         · exact ⟨true,h⟩
       obtain ⟨Aq,hz_eq⟩:=hz_op
       let zlo:=if Aq then a.lo ||| b.lo else a.lo &&& b.lo
       let zhi:=if Aq then a.hi ||| b.hi else a.hi &&& b.hi
       let zs1:=zlo ^^^ zhi
       let zs0:=zlo &&& zs1
       let za:=if Aq then a.a &&& b.a else a.a ||| b.a
       let zb:=if Aq then a.b ||| b.b else a.b &&& b.b
       let zc:=za ||| zb
       let nw:W:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
       have hwf_nw:WWF M Ab Ac nw:=by
         cases Aq <;> simp only [↓reduceIte,AF] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
         · subst hz_eq; exact WWF_and hwf_a hwf_b
         · subst hz_eq; exact WWF_or hwf_a hwf_b
       have henne:∀ v,v ∈ r.map W.tt ↔ v ∈ Af ∧ v ≠ a.tt ∧ v ≠ b.tt:=by
         intro v
         have hbase:(ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
           ext x; simp [(hperm.map W.tt).mem_iff]
         have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt,b.tt}:Cs) ∪ Af:=by
           rw [← hbase,← hset]
         simp only [Bc,Bh,Bf,BJ] at he
         constructor
         · intro hv
           have h1:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
           have h2:v ≠ b.tt:=fun h => hb_nr (h ▸ hv)
           rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact ⟨hr,h1,h2⟩
         · rintro ⟨hv,h1,h2⟩
           rcases he.mpr (Or.inr hv) with h | h | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact hr
       let Ao:Bool:=decide (a.tt ∈ Af)
       let Ap:Bool:=decide (b.tt ∈ Af)
       let pz0:=(pz+(a.c &&& b.c)) - nw.c
       have hli:=laneInv_binary_step (nw:=nw) Aq hwf_a hwf_b hz_eq rfl hz' hperm Al hge32 Ao Ap
       have hstep_inv:=hli.1
       have hpz0_lt:=hli.2.1
       have h_cws_def:∃ cws cpz,
           cws = (match Ao,Ap with | false,false => nw::r | true,false => nw::a::r | false,true => nw::b::r | true,true => nw::a::b::r) ∧
           cpz = (match Ao,Ap with | false,false => pz0 | true,false => pz0 - a.c | false,true => pz0 - b.c | true,true => (pz0 - a.c) - b.c) ∧
           (cws.map W.tt).Nodup ∧ (∀ w ∈ cws,WWF M Ab Ac w) ∧
           (cws.map W.tt).toFinset = insert z Af ∧ cws.length ≤ k+3:=by
         have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
         have hz_na:z ≠ a.tt:=fun he => hout (hset ▸ by simp [he])
         have hz_nb:z ≠ b.tt:=fun he => hout (hset ▸ by simp [he])
         cases hka:Ao <;> cases hkb:Ap
         · have ha':a.tt ∉ Af:=by simpa [Ao] using hka
           have hb':b.tt ∉ Af:=by simpa [Ap] using hkb
           have hnd_c:((nw::r).map W.tt).Nodup:=BK.mpr ⟨hz_nr,hr_nd⟩
           have hfs_c:((nw::r).map W.tt).toFinset = insert z Af:=by
             ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
             constructor
             · rintro (rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hv
             · rintro (rfl | hv); exact Or.inl rfl
               exact Or.inr ⟨hv,fun h => ha' (h ▸ hv),fun h => hb' (h ▸ hv)⟩
           have hlen_c:(nw::r).length ≤ k+3:=by
             rw [← BA W.tt,← BL hnd_c,hfs_c,AM hzr]; omega
           exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt ∉ Af:=by simpa [Ao] using hka
           have hb':b.tt ∈ Af:=by simpa [Ap] using hkb
           have hnd_c:((nw::b::r).map W.tt).Nodup:=
             BK.mpr ⟨by simp [nw,hz_nb,hz_nr],BK.mpr ⟨hb_nr,hr_nd⟩⟩
           have hfs_c:((nw::b::r).map W.tt).toFinset = insert z Af:=by
             ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
             · rintro (rfl | hv); exact Or.inl rfl
               by_cases h2:v = b.tt
               · exact Or.inr (Or.inl h2)
               · exact Or.inr (Or.inr ⟨hv,fun h => ha' (h ▸ hv),h2⟩)
           have hlen_c:(nw::b::r).length ≤ k+3:=by
             rw [← BA W.tt,← BL hnd_c,hfs_c,AM hzr]; omega
           exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt ∈ Af:=by simpa [Ao] using hka
           have hb':b.tt ∉ Af:=by simpa [Ap] using hkb
           have hnd_c:((nw::a::r).map W.tt).Nodup:=
             BK.mpr ⟨by simp [nw,hz_na,hz_nr],BK.mpr ⟨ha_nr,hr_nd⟩⟩
           have hfs_c:((nw::a::r).map W.tt).toFinset = insert z Af:=by
             ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
             · rintro (rfl | hv); exact Or.inl rfl
               by_cases h1:v = a.tt
               · exact Or.inr (Or.inl h1)
               · exact Or.inr (Or.inr ⟨hv,h1,fun h => hb' (h ▸ hv)⟩)
           have hlen_c:(nw::a::r).length ≤ k+3:=by
             rw [← BA W.tt,← BL hnd_c,hfs_c,AM hzr]; omega
           exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt ∈ Af:=by simpa [Ao] using hka
           have hb':b.tt ∈ Af:=by simpa [Ap] using hkb
           have hnd_c:((nw::a::b::r).map W.tt).Nodup:=
             BK.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],BK.mpr ⟨by simp [hab',ha_nr],BK.mpr ⟨hb_nr,hr_nd⟩⟩⟩
           have hfs_c:((nw::a::b::r).map W.tt).toFinset = insert z Af:=by
             ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
             constructor
             · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
             · rintro (rfl | hv); exact Or.inl rfl
               by_cases h1:v = a.tt
               · exact Or.inr (Or.inl h1)
               · by_cases h2:v = b.tt
                 · exact Or.inr (Or.inr (Or.inl h2))
                 · exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
           have hlen_c:(nw::a::b::r).length ≤ k+3:=by
             rw [← BA W.tt,← BL hnd_c,hfs_c,AM hzr]; omega
           exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
       obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
       have hstep_inv':LaneInv avM_fn Ac nuL nu (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq]; exact hstep_inv
       have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) An'
       have hpz0_gd:pz0 &&& gd = gd:=by
         rw [laneVal_guard_iff Ac.length pz0 hpz0_lt]
         intro l hl
         have h32c:=(laneVal_guard_iff Ac.length cpz hstep_inv'.1).mp hcpz_gd l hl
         have hsub_le:laneVal cpz l ≤ laneVal pz0 l:=by
           rw [hcpz_eq]
           have hac_bl:=WWF_c_bitLane hwf_a; have hbc_bl:=WWF_c_bitLane hwf_b
           have h31:∀ j < Ac.length,31 ≤ laneVal pz0 j:=by
             intro j hj
             have hq:laneVal pz0 j+laneVal nw.c j = laneVal pz j+laneVal (a.c &&& b.c) j:=(hli.2.2 j hj).2
             have:=hge32 j hj
             have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
             omega
           cases Ao <;> cases Ap
           · exact le_refl _
           · rw [(laneVal_sub_packed Ac.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
               have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
           · rw [(laneVal_sub_packed Ac.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
           · have hsa:=laneVal_sub_packed Ac.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
             have hsab:=laneVal_sub_packed Ac.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
               rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
             rw [hsab.2 l hl,hsa.2 l hl]; omega
         omega
       have hcut:ncuts d cws = m60:=hcut_c cws hnc hwfc hfc
       have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:=by
         simp [r,ncuts_append,BY]
       have hbin:⟨z,cpz,cws⟩ ∈ kidsBOne M m60 gd d (k+3) ws.length ls pz ws a b (wsep d a) (wsep d b)
           (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post Aq:=by
         unfold kidsBOne
         have Am':porOk ls a.tt b.tt (if Aq then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
           cases Aq <;> simp only [↓reduceIte,AF] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hpor_b
         have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if Aq then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if Aq then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
           simpa [BQ,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
         have hfr':isFreshW M (if Aq then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
           cases Aq <;> simp only [↓reduceIte,AF] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hfr
         simp only [Am',AI,AF,↓reduceIte,hfr']
         have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=BQ.mpr hpz0_gd
         have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
             wsep d nw ||| ncuts d r:=by
           rw [hbase_cut,lor_eq,BZ]; cases d <;> rfl
         have hnw_eq:(⟨if Aq then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
             if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
             if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
             Nat.land (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
             Nat.xor (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
             if Aq then Nat.land a.a b.a else Nat.lor a.a b.a,
             if Aq then Nat.lor a.b b.b else Nat.land a.b b.b,
             Nat.lor (if Aq then Nat.land a.a b.a else Nat.lor a.a b.a) (if Aq then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:W) = nw:=by
           cases Aq <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
         have hz_if:(if Aq then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:=by
           cases Aq <;> simp [hz_eq]
         have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if Aq then Nat.land a.a b.a else Nat.lor a.a b.a) (if Aq then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:=by
           cases Aq <;> rfl
         simp only [hpz0_if,hcond_pz0,AI,AF,↓reduceIte]
         have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
             (if d then Nat.xor (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
              else Nat.land (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if Aq then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if Aq then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
             wsep d nw ||| ncuts d r:=by
           cases Aq <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
         rw [hnw_eq,hz_if,hbase_if]
         simp only [BC]
         cases hka:Ao <;> cases hkb:Ap <;> simp only [hka,hkb] at hcws_eq hcpz_eq
         · subst hcws_eq; subst hcpz_eq
           left; left; left
           have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=BR.mpr (by change ws.length - 1 ≤ k+3; simp at hlen_c; omega)
           have hcut_b:Nat.beq (wsep d nw ||| ncuts d r) m60=true:=by simpa [BQ,ncuts_cons] using hcut
           simp only [hle_b,hcut_b,AD,↓reduceIte]
           exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; right
           have hle_b:Nat.ble ws.length (k+3)=true:=BR.mpr (by simp at hlen_c; omega)
           have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=BQ.mpr hcpz_gd
           have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60=true:=by
             rw [BQ,lor_eq,← hcut,ncuts_cons,ncuts_cons]
             apply BT; intro i; simp only [Cg]
             cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
           simp only [hle_b,hgd_b,hcut_b,AD,↓reduceIte]
           exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; left; right
           have hle_b:Nat.ble ws.length (k+3)=true:=BR.mpr (by simp at hlen_c; omega)
           have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=BQ.mpr hcpz_gd
           have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60=true:=by
             rw [BQ,lor_eq,← hcut,ncuts_cons,ncuts_cons]
             apply BT; intro i; simp only [Cg]
             cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
           simp only [hle_b,hgd_b,hcut_b,AD,↓reduceIte]
           exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           right
           have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=BR.mpr (by simp at hlen_c; omega)
           have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=BQ.mpr hcpz_gd
           simp only [hle_b,hgd_b,AD,↓reduceIte]
           exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
             (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
       have hmem_out:⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
         have htmp:⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws (l0 ++ (a::(l1 ++ (b::post)))) [] 0:=by
           apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z,cpz,cws⟩
           have hrEq:rOfW (l0.reverse ++ []) l1.reverse post = r:=by simp [rOfW,r]
           rw [hrEq]
           cases Aq
           · exact Or.inl hbin
           · exact Or.inr hbin
         rwa [← Az] at htmp
       exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',rfl,An',hnc,hwfc,hstep_inv',hfc ▸ htl_por'⟩
     have hpor_pair:ls=0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       · exact Or.inl h0
       · simp only [Bc,Bf] at hm
         rcases hm with h | h
         · exact Or.inr (Or.inl h)
         · exact Or.inr (Or.inr (Or.inl h))
       · exact Or.inr (Or.inr (Or.inr hlt))
     cases hnu0:Nat.beq nu 0
     · simp only [AF,↓reduceIte]
       unfold kidsLB; simp only [lenW_eq]
       split_ifs with htight hcut0
       · have hlen_t:ws.length = k+4:=BQ.mp htight
         have hcut_child:∀ (cws:Cu),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Ab Ac w) →
             (cws.map W.tt).toFinset = insert z Af → ncuts false cws = m60:=by
           intro cws hnc hwfc hfc
           have hwr:ws.length ≤ Af.card+2:=by
             rw [← BA W.tt,← BL Ak,hs]
             have h1:=AP ({wa.tt,wb.tt}:Cs) Af
             have h2:=AL wa.tt {wb.tt}; simp at h2; omega
           have hclen:cws.length = k+3:=by
             rw [← BA W.tt,← BL hnc,hfc,AM hzr]; omega
           exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) An' hclen
         obtain ⟨l0,l1,post,Az | Az⟩:=split_two hwa_in hwb_in hwab
         · obtain ⟨c,hc,rest_ex⟩:=go Az hs hz hpor_pair hcut_child
           exact ⟨false,nu,c,hc,rfl,rest_ex⟩
         · obtain ⟨c,hc,rest_ex⟩:=go Az (by rw [hs,Bk]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
           exact ⟨false,nu,c,hc,rfl,rest_ex⟩
       · exfalso
         have h0:=ncuts0_of_live hp Ak hwf htr An (BQ.mp htight)
         simp [h0] at hcut0
       · obtain ⟨l0,l1,post,Az | Az⟩:=split_two hwa_in hwb_in hwab
         · obtain ⟨c,hc,rest_ex⟩:=go Az hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
           exact ⟨false,nu,c,hc,rfl,rest_ex⟩
         · obtain ⟨c,hc,rest_ex⟩:=go Az (by rw [hs,Bk]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
             (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
           exact ⟨false,nu,c,hc,rfl,rest_ex⟩
     · have hnu0':nu=0:=BQ.mp hnu0
       unfold kidsL0; simp only [lenW_eq]
       have hcut_w:Nat.beq (ncuts false ws) (2 ^ Ab.length - 1)=true:=
         BQ.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
       simp only [hcut_w,↓reduceIte]
       have hcut_c:∀ (cws:Cu),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Ab Ac w) →
           (cws.map W.tt).toFinset = insert z Af → ncuts false cws = m60:=fun _ _ hwfc hfc =>
         ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
       obtain ⟨l0,l1,post,Az | Az⟩:=split_two hwa_in hwb_in hwab
       · obtain ⟨c,hc,rest_ex⟩:=go Az hs hz hpor_pair hcut_c
         exact ⟨false,nu,c,hc,rfl,rest_ex⟩
       · obtain ⟨c,hc,rest_ex⟩:=go Az (by rw [hs,Bk]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
         exact ⟨false,nu,c,hc,rfl,rest_ex⟩
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a_tt,rfl,hz⟩
     have ha_mem:a_tt ∈ ws.map W.tt:=BJ.mp (hs ▸ Bi _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=BH.mp ha_mem
     have hz_props:=Ba.mp hz
     have hzeq:z = M ^^^ a.tt:=Bf.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
       rw [← BA W.tt,← BL Ak,hs]
       have:=AP ({a.tt}:Cs) Af; rw [AO] at this; omega
     have hfr:isFreshW M z ws=true:=
       isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (BJ.mpr hm))
     have hpor_u:porOk1 ls a.tt z=true:=porOk1_of ls a.tt z (by
       rcases hpor_c with h0 | hm | hlt
       · exact Or.inl h0
       · exact Or.inr (Or.inl (Bf.mp hm))
       · exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,Az⟩:=Bs ha_in
     let r:=l0 ++ post
     have hperm:ws.Perm (a::r):=by rw [Az]; exact List.perm_middle
     have hnd_ar:((a::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp Ak
     have ha_nr:a.tt ∉ r.map W.tt:=(BK.mp hnd_ar).1
     have hr_nd:(r.map W.tt).Nodup:=(BK.mp hnd_ar).2
     have hr_len:ws.length = r.length+1:=by simpa using hperm.length_eq
     have hwf_a:WWF M Ab Ac a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,WWF M Ab Ac w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:W:=⟨z,m60 ^^^ a.lo,m60 ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:WWF M Ab Ac nw:=by
       subst hzeq
       exact WWF_not (fun pq h => ⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map W.tt ↔ v ∈ Af ∧ v ≠ a.tt:=by
       intro v
       have hbase:(ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:=by
         ext x; simp [(hperm.map W.tt).mem_iff]
       have he:v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}:Cs) ∪ Af:=by rw [← hbase,← hs]
       simp only [Bc,Bh,Bf,BJ] at he
       constructor
       · intro hv; have hne:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
         rcases he.mp (Or.inr hv) with h1 | hr
         · exact absurd h1 hne
         · exact ⟨hr,hne⟩
       · rintro ⟨hv,hne⟩
         rcases he.mpr (Or.inr hv) with h1 | hr
         · exact absurd h1 hne
         · exact hr
     let Ao:Bool:=decide (a.tt ∈ Af)
     have hli:=laneInv_unary_step (nw:=nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact Al) hge32 Ao
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
     have hz_na:z ≠ a.tt:=fun he => hout (hs ▸ by simp [he])
     let cws:=if Ao then nw::a::r else nw::r
     let cpz:=if Ao then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map W.tt).Nodup:=by
       cases hka:Ao <;> simp only [cws,hka,↓reduceIte,AF]
       · exact BK.mpr ⟨hz_nr,hr_nd⟩
       · exact BK.mpr ⟨by simp [nw,hz_na,hz_nr],BK.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,WWF M Ab Ac w:=by
       cases hka:Ao <;> simp only [cws,hka,↓reduceIte,AF]
       · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
       · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
     have hfc:(cws.map W.tt).toFinset = insert z Af:=by
       cases hka:Ao <;> simp only [cws,hka,↓reduceIte,AF]
       · have ha':a.tt ∉ Af:=by simpa [Ao] using hka
         ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
         constructor
         · rintro (rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr hv
         · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv,fun h => ha' (h ▸ hv)⟩
       · have ha':a.tt ∈ Af:=by simpa [Ao] using hka
         ext v; simp only [List.map_cons,List.toFinset_cons,Bc,BJ,henne,nw]
         constructor
         · rintro (rfl | rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
         · rintro (rfl | hv); exact Or.inl rfl
           by_cases h1:v = a.tt
           · exact Or.inr (Or.inl h1)
           · exact Or.inr (Or.inr ⟨hv,h1⟩)
     have hlen_c:cws.length ≤ k+3:=by
       rw [← BA W.tt,← BL hnd_c,hfc,AM hzr]; omega
     have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) An'
     have hpz0_gd:(pz - a.c) &&& gd = gd:=by
       rw [laneVal_guard_iff Ac.length (pz - a.c) hpz0_lt]
       intro l hl
       have h32c:=(laneVal_guard_iff Ac.length cpz hstep_inv.1).mp hcpz_gd l hl
       cases hka:Ao <;> simp only [cpz,hka,↓reduceIte,AF] at h32c
       · exact h32c
       · have hac_bl:=WWF_c_bitLane hwf_a
         have hsa:=laneVal_sub_packed Ac.length (pz - a.c) a.c hpz0_lt hac_bl.1
           (fun j hj => by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
         rw [hsa.2 l hl] at h32c; omega
     have hcut:ncuts true cws = m60:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
     have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:=by
       simp [r,ncuts_append]
     have hun:⟨z,cpz,cws⟩ ∈ kidsUOne M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
       unfold kidsUOne
       have Am':porOk1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [xor_eq,← hzeq] using hpor_u
       have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=BQ.mpr hpz0_gd
       have hfr':isFreshW M (Nat.xor M a.tt) ws=true:=by simpa [xor_eq,← hzeq] using hfr
       simp only [Am',AI,AF,↓reduceIte,hpz0',hfr',BC]
       have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:W) = nw:=by
         simp [nw,hzeq]
       have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:=by
         rw [hbase_cut,lor_eq,BZ]; rfl
       rw [hnw_eq,hbase_eq,show Nat.xor M a.tt = z from hzeq.symm]
       cases hka:Ao <;> simp only [cws,cpz,hka,↓reduceIte,AF] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
       · left
         have hle_b:Nat.ble ws.length (k+3)=true:=BR.mpr hws_le
         have hcut_b:Nat.beq (wsep true nw ||| ncuts true r) m60=true:=by simpa [BQ,ncuts_cons] using hcut
         simp only [hle_b,hcut_b,AD,↓reduceIte]
         exact hmem_chk (true&&Nat.beq ws.length (k+3)) (true&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
           (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
           (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
       · right
         have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=BR.mpr (by simp at hlen_c; omega)
         have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=BQ.mpr hcpz_gd
         simp only [hle_b,hgd_b,AD,↓reduceIte]
         exact hmem_chk (true&&Nat.beq (Nat.succ ws.length) (k+3)) (true&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
           (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
           (fun h => by have heq:=BQ.mp (AB.mp h).2; simp; omega)
     have hmem_un:⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
       have htmp:⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k+3) ws.length ls pz ws (l0 ++ (a::post)) [] 0:=by
         apply mem_kidsU_app l0 [] 0 post ⟨z,cpz,cws⟩
         simpa [r] using hun
       rwa [← Az] at htmp
     have hnu_pos:Nat.beq nu 0=false:=by
       obtain ⟨nup,rfl⟩:∃ nup,nu = nup+1:=⟨nu',by simp at hnu_eq; exact hnu_eq⟩
       rfl
     have hmem_lu:⟨z,cpz,cws⟩ ∈ kidsLU M m60 gd (k+2) ⟨ls,pz,ws⟩:=by
       unfold kidsLU; simp only [lenW_eq]
       have hne_cap:Nat.beq ws.length (k+4)=false:=by
         cases hb:Nat.beq ws.length (k+4)
         · rfl
         · have:=BQ.mp hb; omega
       simp only [hne_cap,AF,↓reduceIte]; exact hmem_un
     simp only [hnu_pos,AF,↓reduceIte]
     exact ⟨true,nu',⟨z,cpz,cws⟩,hmem_lu,by simp at hnu_eq; exact hnu_eq,zs',rfl,An',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por'⟩
namespace Chain
def ordered (i j w:Nat):Prop:=¬ (w.testBit i=true ∧ w.testBit j=false)
lemma ordered_gate {M i j a b z:Nat} (ha:ordered i j a) (hb:ordered i j b)
   (hz:z ∈ bopM M a b):ordered i j z:=by
 intro h
 exact (bopM_mon M i j a b z hz h).elim ha hb
lemma extend {P:Nat → Prop} {av:Ct} {z:Nat}
   (ha:∀ w ∈ av,P w) (hz:P z):∀ w ∈ insert z av,P w:=by
 intro w hw
 rcases Bc.mp hw with rfl | hw
 · exact hz
 · exact ha w hw
lemma no_not {M Aa i j:Nat} (fall:¬ ordered i j Aa)
   (k:Nat) (av:Ct) (bank:∀ w ∈ av,ordered i j w) :
   ¬ build (bopM M) (uopM M) Aa k 0 av:=by
 induction k generalizing av with
 | zero => intro h; exact fall (bank _ h)
 | succ k ih =>
   intro h
   rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,_⟩
   · exact ih _ bank skip
   · exact ih _ (extend bank (ordered_gate (bank _ ha) (bank _ hb) hz)) tail
   · omega
lemma flipped {M i j r s a z:Nat}
   (mi:M.testBit i=true) (mj:M.testBit j=true)
   (mr:M.testBit r=true) (ms:M.testBit s=true)
   (h₁:ordered i j a) (h₂:ordered j r a) (h₃:ordered r s a)
   (hz:z ∈ uopM M a):ordered i j z ∨ ordered r s z:=by
 simp only [uopM,Ba,Bf] at hz
 rcases hz with ⟨rfl,_⟩
 unfold ordered at *
 simp only [Ck,mi,mj,mr,ms]
 cases e₁:a.testBit i <;> cases e₂:a.testBit j <;> cases e₃:a.testBit r <;> cases e₄:a.testBit s <;> simp_all
lemma two_falls_exclude_one_not {M Aa i j r s:Nat}
   (mi:M.testBit i=true) (mj:M.testBit j=true)
   (mr:M.testBit r=true) (ms:M.testBit s=true)
   (fa:¬ ordered i j Aa) (fb:¬ ordered r s Aa)
   (k:Nat) (av:Ct)
   (bank:∀ w ∈ av,ordered i j w ∧ ordered j r w ∧ ordered r s w) :
   ¬ build (bopM M) (uopM M) Aa k 1 av:=by
 induction k generalizing av with
 | zero => intro h; exact fa (bank _ h).1
 | succ k ih =>
   intro h
   rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,a,ha,z,hz,tail⟩
   · exact ih _ bank skip
   · obtain ⟨a1,a2,a3⟩:=bank _ ha
     obtain ⟨b1,b2,b3⟩:=bank _ hb
     exact ih _ (extend bank ⟨ordered_gate a1 b1 hz,ordered_gate a2 b2 hz,ordered_gate a3 b3 hz⟩) tail
   · have hzero:nu=0:=by omega
     subst nu
     obtain ⟨h₁,h₂,h₃⟩:=bank _ ha
     rcases flipped mi mj mr ms h₁ h₂ h₃ hz with h | h
     · exact no_not fa _ _ (extend (fun w hw => (bank w hw).1) h) tail
     · exact no_not fb _ _ (extend (fun w hw => (bank w hw).2.2) h) tail
end Chain
namespace ReadOnce605
abbrev Pos (t:Nat):={p:Nat // t.testBit p=true}
abbrev Neg (t:Nat):={n:Nat // t.testBit n=false}
structure Coloring (t:Nat) (s:Ct) where
 f:Pos t → Neg t → Nat
 inside:∀ p n,f p n ∈ s
 pos:∀ p n,(f p n).testBit p.val=true
 neg:∀ p n,(f p n).testBit n.val=false
 rect:∀ p n q m,f p n = f q m → f p m = f p n
lemma splitColor {s:Ct} {t a b z:Nat} {Af:Ct}
   (hs:s = insert a (insert b Af)) (ha:a ∉ Af) (hb:b ∉ Af)
   (c:Coloring t (insert z Af))
   (κ:Pos t → Neg t → Nat) (choice:∀ p n,κ p n = a ∨ κ p n = b)
   (rectangle:∀ p n q m,κ p n = κ q m → κ p m = κ p n)
   (bits:∀ p n,c.f p n = z → (κ p n).testBit p.val=true ∧ (κ p n).testBit n.val=false) :
   Nonempty (Coloring t s):=by
 let g (p:Pos t) (n:Neg t):=if c.f p n = z then κ p n else c.f p n
 have hg (p:Pos t) (n:Neg t) (hz:c.f p n ≠ z):c.f p n ∈ Af:=
   (Bc.mp (c.inside p n)).resolve_left hz
 have hnot (p:Pos t) (n:Neg t):κ p n ∉ Af:=by
   rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
 refine ⟨⟨g,?_,?_,?_,?_⟩⟩
 · intro p n; rw [hs]; dsimp [g]; split_ifs with h
   · rcases choice p n with v | v <;> simp [v]
   · exact Bd (Bd (hg p n h))
 · intro p n; dsimp [g]; split_ifs with h
   · exact (bits p n h).1
   · exact c.pos p n
 · intro p n; dsimp [g]; split_ifs with h
   · exact (bits p n h).2
   · exact c.neg p n
 · intro p n q m eq
   by_cases u:c.f p n = z <;> by_cases v:c.f q m = z
   · have same:=c.rect p n q m (u.trans v.symm)
     simpa only [g,u,same,ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
   · have h:κ p n = c.f q m:=by simpa only [g,u,v,ite_true,ite_false] using eq
     exact False.elim (hnot p n (h ▸ hg q m v))
   · have h:c.f p n = κ q m:=by simpa only [g,u,v,ite_true,ite_false] using eq
     exact False.elim (hnot q m (h ▸ hg p n u))
   · have h:c.f p n = c.f q m:=by simpa only [g,u,v,ite_false] using eq
     have cross:=c.rect p n q m h
     simp only [g,cross,u,ite_false]
lemma tightColor {M t nu:Nat} {zs:Cr} {s:Ct}
   (h:liveTrace (bopM M) (uopM M) t nu zs s) (hc:s.card = zs.length+1) :
   Nonempty (Coloring t s):=by
 induction zs generalizing nu s with
 | nil =>
   change s = {t} at h
   exact ⟨⟨fun _ _ => t,fun _ _ => by simp [h],fun p _ => p.property,fun _ n => n.property,fun _ _ _ _ _ => rfl⟩⟩
 | cons z zs ih =>
   rcases h with ⟨_,isU,⟨A,Af,hok,hout,hs,rfl⟩,tail⟩
   have hz:z ∉ Af:=fun h => hout (hs ▸ Bj _ h)
   have hu:=AP A Af
   cases isU
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,hab,rfl,op⟩
     have ht:=liveTrace_card tail; rw [AM hz] at ht
     have hs':s = insert a (insert b Af):=by rw [hs]; ext x; simp
     have hup:=AL a ({b}:Ct)
     simp only [AO] at hup
     have hc':(insert z Af).card = zs.length+1:=by
       rw [AM hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
     have hsize:s.card = Af.card+2:=by rw [AM hz] at hc'; simp only [List.length_cons] at hc; omega
     have ha:a ∉ Af:=by
       intro hh; have h:a ∈ insert b Af:=Bd hh
       rw [hs',AW h] at hsize
       have:=AL b Af; omega
     have hb:b ∉ Af:=by
       intro hh; rw [hs',AW hh] at hsize
       have:=AL a Af; omega
     obtain ⟨c⟩:=ih tail hc'
     have hop:=(Ba.mp op).1
     rcases Bc.mp hop with e | e
     · subst z
       apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
       · intro p n; cases a.testBit n.val <;> simp
       · intro p n q m e; exact e.symm
       · intro p n e
         have hp:=c.pos p n; have hn:=c.neg p n
         rw [e,Nat.testBit_and] at hp hn
         cases ap:a.testBit p.val <;> cases an:a.testBit n.val <;> simp_all
     · have ee:=Bf.mp e; subst z
       apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
       · intro p n; cases a.testBit p.val <;> simp
       · intro p n q m e; rfl
       · intro p n e
         have hp:=c.pos p n; have hn:=c.neg p n
         rw [e,Nat.testBit_or] at hp hn
         cases ap:a.testBit p.val <;> cases an:a.testBit n.val <;> simp_all
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,_⟩
     rcases tail with ⟨_,_,tail'⟩
     have ht:=liveTrace_card tail'; rw [AM hz] at ht
     rw [hs] at hc; simp only [AO,List.length_cons] at hu hc; omega
lemma noWitness {t:Nat} {ws:Cu} {v:Witness} (h:validate t ws v=true)
   (c:Coloring t (ws.map W.tt).toFinset):False:=by
 simp only [validate,AA,AG] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩:=h
 have owner {a:Nat} (p:Pos t) (n:Neg t) (one:onlyWire ws a p.val n.val=true):c.f p n = a:=by
   obtain ⟨w,hw,hh⟩:=BH.mp (BJ.mp (c.inside p n))
   have hv:=Bp.mp one w hw
   rw [hh] at hv
   simpa only [c.pos,c.neg,AH,Bool.true_and,AI,Bool.or_false,BQ] using hv
 let p:Pos t:=⟨v.p,hp⟩
 let n:Neg t:=⟨v.n,hn⟩
 let m1:Neg t:=⟨v.m1,hm1⟩
 let q1:Pos t:=⟨v.q1,hq1⟩
 let m2:Neg t:=⟨v.m2,hm2⟩
 let q2:Pos t:=⟨v.q2,hq2⟩
 have A:=(c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
 have B:=(c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
 have ne:v.a ≠ v.b:=by intro e; simp [e] at hab
 exact ne (A.symm.trans B)
lemma block_sound {M t k nu ls:Nat} {ws:Cu} {zs:Cr}
   (hn:(ws.map W.tt).Nodup) (hl:zs.length ≤ k)
   (tr:livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
   ¬ block M t k ws=true:=by
 intro h
 simp only [block,AA] at h
 obtain ⟨⟨_,hsize⟩,hbad⟩:=h
 have hcard:(ws.map W.tt).toFinset.card = k+1:=by
   rw [BL hn,BA]
   simpa only [lenW_eq,BQ] using hsize
 have trace:=livePor_to_trace tr
 have hc:=liveTrace_card trace
 have hlen:(ws.map W.tt).toFinset.card = zs.length+1:=by omega
 obtain ⟨c⟩:=tightColor trace hlen
 cases e:hint M ws with
 | none => simp [e] at hbad
 | some v => exact noWitness (by simpa [e] using hbad) c
lemma falls_sound {M t:Nat} {ws:Cu} {ls:Nat} {zs:Cr} {v:Fall}
   (h:falls M t ws v=true)
   (tr:livePor (bopM M) (uopM M) t 1 ls zs (ws.map W.tt).toFinset):False:=by
 simp only [falls,AA,AG,Bp] at h
 obtain ⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,⟨⟨⟨ta,tb⟩,tc⟩,td⟩⟩,hw⟩:=h
 apply Chain.two_falls_exclude_one_not ma mb mc md (fun h => h ⟨ta,tb⟩) (fun h => h ⟨tc,td⟩)
   zs.length (ws.map W.tt).toFinset _ (liveTrace_to_build (livePor_to_trace tr))
 intro w mem
 obtain ⟨a,ha,rfl⟩:=BH.mp (BJ.mp mem)
 have hh:=hw a ha
 unfold Chain.ordered
 rcases hh with ⟨⟨h1,h2⟩,h3⟩
 constructor
 · rintro ⟨x,y⟩; simp [x,y] at h1
 constructor
 · rintro ⟨x,y⟩; simp [x,y] at h2
 · rintro ⟨x,y⟩; simp [x,y] at h3
lemma boundary_sound {M t nu k Ab ls:Nat} {ws:Cu} {zs:Cr}
   (tr:livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
   ¬ boundary M t nu k Ab ws=true:=by
 intro h
 simp only [boundary,AA,beq_iff_eq] at h
 obtain ⟨⟨hn,_⟩,bad⟩:=h
 subst nu
 simp only [inspect,st_eq] at bad
 split at bad
 · contradiction
 split at bad
 · contradiction
 · exact falls_sound bad tr
end ReadOnce605
namespace SlackTwo
inductive Tag where | pos | neg | box deriving DecidableEq
abbrev Up (w i j:Nat):=w.testBit i=true ∧ w.testBit j=false
abbrev Has (s:Ct) (c:Nat → Tag) (d:Tag) (i j:Nat):=∃ w ∈ s,c w = d ∧ Up w i j
abbrev Good (M t:Nat) (A:Cp):=∀ v ∈ A,M.testBit v.1=true ∧ t.testBit v.1=true ∧ M.testBit v.2=true ∧ t.testBit v.2=false
structure Shape (A:Cp) (s:Ct) where
 color:Nat → Tag
 stem:Nat
 monotone:∀ i j,Up stem i j → Has s color .box i j
 covers:∀ v ∈ A,Has s color .pos v.1 v.2 ∨ Has s color .neg v.2 v.1 ∨ stem.testBit v.1 ≠ stem.testBit v.2
abbrev Signed (A:Cp) (s:Ct) (c:Nat → Tag):=∀ v ∈ A,Has s c .pos v.1 v.2 ∨ Has s c .neg v.2 v.1
lemma fromSigned {A s c} (h:Signed A s c):Nonempty (Shape A s):=
 ⟨⟨c,0,by intro i j h; simp [Up] at h,fun v hv => (h v hv).imp_right Or.inl⟩⟩
lemma tightAll {A M t nu zs s} (hp:Good M t A) (tr:liveTrace (bopM M) (uopM M) t nu zs s) (card:s.card = zs.length+1):∀ v ∈ A,∃ w ∈ s,Up w v.1 v.2:=by
 intro v hv
 have hv':=hp v hv
 exact liveTrace_tight (fun w => Up w v.1 v.2) ⟨hv'.2.1,hv'.2.2.2⟩ (bopM_mon M v.1 v.2) tr card
lemma smallSigned {A M t nu zs s} (hp:Good M t A) (tr:liveTrace (bopM M) (uopM M) t nu zs s) (le:zs.length ≤ s.card):∃ c,Signed A s c:=by
 by_cases h:s.card = zs.length
 · obtain ⟨R,S,rsub,ssub,di,cv⟩:=liveTrace_slack1_split hp zs s tr h
   refine ⟨fun w => if w ∈ R then .pos else .neg,?_⟩
   intro v hv
   obtain ⟨i,hi,ev⟩:=List.mem_iff_getElem.mp hv
   subst v
   rcases cv i hi with ⟨w,hw,up⟩ | ⟨w,hw,up⟩
   · exact Or.inl ⟨w,rsub hw,by simp [hw],up⟩
   · exact Or.inr ⟨w,ssub hw,by simp [AR.mp di hw],⟨up.2,up.1⟩⟩
 · have card:=liveTrace_card tr
   refine ⟨fun _ => .pos,fun v hv => ?_⟩
   obtain ⟨w,hw,up⟩:=tightAll hp tr (by omega) v hv
   exact Or.inl ⟨w,hw,rfl,up⟩
abbrev Merge (z a b:Nat):=∀ i j,Up z i j → Up a i j ∨ Up b i j
lemma liftMerge {A s Af:_} {z a b:Nat} (c:Shape A (insert z Af)) (ha:a ∈ s) (hb:b ∈ s) (hr:Af ⊆ s) (an:a ∉ Af) (bn:b ∉ Af) (merge:Merge z a b):Nonempty (Shape A s):=by
 let d:=fun w => if w=a ∨ w=b then c.color z else c.color w
 have trans {tag i j} (h:Has (insert z Af) c.color tag i j):Has s d tag i j:=by
   obtain ⟨w,hw,col,up⟩:=h
   rcases Bc.mp hw with rfl | hwr
   · rcases merge i j up with ua | ub
     · exact ⟨a,ha,by simpa [d] using col,ua⟩
     · exact ⟨b,hb,by simpa [d] using col,ub⟩
   · have ea:w ≠ a:=fun e => an (e ▸ hwr)
     have eb:w ≠ b:=fun e => bn (e ▸ hwr)
     exact ⟨w,hr hwr,by simpa [d,ea,eb] using col,up⟩
 exact ⟨⟨d,c.stem,fun i j up => trans (c.monotone i j up),fun v hv => (c.covers v hv).imp trans (Or.imp_left trans)⟩⟩
lemma singleReuse {A s Af:_} {z x y:Nat} {c:Nat → Tag} (signed:Signed A (insert z Af) c) (hx:x ∈ s) (hy:y ∈ s) (hr:Af ⊆ s) (xy:x ≠ y) (yn:y ∉ Af) (merge:Merge z x y):Nonempty (Shape A s):=by
 let d:=fun w => if w=x then Tag.box else if w=y then c z else c w
 have trans {tag i j} (h:Has (insert z Af) c tag i j):Has s d tag i j ∨ x.testBit i ≠ x.testBit j:=by
   obtain ⟨w,hw,col,up⟩:=h
   rcases Bc.mp hw with rfl | hwr
   · rcases merge i j up with ux | uy
     · exact Or.inr (by simp [ux.1,ux.2])
     · exact Or.inl ⟨y,hy,by simpa [d,Ne.symm xy] using col,uy⟩
   · by_cases eq:w=x
     · subst w; exact Or.inr (by simp [up.1,up.2])
     · have ey:w ≠ y:=fun e => yn (e ▸ hwr)
       exact Or.inl ⟨w,hr hwr,by simpa [d,eq,ey] using col,up⟩
 refine ⟨⟨d,x,fun i j up => ⟨x,hx,by simp [d],up⟩,fun v hv => ?_⟩⟩
 rcases signed v hv with pos | neg
 · rcases trans pos with h | h
   · exact Or.inl h
   · exact Or.inr (Or.inr h)
 · rcases trans neg with h | h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Ne.symm h))
lemma traceShape {M t:Nat} {A:Cp} (hp:Good M t A) {nu zs s}
   (tr:liveTrace (bopM M) (uopM M) t nu zs s) (hn:nu ≤ 1) (len:zs.length ≤ s.card+1):Nonempty (Shape A s):=by
 induction zs generalizing nu s with
 | nil =>
   obtain ⟨c,cv⟩:=smallSigned hp tr (by simp)
   exact fromSigned cv
 | cons z zs ih =>
   rcases tr with ⟨_,u,⟨inputs,Af,hok,hout,hs,rfl⟩,tail⟩
   have sub:Af ⊆ s:=fun w hw => hs ▸ Bj _ hw
   have zn:z ∉ Af:=fun h => hout (sub h)
   have hc:=AM zn
   simp only [List.length_cons] at len
   cases u
   · simp only [Au,AF,↓reduceIte] at hok
     rcases hok with ⟨a,b,ab,rfl,bop⟩
     have ha:a ∈ s:=hs ▸ Bi _ (by simp)
     have hb:b ∈ s:=hs ▸ Bi _ (by simp)
     have hcard:s = insert a (insert b Af):=by rw [hs]; ext; simp
     have op:Merge z a b:=fun i j => bopM_mon M i j a b z bop
     by_cases ar:a ∈ Af
     · by_cases br:b ∈ Af
       · have sr:s = Af:=by simpa only [AW br,AW ar] using hcard
         have tcard:=liveTrace_card tail
         have tx:(insert z Af).card = zs.length+1:=by rw [sr] at len; omega
         apply fromSigned (c:=fun _ => .pos)
         intro v hv
         obtain ⟨w,hw,up⟩:=tightAll hp tail tx v hv
         rcases Bc.mp hw with rfl | hwr
         · rcases op _ _ up with ua | ub
           · exact Or.inl ⟨a,ha,rfl,ua⟩
           · exact Or.inl ⟨b,hb,rfl,ub⟩
         · exact Or.inl ⟨w,sub hwr,rfl,up⟩
       · have eqc:s.card = Af.card+1:=by rw [hcard,AV,AW ar,AM br]
         obtain ⟨c,cv⟩:=smallSigned hp tail (by omega)
         exact singleReuse cv ha hb sub ab br op
     · by_cases br:b ∈ Af
       · have eqc:s.card = Af.card+1:=by rw [hcard,AW br,AM ar]
         obtain ⟨c,cv⟩:=smallSigned hp tail (by omega)
         exact singleReuse cv hb ha sub (Ne.symm ab) ar (fun i j h => (op i j h).symm)
       · have eqc:s.card = Af.card+2:=by
           rw [hcard,AM (by simp [ab,ar]),AM br]
         obtain ⟨shape⟩:=ih tail hn (by omega)
         exact liftMerge shape ha hb sub ar br op
   · simp only [Au,↓reduceIte] at hok
     rcases hok with ⟨a,rfl,un⟩
     rcases tail with ⟨u,eq,tl⟩
     have eq0:u=0:=by omega
     subst u
     have ha:a ∈ s:=hs ▸ Bi _ (by simp)
     let c:=fun w => if w=a then Tag.box else .pos
     refine ⟨⟨c,a,fun i j h => ⟨a,ha,by simp [c],h⟩,fun v hv => ?_⟩⟩
     have h:=hp v hv
     obtain ⟨w,hw,up⟩:=liveTrace_zero_separates (fun w => Up w v.1 v.2) ⟨h.2.1,h.2.2.2⟩ (bopM_mon M v.1 v.2) tl
     rcases Bc.mp hw with rfl | hwr
     · exact Or.inr (Or.inr (uopM_sep M _ _ h.1 h.2.2.1 a w un (by simp [up.1,up.2])))
     · by_cases ea:w=a
       · subst w; exact Or.inr (Or.inr (by simp [up.1,up.2]))
       · exact Or.inl ⟨w,sub hwr,by simp [c,ea],up⟩
abbrev points (m t:Nat):=mkPairs m t (List.range 64)
abbrev wires (ws:Cu):=(ws.map W.tt).toFinset
lemma pair_mem {m t i j} (h:pairOK m t i j=true):(i,j) ∈ points m t:=by
 simp only [pairOK,AA,decide_eq_true_eq,AG] at h
 simp only [points,mkPairs,BG,BF,BH,List.mem_range,AA,AG]
 exact ⟨i,⟨h.1.1.1.1.1,h.1.1.1.2,h.1.1.2⟩,j,⟨h.1.1.1.1.2,h.1.2,h.2⟩,rfl⟩
lemma only_sound {ws w i j v} (h:only ws w i j=true) (mem:v ∈ wires ws) (ne:v.testBit i ≠ v.testBit j):v=w:=by
 obtain ⟨z,hz,rfl⟩:=BH.mp (BJ.mp mem)
 have hv:=Bp.mp h z hz
 simpa [ne] using hv
lemma stem_sep {A s} (sh:Shape A s) {i j} (hd:sh.stem.testBit i ≠ sh.stem.testBit j):∃ w ∈ s,sh.color w = .box ∧ w.testBit i ≠ w.testBit j:=by
 by_cases hi:sh.stem.testBit i=true
 · have hj:sh.stem.testBit j=false:=by cases e:sh.stem.testBit j <;> simp_all
   obtain ⟨w,hw,clr,u,v⟩:=sh.monotone i j ⟨hi,hj⟩
   exact ⟨w,hw,clr,by simp [u,v]⟩
 · have hi':sh.stem.testBit i=false:=AE.mpr hi
   have hj:sh.stem.testBit j=true:=by cases e:sh.stem.testBit j <;> simp_all
   obtain ⟨w,hw,clr,u,v⟩:=sh.monotone j i ⟨hj,hi'⟩
   exact ⟨w,hw,clr,by simp [u,v]⟩
lemma force_box {m t ws v} (sh:Shape (points m t) (wires ws)) (h:forceOK m t ws v=true):sh.color v.wire = .box:=by
 simp only [forceOK,AA,AG] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,wp⟩,wn⟩,wp'⟩,wn'⟩,uf⟩,ub⟩:=h
 have one {i j} (hp:pairOK m t i j=true) (unique:only ws v.wire i j=true) :
     (sh.color v.wire = .pos ∧ Up v.wire i j) ∨ (sh.color v.wire = .neg ∧ Up v.wire j i) ∨ sh.color v.wire = .box:=by
   rcases sh.covers (i,j) (pair_mem hp) with ⟨w,hw,cl,p,n⟩ | ⟨w,hw,cl,n,p⟩ | d
   · have eq:=only_sound unique hw (by simp [p,n]); subst w; exact Or.inl ⟨cl,p,n⟩
   · have eq:=only_sound unique hw (by simp [p,n]); subst w; exact Or.inr (Or.inl ⟨cl,n,p⟩)
   · obtain ⟨w,hw,cl,dif⟩:=stem_sep sh d
     have eq:=only_sound unique hw dif; subst w; exact Or.inr (Or.inr cl)
 have f:=one hp uf
 have b:=one hn ub
 rcases f with ⟨cl,fr⟩ | ⟨cl,fr⟩ | cl
 · rcases b with ⟨_,br⟩ | ⟨cn,_⟩ | bx
   · simp [Up,wp'] at br
   · simp [cl] at cn
   · exact bx
 · simp [Up,wn] at fr
 · exact cl
lemma ord_sound {w i j} (h:ord w i j=true):¬ Up w i j:=by
 intro u; simp [ord,u.1,u.2] at h

namespace Anchor
def tag (b:Bool):Tag:=if b then .pos else .neg
lemma blockSound {m t ws b} (sh:Shape (points m t) (wires ws))
   (ok:blockOK m t ws b=true):sh.color b.wire ≠ tag b.pos:=by
 simp only [blockOK,AA,beq_iff_eq] at ok
 obtain ⟨⟨⟨hp,hu⟩,wp⟩,wn⟩:=ok
 intro he
 rcases sh.covers (b.p,b.n) (pair_mem hp) with ⟨w,hw,cl,hp,hn⟩ | ⟨w,hw,cl,hn,hp⟩ | ne
 · have eq:=only_sound hu hw (by simp [hp,hn])
   subst w
   cases hh:b.pos <;> simp_all [tag]
 · have eq:=only_sound hu hw (by simp [hp,hn])
   subst w
   cases hh:b.pos <;> simp_all [tag]
 · obtain ⟨w,hw,cl,dif⟩:=stem_sep sh ne
   have eq:=only_sound hu hw dif
   subst w
   cases hh:b.pos <;> simp_all [tag]
lemma banSound {m t ws bs w side} (sh:Shape (points m t) (wires ws))
   (all:bs.all (blockOK m t ws)=true) (h:banned bs w side=true):sh.color w ≠ tag side:=by
 simp only [banned,Bq,AA,beq_iff_eq] at h
 obtain ⟨b,hb,rfl,rfl⟩:=h
 exact blockSound sh (Bp.mp all b hb)
lemma apartSound {m t ws bs p n} (sh:Shape (points m t) (wires ws))
   (all:bs.all (blockOK m t ws)=true) (h:apart m t ws bs p n=true) :
   sh.stem.testBit p ≠ sh.stem.testBit n:=by
 simp only [apart,AA] at h
 rcases sh.covers (p,n) (pair_mem h.1) with ⟨w,hw,cl,up⟩ | ⟨w,hw,cl,up⟩ | d
 · obtain ⟨v,hv,rfl⟩:=BH.mp (BJ.mp hw)
   have hh:=Bp.mp h.2 v hv
   simp only [AA,AJ] at hh
   rcases hh.1 with o | b
   · exact (ord_sound o up).elim
   · exact (banSound sh all b cl).elim
 · obtain ⟨v,hv,rfl⟩:=BH.mp (BJ.mp hw)
   have hh:=Bp.mp h.2 v hv
   simp only [AA,AJ] at hh
   rcases hh.2 with o | b
   · exact (ord_sound o up).elim
   · exact (banSound sh all b cl).elim
 · exact d
lemma leSound {m t ws i j} (sh:Shape (points m t) (wires ws))
   (h:leCell ws i j=true):¬ Up sh.stem i j:=by
 intro h'
 obtain ⟨w,hw,_,u⟩:=sh.monotone i j h'
 obtain ⟨v,hv,rfl⟩:=BH.mp (BJ.mp hw)
 exact ord_sound (Bp.mp h v hv) u
lemma triangleSound {m t ws c} (sh:Shape (points m t) (wires ws)) (h:triangleOK m t ws c=true):False:=by
 simp only [triangleOK,AA] at h
 obtain ⟨⟨⟨⟨all,mp⟩,pp⟩,nn⟩,level⟩:=h
 have mid:=apartSound sh all mp
 have left:=apartSound sh all pp
 have right:=apartSound sh all nn
 split at level
 · simp only [AA] at level
   have a:=leSound sh level.1
   have b:=leSound sh level.2
   cases A:sh.stem.testBit c.p <;> cases B:sh.stem.testBit c.n <;> cases C:sh.stem.testBit c.p' <;> cases D:sh.stem.testBit c.n' <;> simp_all [Up]
 · simp only [AA] at level
   have a:=leSound sh level.1
   have b:=leSound sh level.2
   cases A:sh.stem.testBit c.p <;> cases B:sh.stem.testBit c.n <;> cases C:sh.stem.testBit c.p' <;> cases D:sh.stem.testBit c.n' <;> simp_all [Up]
end Anchor
lemma prune_sound {m t k nu last zs ws}
   (nd:(ws.map W.tt).Nodup) (hp:livePor (bopM m) (uopM m) t nu last zs (ws.map W.tt).toFinset)
   (le:zs.length ≤ k):¬ prune m t nu k ws=true:=by
 intro h
 simp only [prune,AA] at h
 obtain ⟨⟨⟨hn,_⟩,lk⟩,cut⟩:=h
 have hn1:nu=1:=Nat.eq_of_beq_eq_true hn
 have len:lenW ws+1=k:=Nat.eq_of_beq_eq_true lk
 have cap:zs.length ≤ (wires ws).card+1:=by
   rw [wires,BL nd,BA]
   rw [lenW_eq] at len
   omega
 obtain ⟨sh⟩:=traceShape (valid_mkPairs m t (List.range 64)) (livePor_to_trace hp) (by omega) cap
 cases hw:Anchor.hint m ws with
 | none => simp [hw] at cut
 | some c => exact Anchor.triangleSound sh (by simpa [hw] using cut)
end SlackTwo
lemma noptF_complete {M Aa:ℕ} {avM_fn:ℕ → Cs} {Ab:Co} {Ac:Co}
   {nuL:ℕ}
   (ht0:Aa ≠ 0) (ht1:Aa ≠ M)
   (hp:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
                       M.testBit pq.2=true ∧ Aa.testBit pq.2=false)
   (hL_ok:∀ p ∈ Ac,p.1 &&& M = p.1 ∧ Aa &&& p.1 ≠ 0 ∧ Aa &&& p.1 ≠ p.1 ∧
     1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Aa &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
   ∀ (k nu ls pz:ℕ) (zs:Cq) (ws:Cu),
     (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M Ab Ac w) →
     LaneInv avM_fn Ac nuL nu k pz ws →
     livePor (bopM M) (uopM M) Aa nu ls zs (ws.map W.tt).toFinset →
     zs.length ≤ k →
     noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) k nu ls pz ws=true:=by
 intro k; induction k with
 | zero =>
   intro nu ls pz zs ws Ak _ _ Am An
   have hz0:zs = []:=Bu (by omega)
   subst hz0
   obtain ⟨x,rfl,hx⟩:=singleton_list_map Ak Am
   simp [noptF,isGoalW_eq,hx]
 | succ k ih =>
   cases k with
   | zero =>
     intro nu ls pz zs ws Ak _ _ Am An
     exact reach1W_complete Ak (livePor_to_trace Am) An
   | succ k =>
     cases k with
     | zero =>
       intro nu ls pz zs ws Ak hwf _ Am An
       exact reach2W_complete Ak (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace Am) An
     | succ k =>
       intro nu ls pz zs ws Ak hwf Al Am An
       rw [quad_step]
       have both:((ReadOnce605.block M Aa (k+3) ws||ReadOnce605.boundary M Aa nu (k+3) (2^Ab.length-1) ws||SlackTwo.prune M Aa nu (k+3) ws)||stateCut.test M Aa nu (k+3) ws) ≠ true:=by
         intro h; simp only [AJ] at h; exact h.elim (fun old => old.elim (fun v => v.elim (ReadOnce605.block_sound Ak An Am) (ReadOnce605.boundary_sound Am)) (SlackTwo.prune_sound Ak Am An)) (stateCut.sound Ak Am An)
       rw [if_neg both]
       change Bool.rec (motive:=fun _ => Bool)
         (stepF M Aa (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) nu)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) (Nat.sub nu 1)) ls pz ws)
         (stepF0 M Aa (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) 0) ls pz ws)
         (Nat.beq nu 0)=true
       cases hnu0:Nat.beq nu 0
       · dsimp only
         have hst:=stepF_eq M Aa (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) nu)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) (Nat.sub nu 1)) ⟨ls,pz,ws⟩
         rw [hst]; simp only [AJ]
         by_cases hg:ws.map W.tt = [Aa]
         · left; left; simp [isGoalW_eq,hg]
         · obtain ⟨isU,nu',c,hc,hnu_eq,zs',_,An',hnc,hwfc,hinvc,hporc⟩:=
             step_kidsL hp hL_ok Ak hwf Al Am An hg
           simp only [hnu0,AF,↓reduceIte] at hc
           cases isU
           · simp only [AF,↓reduceIte] at hc hnu_eq
             subst nu'
             left; right; rw [Bq]
             exact ⟨c,hc,ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc An'⟩
           · simp only [↓reduceIte] at hc hnu_eq
             have hnu'_sub:Nat.sub nu 1 = nu':=by rw [hnu_eq]; rfl
             right; rw [Bq]
             exact ⟨c,hc,hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc An'⟩
       · have hnu0':nu=0:=BQ.mp hnu0
         dsimp only
         have hst:=stepF0_eq M Aa (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2)
           (noptF M Aa (M ^^^ Aa) (2 ^ Ab.length - 1) (packedGuard Ac.length) (k+2) 0) ⟨ls,pz,ws⟩
         rw [hst]; simp only [AJ]
         by_cases hg:ws.map W.tt = [Aa]
         · left; simp [isGoalW_eq,hg]
         · obtain ⟨isU,nu',c,hc,hnu_eq,zs',_,An',hnc,hwfc,hinvc,hporc⟩:=
             step_kidsL hp hL_ok Ak hwf Al Am An hg
           simp only [hnu0,↓reduceIte] at hc
           have hnotU:isU=false:=by
             cases isU
             · rfl
             · simp at hnu_eq; omega
           subst hnotU
           have hnu'0:nu'=0:=by simp at hnu_eq; omega
           subst hnu'0
           right; rw [Bq]
           exact ⟨c,hc,ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc An'⟩
def packFlatA (tt:ℕ):Co → ℕ
 | [] => 0
 | (m,_)::Af => (if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64 * packFlatA tt Af
def packFlatB (tt:ℕ):Co → ℕ
 | [] => 0
 | (m,_)::Af => (if Nat.beq (Nat.land tt m) m then 1 else 0)+64 * packFlatB tt Af
lemma packFlatA_bitLane (tt:ℕ) (Ac:Co) :
   bitLane (packFlatA tt Ac) Ac.length (fun l => tt &&& (Ac.getD l (0,0)).1=0):=by
 induction Ac with
 | nil => exact ⟨by simp [packFlatA],fun l hl => by simp at hl⟩
 | cons p Af ih =>
   unfold packFlatA
   have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
   refine ⟨?_,fun l hl => ?_⟩
   · simp only [List.length_cons,Cb,BX]; have:=ih.1; omega
   · cases l with
     | zero =>
       rw [laneVal_zero]; simp only [Bx]
       have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64 * packFlatA tt Af) % 64 =
           (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he => ?_⟩
       simpa [BQ,land_eq] using he
     | succ l =>
       rw [laneVal_succ]
       have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64 * packFlatA tt Af) / 64 =
           packFlatA tt Af:=by omega
       rw [hd]; simpa [Bw] using ih.2 l (BW hl)
lemma packFlatB_bitLane (tt:ℕ) (Ac:Co) :
   bitLane (packFlatB tt Ac) Ac.length (fun l => tt &&& (Ac.getD l (0,0)).1 = (Ac.getD l (0,0)).1):=by
 induction Ac with
 | nil => exact ⟨by simp [packFlatB],fun l hl => by simp at hl⟩
 | cons p Af ih =>
   unfold packFlatB
   have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
   refine ⟨?_,fun l hl => ?_⟩
   · simp only [List.length_cons,Cb,BX]; have:=ih.1; omega
   · cases l with
     | zero =>
       rw [laneVal_zero]; simp only [Bx]
       have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64 * packFlatB tt Af) % 64 =
           (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he => ?_⟩
       simpa [BQ,land_eq] using he
     | succ l =>
       rw [laneVal_succ]
       have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64 * packFlatB tt Af) / 64 =
           packFlatB tt Af:=by omega
       rw [hd]; simpa [Bw] using ih.2 l (BW hl)
lemma sumC_props {M:ℕ} {Ab:Co} {Ac:Co}
   {ws:Cu} (hwf:∀ w ∈ ws,WWF M Ab Ac w) (hlen:ws.length ≤ 63) :
   sumC ws < 64 ^ Ac.length ∧
   ∀ l < Ac.length,laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:=by
 induction ws with
 | nil =>
   exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _ => ⟨by simp [sumC,sumLaneC,laneVal_eq],by simp [sumLaneC]⟩⟩
 | cons w Af ih =>
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x ∈ Af,WWF M Ab Ac x:=fun x hx => hwf x (BD _ hx)
   have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen; omega)
   have hc_bl:=WWF_c_bitLane hwf_w
   have hadd:=laneVal_add_packed Ac.length w.c (sumC Af) hc_bl.1 hlt_r (fun l hl => by
     have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
     simp only [List.length_cons] at hlen; omega)
   refine ⟨hadd.1,fun l hl => ?_⟩
   change laneVal (w.c+sumC Af) l = laneVal w.c l+sumLaneC Af l ∧
     laneVal w.c l+sumLaneC Af l ≤ Af.length+1
   rw [hadd.2 l hl,(hl_r l hl).1]
   have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
   exact ⟨rfl,by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def CELL_FULL:ℕ:=0xfffffffff
def TARGET_FULL:ℕ:=0x1a40cf6b
lemma hCELL_def:CELL_FULL=2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):CELL_FULL.testBit r = decide (r < NM):=by
 rw [hCELL_def,Cj]
def allCells:List (Fin 6 × Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:Cq:=[63,4032,258048,16515072,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
def avM (M:ℕ):Cs:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k nu:ℕ):Prop:=¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)
def checkW (M:ℕ) (Ab:Co) (Ac:Co) (w:W):Bool:=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (loOf Ab w.tt)&&Nat.beq w.hi (hiOf Ab w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (packFlatA w.tt Ac)&&Nat.beq w.b (packFlatB w.tt Ac) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (Ab:Co) (Ac:Co) (w:ℕ):W:=
 let lo:=loOf Ab w
 let hi:=hiOf Ab w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=packFlatA w Ac
 let b:=packFlatB w Ac
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def dedupNat:Cq → Cq → Cq
 | [],acc => acc.reverse
 | x::xs,acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x::acc)
lemma checkW_WWF {M:ℕ} {Ab:Co} {Ac:Co} {w:W}
   (h:checkW M Ab Ac w=true):WWF M Ab Ac w:=by
 unfold checkW at h
 simp only [AA,AG,BQ,land_eq,lor_eq,xor_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 · rw [ha]; exact packFlatA_bitLane w.tt Ac
 · rw [hb]; exact packFlatB_bitLane w.tt Ac
def step (w:List Bool) (g:Gate):List Bool:=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w => w.getD i false)
lemma getD_map_row (W:List (List Bool)) (i r:ℕ) :
   (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases W[r]? <;> simp
lemma beh_testBit (W:List (List Bool)) (i r:ℕ) :
   (beh W i).testBit r = (W.getD r []).getD i false:=by
 rw [beh,testBit_enc,getD_map_row]
lemma row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact Bz h
lemma row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length ≤ r):W.getD r [] = []:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i ≠ w.length) :
   (step w g).getD i false = w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 · rw [List.getElem?_append_left h]
 · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
lemma getD_step_eq {w:List Bool} {g:Gate} :
   (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
lemma mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
   (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < W.length
 · simp [h]
 · simp [h]
lemma beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L) (g:Gate) {i:ℕ}
   (hi:i ≠ L):beh (W.map (fun w => step w g)) i = beh W i:=by
 apply BT; intro r
 rw [beh_testBit,beh_testBit,mapstep_row]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
 · simp only [h,↓reduceIte]; rw [row_of_ge (BU h)]
lemma beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L) {i:ℕ}
   (hi:L ≤ i):beh W i=0:=by
 apply BT; intro r
 rw [beh_testBit,Nat.zero_testBit]
 by_cases h:r < W.length
 · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
 · rw [row_of_ge (BU h)]; rfl
lemma beh_ltNM {W:List (List Bool)} (hN:W.length = NM) (i r:ℕ) (hr:NM ≤ r) :
   (beh W i).testBit r=false:=by
 rw [beh_testBit,row_of_ge (by omega)]; rfl
lemma land_CELL {x:ℕ} (hx:∀ r,NM ≤ r → x.testBit r=false):x &&& CELL_FULL = x:=by
 apply BT; intro r
 rw [Cf,testBit_CELL]
 by_cases h:r < NM <;> simp [h]; exact hx r (BU h)
lemma lor_CELL {x:ℕ} (hx:∀ r,NM ≤ r → x.testBit r=false):x ||| CELL_FULL = CELL_FULL:=by
 apply BT; intro r
 rw [Cg,testBit_CELL]
 by_cases h:r < NM <;> simp [h]; exact hx r (BU h)
def okGateN (g:Gate):Prop:=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2
lemma beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L)
   (hN:W.length = NM) (g:Gate) (z:ℕ)
   (hz:∀ r,(r < NM → z.testBit r =
       g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
     (NM ≤ r → z.testBit r=false)) :
   beh (W.map (fun w => step w g)) L = z:=by
 apply BT; intro r
 rw [beh_testBit,mapstep_row]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]
   have:=getD_step_eq (w:=W.getD r []) (g:=g)
   rw [hl _ (row_of_lt h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
lemma gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L)
   (hN:W.length = NM) (av:Cs) (Al:∀ i,inAvailM CELL_FULL av (beh W i))
   (g:Gate) (hg:okGateN g) :
   ∃ z,(inAvailM CELL_FULL av z ∨ (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
       (g.op = GateOp.not ∧ ∃ a ∈ av,z ∈ uopM CELL_FULL a)) ∧
     beh (W.map (fun w => step w g)) L = z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=beh_ltNM hN
 have hmk:∀ r,NM ≤ r → CELL_FULL.testBit r=false:=fun r hr => by rw [testBit_CELL]; simp; omega
 have hmk':∀ r,r < NM → CELL_FULL.testBit r=true:=fun r hr => by rw [testBit_CELL]; simp; omega
 match inputs,hlen with
 | [],_ =>
   rcases hop with rfl | rfl | rfl
   · refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
   · refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
     intro r; exact ⟨fun _ => by simp [GateOp.eval],fun _ => by simp⟩
   · refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i,Or.inl (Al i),beh_new hl hN _ _ ?_⟩
     intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
   · refine ⟨beh W i,Or.inl (Al i),beh_new hl hN _ _ ?_⟩
     intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
   · refine ⟨CELL_FULL ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
     · rcases Al i with h0 | h1 | Ax
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:CELL_FULL ^^^ beh W i=0
         · exact Or.inl (Or.inl hz0)
         · by_cases hz1:CELL_FULL ^^^ beh W i = CELL_FULL
           · exact Or.inl (Or.inr (Or.inl hz1))
           · exact Or.inr (Or.inr ⟨rfl,beh W i,Ax,Ba.mpr ⟨Bg _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr => by simp [Ck,hmk' r hr,beh_testBit,GateOp.eval],
         fun hr => by simp [Ck,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i &&& beh W j,?_,beh_new hl hN _ _ ?_⟩
     · by_cases hz0:beh W i &&& beh W j=0
       · exact Or.inl (Or.inl hz0)
       · by_cases hz1:beh W i &&& beh W j = CELL_FULL
         · exact Or.inl (Or.inr (Or.inl hz1))
         · rcases Al i with hi0 | hi1 | him
           · simp [hi0] at hz0
           · left; rw [hi1,BO,land_CELL (hi j)]; exact Al j
           · rcases Al j with hj0 | hj1 | hjm
             · simp [hj0] at hz0
             · left; rw [hj1,land_CELL (hi i)]; exact Al i
             · by_cases he:beh W i = beh W j
               · left; rw [he,BP]; exact Al j
               · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Ba.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr]⟩
   · refine ⟨beh W i ||| beh W j,?_,beh_new hl hN _ _ ?_⟩
     · by_cases hz0:beh W i ||| beh W j=0
       · exact Or.inl (Or.inl hz0)
       · by_cases hz1:beh W i ||| beh W j = CELL_FULL
         · exact Or.inl (Or.inr (Or.inl hz1))
         · rcases Al i with hi0 | hi1 | him
           · left; rw [hi0,Nat.zero_or]; exact Al j
           · rw [hi1,BZ,lor_CELL (hi j)] at hz1; exact absurd rfl hz1
           · rcases Al j with hj0 | hj1 | hjm
             · left; rw [hj0,Ca]; exact Al i
             · rw [hj1,lor_CELL (hi i)] at hz1; exact absurd rfl hz1
             · by_cases he:beh W i = beh W j
               · left; rw [he,Nat.or_self]; exact Al j
               · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Ba.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr,hi j r hr]⟩
   · refine ⟨CELL_FULL ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
     · rcases Al i with h0 | h1 | Ax
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:CELL_FULL ^^^ beh W i=0
         · exact Or.inl (Or.inl hz0)
         · by_cases hz1:CELL_FULL ^^^ beh W i = CELL_FULL
           · exact Or.inl (Or.inr (Or.inl hz1))
           · exact Or.inr (Or.inr ⟨rfl,beh W i,Ax,Ba.mpr ⟨Bg _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr => by simp [Ck,hmk' r hr,beh_testBit,GateOp.eval],
         fun hr => by simp [Ck,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h => simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool):=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
lemma stepAll_eq (gs:List Gate) :
   ∀ W,stepAll gs W = W.map (fun w => gs.foldl step w):=by
 induction gs with
 | nil => intro W; simp [stepAll]
 | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih,BB]; rfl
def isNotOp:GateOp → Bool
 | GateOp.not => true
 | _ => false
def uCount (gs:List Gate):ℕ:=
 (gs.filter fun (g:Gate) => isNotOp g.op).length
lemma to_buildM (gs:List Gate) (hg:∀ g ∈ gs,okGateN g)
   (ht0:TARGET_FULL ≠ 0) (ht1:TARGET_FULL ≠ CELL_FULL) :
   ∀ (L:ℕ) (W:List (List Bool)) (av:Cs),(∀ w ∈ W,w.length = L) → W.length = NM →
     (∀ i,inAvailM CELL_FULL av (beh W i)) → ∀ o,beh (stepAll gs W) o = TARGET_FULL →
     build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av:=by
 induction gs with
 | nil =>
   intro L W av _ _ Al o ho
   rcases (ho ▸ Al o) with h0 | h1 | Ax
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact Ax
 | cons g gs ih =>
   intro L W av hl hN Al o ho
   obtain ⟨z,hz,hbz⟩:=gate_stepM hl hN av Al g (hg g (by simp))
   have hl':∀ w ∈ W.map (fun w => step w g),w.length = L+1:=by
     intro w hw; obtain ⟨w0,hw0,rfl⟩:=BH.mp hw; simp [step,hl w0 hw0]
   have hN':(W.map (fun w => step w g)).length = NM:=by simp [hN]
   rw [List.length_cons]
   have huc_le:uCount gs ≤ uCount (g::gs):=by
     unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
   rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
   · have Al':∀ i,inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i):=by
       intro i; by_cases hi:i = L
       · subst hi; rw [hbz]; exact hin
       · rw [beh_old hl g hi]; exact Al i
     exact build_mono_u (Or.inl (ih (fun g hg' => hg g (BD _ hg')) (L+1) _ av hl' hN' Al' o ho)) huc_le
   · have Al':∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i):=by
       intro i; by_cases hi:i = L
       · subst hi; rw [hbz]; exact Or.inr (Or.inr (Be _ _))
       · rw [beh_old hl g hi]
         rcases Al i with h0 | h1 | hm
         · exact Or.inl h0
         · exact Or.inr (Or.inl h1)
         · exact Or.inr (Or.inr (Bd hm))
     exact build_mono_u (Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
       ih (fun g hg' => hg g (BD _ hg')) (L+1) _ (insert z av) hl' hN' Al' o ho⟩)) huc_le
   · have Al':∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i):=by
       intro i; by_cases hi:i = L
       · subst hi; rw [hbz]; exact Or.inr (Or.inr (Be _ _))
       · rw [beh_old hl g hi]
         rcases Al i with h0 | h1 | hm
         · exact Or.inl h0
         · exact Or.inr (Or.inl h1)
         · exact Or.inr (Or.inr (Bd hm))
     have huc_eq:uCount (g::gs) = uCount gs+1:=by
       unfold uCount; rw [List.filter_cons]; simp [hnot,isNotOp]
     exact Or.inr (Or.inr ⟨uCount gs,huc_eq,a,ha,z,hz,
       ih (fun g hg' => hg g (BD _ hg')) (L+1) _ (insert z av) hl' hN' Al' o ho⟩)
lemma hX_len:X_FULL.length = NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL,w.length=12:=by decide +kernel
lemma hTARGET_proper:TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
   let x:=beh X_FULL i
   Nat.beq x 0||Nat.beq x CELL_FULL||(INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x)=true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p => (0x1a40cf6b:ℕ).testBit (6 * p.1.val+p.2.val))) = TARGET_FULL:=by decide +kernel
end CircP
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
variable [stateCut:StateCut]
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section OneRoot
def maskList1:Cq → ℕ → Cq
 | [],_ => []
 | x::xs,am => if am % 2=1 then x::maskList1 xs (am / 2) else maskList1 xs (am / 2)
def inpA1 (am:ℕ):Cq:=maskList1 INP_ALL am
def avMA1 (M:ℕ) (A:Cq):Cs:=(A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute1From (M:ℕ) (A:Cq) (k nu:ℕ):Prop:=
 ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avMA1 M A)
lemma subRefute_of_from_all {M k nu:ℕ} (h:SubRefute1From M INP_ALL k nu):SubRefute M k nu:=h
lemma samePool1 {m k nu:ℕ} {a b:Cq} (h:avMA1 m a = avMA1 m b)
   (v:SubRefute1From m b k nu):SubRefute1From m a k nu:=by
 unfold SubRefute1From at *
 rw [h]
 exact v
def RootFree1 (M:ℕ) (A:Cq) (K nu:ℕ) (req:Cq):Prop:=
 ∀ (zs:Cq) (S:Cs),zs.length ≤ K → S ⊆ avMA1 M A → (∀ r ∈ req,r &&& M ∈ S) →
   ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) nu 0 zs S
lemma subRefute1From_of_rootFree1 {M K nu:ℕ} {A:Cq} (h:RootFree1 M A K nu []) :
   SubRefute1From M A K nu:=by
 intro hb
 obtain ⟨zs,An,S,hS,Am⟩:=exists_min_por hb
 exact h zs S An hS (fun _ hr => nomatch hr) Am
lemma rootFree1_of_subRefute1From {M K nu:ℕ} {A:Cq} (req:Cq) (h:SubRefute1From M A K nu) :
   RootFree1 M A K nu req:=by
 intro zs S An hS _ Am
 exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace Am)) An) hS)
lemma rootFree1_split (w:ℕ) {M K nu:ℕ} {A A' req:Cq}
   (hA:A.all (fun a => a == w||A'.contains a)=true)
   (h1:RootFree1 M A' K nu req) (h2:RootFree1 M A K nu (w::req)):RootFree1 M A K nu req:=by
 intro zs S An hS hreq Am
 by_cases hw:w &&& M ∈ S
 · refine h2 zs S An hS ?_ Am
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   · exact hw
   · exact hreq r hr'
 · refine h1 zs S An ?_ hreq Am
   intro x hx
   have hxA:=hS hx
   simp only [avMA1,Ba,BJ,BH] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=Bp.mp hA a ha
   simp only [AJ,beq_iff_eq,Bt] at hb
   rcases hb with rfl | Ax
   · exact absurd hx hw
   · exact Ax
lemma unavailable1 {m k nu i j:ℕ} {a req:Cq}
   (pi:m.testBit i=true) (qj:m.testBit j=true)
   (dist:(TARGET_FULL &&& m).testBit i ≠ (TARGET_FULL &&& m).testBit j)
   (same:∀ w ∈ avMA1 m a,w.testBit i = w.testBit j):RootFree1 m a k nu req:=by
 intro zs s _ sub _ live
 obtain ⟨w,hw,dif⟩:=liveTrace_separates (bop:=bopM m) (uop:=uopM m) (goal:=TARGET_FULL &&& m)
   (fun x => x.testBit i ≠ x.testBit j) dist (bopM_sep m i j) (uopM_sep m i j pi qj) (livePor_to_trace live)
 exact dif (same w (sub hw))
def reqIn1 (M:ℕ) (req:Cq) (l:Cu):Bool:=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def referenceInputs (M Aa:ℕ) (Ac:Co) (A:Cq):Cu:=
 let Ab:=mkPairs M Aa (List.range NM)
 let raw:=(A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0&&!Nat.beq y M)
 (dedupNat raw []).map (mkW Ab Ac)
namespace BlockInputs
def blocks (base:Nat) (f:Nat → Nat) (xs:Cr):Nat:=
 xs.foldr (fun x acc => f x+base * acc) 0
def stripes (base:Nat) (count:Nat):Nat:=
 Nat.rec 0 (fun _ prev => 1+base * prev) count
def wire (positives negatives:Cr) (base stripe:Nat) (Ac:Cp) (w:Nat):W:=
 let lo:=blocks base (fun p => if w.testBit p then base-1 else 0) positives
 let hi:=stripe * enc (negatives.map w.testBit)
 let s1:=lo ^^^ hi
 let a:=packFlatA w Ac
 let b:=packFlatB w Ac
 ⟨w,lo,hi,lo &&& s1,s1,a,b,a ||| b⟩
def inputs (M t:Nat) (Ac:Cp) (A:Cr):Cu:=
 let cells:=List.range NM
 let pos:=cells.filter fun c => M.testBit c&&t.testBit c
 let neg:=cells.filter fun c => M.testBit c&&!t.testBit c
 let base:=2^neg.length
 let stripe:=stripes base pos.length
 let raw:=(A.map (fun x => x &&& M)).filter (fun y => !Nat.beq y 0&&!Nat.beq y M)
 (dedupNat raw []).map (wire pos neg base stripe Ac)
lemma appendBits (xs ys:List Bool):enc (xs ++ ys) = enc xs+2^xs.length * enc ys:=by
 induction xs with
 | nil => simp [enc]
 | cons x xs ih => simp only [List.cons_append,enc,List.length_cons,ih,Cb]; ring
lemma sameBits {α} (xs:List α) (x:Bool) :
   enc (xs.map fun _ => x) = (if x then 2^xs.length-1 else 0):=by
 induction xs with
 | nil => simp [enc]
 | cons y ys ih =>
   have h:0 < 2^ys.length:=Nat.two_pow_pos _
   cases x <;> simp only [List.map_cons,enc,List.length_cons,ih,Cb] <;> simp <;> omega
def cross (ps ns:Cr):=ps.flatMap (fun p => ns.map fun n => (p,n))
lemma loBits (ps ns:Cr) (w:Nat) :
   loOf (cross ps ns) w = blocks (2^ns.length) (fun p => if w.testBit p then 2^ns.length-1 else 0) ps:=by
 induction ps with
 | nil => rfl
 | cons p ps ih =>
   change enc (((ns.map (fun n => (p,n))) ++ cross ps ns).map _) = _
   rw [List.map_append,appendBits,BB]
   change enc (ns.map (fun _ => w.testBit p))+2^(ns.map (fun _ => w.testBit p)).length * loOf (cross ps ns) w = _
   rw [sameBits,BA,ih]
   rfl
lemma hiBits (ps ns:Cr) (w:Nat) :
   hiOf (cross ps ns) w = stripes (2^ns.length) ps.length * enc (ns.map w.testBit):=by
 induction ps with
 | nil => simp [cross,hiOf,enc,stripes]
 | cons p ps ih =>
   change enc (((ns.map (fun n => (p,n))) ++ cross ps ns).map _) = _
   rw [List.map_append,appendBits,BB]
   change enc (ns.map w.testBit)+2^(ns.map w.testBit).length * hiOf (cross ps ns) w = _
   rw [BA,ih]
   change _ = (1+2^ns.length * stripes (2^ns.length) ps.length) * enc (ns.map w.testBit)
   ring
lemma wire_eq (ps ns:Cr) (l:Cp) (w:Nat) :
   wire ps ns (2^ns.length) (stripes (2^ns.length) ps.length) l w = mkW (cross ps ns) l w:=by
 simp only [wire,mkW,loBits,hiBits]
 rfl
lemma cross_length (ps ns:Cr):(cross ps ns).length = ps.length * ns.length:=by
 induction ps with
 | nil => simp [cross]
 | cons p ps ih =>
   change ((ns.map (fun n => (p,n))) ++ cross ps ns).length = _
   simp only [List.length_append,BA,ih,List.length_cons,Nat.succ_mul,BM]
lemma inputs_eq (M t:Nat) (l:Cp) (a:Cr) :
   inputs M t l a = referenceInputs M t l a:=by
 unfold inputs referenceInputs
 apply List.map_congr_left
 intro w _
 exact wire_eq _ _ _ _
end BlockInputs
abbrev mkInpwA1:=BlockInputs.inputs
def checkNode1A (M Aa Ah m60 Ae Aj K:ℕ) (Ac:Co) (inpw:Cu)
   (A:Cq):Bool:=
 let Ab:=mkPairs M Aa (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq Aa (Nat.land TARGET_FULL M)&&!Nat.beq Aa 0&&!Nat.beq Aa M &&
 Nat.beq Ah (Nat.xor M Aa) &&
 Nat.beq m60 (2 ^ Ab.length - 1) &&
 Nat.beq Ae (packedGuard Ac.length) &&
 Nat.beq Aj (packedBInit K Ac) &&
 Nat.ble K 30 &&
 Ac.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land TARGET_FULL p.1) 0&&!Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
   Nat.ble 1 p.2&&Nat.ble p.2 31) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (checkW M Ab Ac) &&
 A.all (fun x => let y:=Nat.land x M; Nat.beq y 0||Nat.beq y M||(inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
lemma prepRoot {M Aa Ah m60 Ae Aj K nu:ℕ} {Ac:Co} {inpw:Cu}
   {A req:Cq}
   (hchk:checkNode1A M Aa Ah m60 Ae Aj K Ac inpw A=true)
   (hL:∀ p ∈ Ac,SubRefute1From p.1 A (p.2 - 1) nu)
   {allow:Cr → Prop} {f:Nat → Cu → Bool}
   (use:∀ (P:Cp) b ws zs,Aa ≠ 0 → Aa ≠ M →
     (∀ pq ∈ P,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧ M.testBit pq.2=true ∧ Aa.testBit pq.2=false) →
     (∀ p ∈ Ac,p.1 &&& M = p.1 ∧ Aa &&& p.1 ≠ 0 ∧ Aa &&& p.1 ≠ p.1 ∧ 1 ≤ p.2 ∧
      ¬build (bopM p.1) (uopM p.1) (Aa &&& p.1) (p.2-1) nu (avMA1 p.1 A)) →
     (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M P Ac w) →
     LaneInv (fun n => avMA1 n A) Ac nu nu K b ws →
     livePor (bopM M) (uopM M) Aa nu 0 zs (ws.map W.tt).toFinset → zs.length ≤ K → allow zs →
     Ah=M ^^^ Aa → m60=2^P.length-1 → Ae=packedGuard Ac.length → f b ws=true)
   (hRoots:((inpw.sublists.filter (fun l => reqIn1 M req l&&okRoot m60 Ae Aj K l)).map
     (fun l => (⟨0,Nat.sub Aj (sumC l),l⟩:St))).all
     (fun s => !(f s.pz s.ws))=true) :
   ∀ zs S,zs.length ≤ K → S ⊆ avMA1 M A → (∀ r ∈ req,r &&& M ∈ S) → allow zs → ¬livePor (bopM M) (uopM M) (TARGET_FULL &&& M) nu 0 zs S:=by
 unfold checkNode1A at hchk
 simp only [AA,AG,BQ,BR,land_eq,xor_eq,
   decide_eq_true_eq,Bp,AJ,Bt] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK30⟩,hL_chk⟩,
   hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:Aa ≠ 0:=fun he => by simp [he] at ht0_b
 have ht1:Aa ≠ M:=fun he => by simp [he] at ht1_b
 let Ab:=mkPairs M Aa (List.range NM)
 have hpairs:∀ pq ∈ Ab,M.testBit pq.1=true ∧ Aa.testBit pq.1=true ∧
     M.testBit pq.2=true ∧ Aa.testBit pq.2=false:=valid_mkPairs M Aa (List.range NM)
 have hL_props:∀ p ∈ Ac,p.1 &&& M = p.1 ∧ Aa &&& p.1 ≠ 0 ∧ Aa &&& p.1 ≠ p.1 ∧
     1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Aa &&& p.1) (p.2 - 1) nu (avMA1 p.1 A):=by
   intro p hp
   obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
   have htp_eq:Aa &&& p.1 = TARGET_FULL &&& p.1:=by
     rw [ht_eq,BN,BO M p.1,hp_sub]
   refine ⟨hp_sub,?_,?_,hp1,?_⟩
   · rw [htp_eq]; intro he; simp [he] at htp0
   · rw [htp_eq]; intro he; simp [he] at htp1
   · rw [htp_eq]; exact hL p hp
 have hL_bnd:∀ p ∈ Ac,1 ≤ p.2 ∧ p.2 ≤ 31:=by
   intro p hp
   have hc:=hL_chk p hp
   exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq ha Am
 rw [← ht_eq] at Am
 let l:=inpw.filter (fun w => decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=BI.mpr Bv
 have hl_nd:(l.map W.tt).Nodup:=by
   have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt Bv
   exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,WWF M Ab Ac w:=fun w hw =>
   checkW_WWF (hwf_inpw w (BF.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset = S:=by
   ext x; simp only [l,BJ,BH,BF,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
   · intro hxS
     have hx_av:=hS_sub hxS
     simp only [avMA1,Ba,BJ,BH] at hx_av
     rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
     rcases hcov_inpw u hu_in with (h0 | h1) | Ax
     · exact absurd h0 hx0
     · exact absurd h1 hx1
     · obtain ⟨w,hw_in,hw_tt⟩:=BH.mp Ax
       exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have Am':livePor (bopM M) (uopM M) Aa nu 0 zs (l.map W.tt).toFinset:=hl_fs ▸ Am
 have htr':=livePor_to_trace Am'
 have hcard_l:l.length ≤ K+1:=by
   have:=liveTrace_card htr'
   rw [BL hl_nd,BA] at this; omega
 have hbi:=packedBInit_props K Ac (by omega) hL_bnd
 have hsc:=sumC_props hwf_l (by omega)
 have hsub_bi:=laneVal_sub_packed Ac.length (packedBInit K Ac) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
   have Ax:Ac.getD idx (0,0) ∈ Ac:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact Bz hidx
   have:=hL_bnd _ Ax
   rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
 have hinv_l:LaneInv (fun M' => avMA1 M' A) Ac nu nu K (Aj - sumC l) l:=by
   rw [hbinit]
   refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
   have Ax:Ac.getD idx (0,0) ∈ Ac:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact Bz hidx
   have hlp:=hL_props _ Ax
   have hlb:=hL_bnd _ Ax
   rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
   have hsl:=(hsc.2 idx hidx).2
   refine ⟨by omega,0,0,avMA1 (Ac.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
   intro w hw
   have hw_inpw:w ∈ inpw:=(BF.mp hw).1
   obtain ⟨u,hu_in,hu_eq⟩:=BH.mp (hsub_inpw w hw_inpw)
   have hwm:w.tt &&& (Ac.getD idx (0,0)).1 = u &&& (Ac.getD idx (0,0)).1:=by
     rw [← hu_eq,BN,BO M _,hlp.1]
   rw [hwm]
   by_cases h0:u &&& (Ac.getD idx (0,0)).1=0
   · exact Or.inl h0
   · by_cases h1:u &&& (Ac.getD idx (0,0)).1 = (Ac.getD idx (0,0)).1
     · exact Or.inr (Or.inl h1)
     · exact Or.inr (Or.inr (Ba.mpr ⟨BJ.mpr (BH.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(Aj - sumC l) &&& Ae = Ae:=by
   rw [hguard]
   exact laneInv_guard (avM_fn:=fun M' => avMA1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
   cases hl:l
   · exfalso
     have h1:=ncuts1_of_live hpairs hwf_l htr'
     rw [hl,ncuts_nil] at h1
     have hp_pos:0 < Ab.length:=by
       have hpos:∃ b < NM,M.testBit b=true ∧ Aa.testBit b=true:=by
         by_contra hall; push Not at hall
         apply ht0; apply BT; intro b
         rw [Nat.zero_testBit]
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · exact AE.mpr (hall b hb' hMb)
           · have hm0:M.testBit b=false:=AE.mpr hMb
             rw [ht_eq,Cf,hm0,AC]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n => n.testBit b) hM_sub
             rw [Cf,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,Cf,hMb,AC]
       have hneg:∃ b < NM,M.testBit b=true ∧ Aa.testBit b=false:=by
         by_contra hall; push Not at hall
         apply ht1; apply BT; intro b
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · have htb:Aa.testBit b=true:=by
               cases h:Aa.testBit b
               · exact absurd h (hall b hb' hMb)
               · rfl
             rw [htb,hMb]
           · have hm0:M.testBit b=false:=AE.mpr hMb
             rw [ht_eq,Cf,hm0,AC]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n => n.testBit b) hM_sub
             rw [Cf,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,Cf,hMb,AC]
       obtain ⟨p,hp1,hp2,hp3⟩:=hpos
       obtain ⟨q,hq1,hq2,hq3⟩:=hneg
       have Ax:(p,q) ∈ Ab:=by
         simp only [Ab,mkPairs,BG,BH,BF,List.mem_range,
           AA,AG]
         exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
       exact List.length_pos_of_mem Ax
     have hpow:1 < 2 ^ Ab.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
     omega
   · rfl
 have hok:okRoot m60 Ae Aj K l=true:=by
   unfold okRoot
   simp only [hne,AH,Bool.true_and,AA,BR,BQ,land_eq]
   refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
   · rw [hm60]
     cases hlen:Nat.beq l.length (K+1)
     · simp only [AH]; exact ncuts1_of_live hpairs hwf_l htr'
     · simp only [AI]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (BQ.mp hlen)
   · split_ifs with h
     · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
     · rfl
 have hreq_l:reqIn1 M req l=true:=by
   simp only [reqIn1,Bp,land_eq,Bt]
   intro r hr
   have hrS:=hreq r hr
   rw [← hl_fs] at hrS
   exact BJ.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn1 M req l&&okRoot m60 Ae Aj K l):=
   BF.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=use Ab (Aj-sumC l) l zs ht0 ht1 hpairs hL_props hl_nd hwf_l hinv_l Am' hzs_le ha hngoal hm60 hguard
 have h2:=Bp.mp hRoots ⟨0,Nat.sub Aj (sumC l),l⟩ (BH.mpr ⟨l,hl_root,rfl⟩)
 change !(f (Aj - sumC l) l)=true at h2
 rw [h1] at h2; exact Bool.noConfusion h2

lemma prove_rootFree1 {M Aa Ah m60 Ae Aj K nu:ℕ} {Ac:Co} {inpw:Cu}
   {A req:Cq}
   (hchk:checkNode1A M Aa Ah m60 Ae Aj K Ac inpw A=true)
   (hL:∀ p ∈ Ac,SubRefute1From p.1 A (p.2 - 1) nu)
   (hRoots:((inpw.sublists.filter (fun l => reqIn1 M req l&&okRoot m60 Ae Aj K l)).map
     (fun l => (⟨0,Nat.sub Aj (sumC l),l⟩:St))).all
     (fun s => !noptF M Aa Ah m60 Ae K nu s.ls s.pz s.ws)=true) :
   RootFree1 M A K nu req:=by
 intro zs S len sub req
 refine prepRoot (allow:=fun _ => True) (f:=fun b ws => noptF M Aa Ah m60 Ae K nu 0 b ws) hchk hL ?_ ?_ zs S len sub req trivial
 · intro P b ws zs h0 h1 hp hl nd wf inv por len _ eq1 eq2 eq3
   rw [eq1,eq2,eq3]
   exact noptF_complete h0 h1 hp hl K nu 0 b zs ws nd wf inv por len
 · simpa only [List.all_map,Function.comp_def] using hRoots

abbrev RF1 (m a k r:ℕ):=RootFree1 m (inpA1 a) k 1 (inpA1 r)
abbrev BankLB1 (m a k:ℕ):=SubRefute1From m (inpA1 a) k 1
lemma cutExact1 {m n a b k q r:ℕ}
   (sub:n &&& m = n)
   (ne0:TARGET_FULL &&& n ≠ 0) (ne1:TARGET_FULL &&& n ≠ n)
   (pool:avMA1 n (inpA1 a) = avMA1 n (inpA1 b))
   (loss:k ≤ q+(((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w=true)).card)
   (child:BankLB1 n b q):RF1 m a k r:=by
 intro zs s len avail required live
 have ht:(TARGET_FULL &&& m) &&& n = TARGET_FULL &&& n:=by
   rw [BN,BO m n,sub]
 have hproj (w) (hw:w ∈ s):inAvailM n (avMA1 n (inpA1 a)) (w &&& n):=by
   have hm:=avail hw
   simp only [avMA1,Ba,BJ,BH] at hm
   obtain ⟨⟨v,hv,rfl⟩,_,_⟩:=hm
   rw [BN,BO m n,sub]
   by_cases h0:v &&& n=0
   · exact Or.inl h0
   by_cases h1:v &&& n = n
   · exact Or.inr (Or.inl h1)
   exact Or.inr (Or.inr (Ba.mpr ⟨BJ.mpr (BH.mpr ⟨v,hv,rfl⟩),h0,h1⟩))
 have inc:(((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w=true)) ⊆
     s.filter (fun w => isFlatOn n w=true):=by
   intro x hx
   obtain ⟨hr,flat⟩:=Ba.mp hx
   obtain ⟨v,hv,rfl⟩:=BH.mp (BJ.mp hr)
   exact Ba.mpr ⟨required v hv,flat⟩
 obtain ⟨k',nu',hgate,hnu,hbuild⟩:=
   liveTrace_proj_submat sub (ht ▸ ne0) (ht ▸ ne1) zs s _ (livePor_to_trace live) hproj
 have hcard:=Finset.card_le_card inc
 rw [ht,pool] at hbuild
 exact child (build_mono_u (build_mono hbuild (by omega)) hnu)
end OneRoot
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
variable [stateCut:StateCut]
deriving instance DecidableEq for W
deriving instance DecidableEq for St
def slowRoots (m a k r p g bi:Nat) (L:Cp):Cv:=
 (((mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)).sublists.filter
   (fun l => reqIn1 m (inpA1 r) l&&okRoot p g bi k l)).map
   (fun l => ⟨0,bi-sumC l,l⟩))
def onlyRoots (m a k p g b:Nat) (L:Cp):Cv:=
 let l:=mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)
 if reqIn1 m (inpA1 a) l&&okRoot p g b k l then [⟨0,b-sumC l,l⟩] else []
lemma onlySound {m a k p g b L s}
   (valid:checkNode1A m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g b k L
     (mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)) (inpA1 a)=true)
   (h:s ∈ slowRoots m a k a p g b L):s ∈ onlyRoots m a k p g b L:=by
 let xs:=mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)
 change s ∈ (xs.sublists.filter _).map _ at h
 obtain ⟨ys,hys,rfl⟩:=BH.mp h
 obtain ⟨summ,cond⟩:=BF.mp hys
 have inc:=BI.mp summ
 simp only [checkNode1A,AA,decide_eq_true_eq,Bp,Bt] at valid
 have nd:(xs.map W.tt).Nodup:=valid.1.1.1.2
 have back:(xs.map W.tt).toFinset ⊆ (ys.map W.tt).toFinset:=by
   intro x hx
   obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp hx)
   obtain ⟨r,hr,eq⟩:=BH.mp (valid.2 w hw)
   have val:=(AB.mp cond).1
   simp only [reqIn1,Bp,Bt] at val
   exact BJ.mpr (eq ▸ val r hr)
 have bound:=Finset.card_le_card back
 rw [BL nd,BL (nd.sublist (inc.map W.tt)),BA,BA] at bound
 have same:=inc.eq_of_length_le bound
 subst ys
 simpa [onlyRoots,xs,cond] using (List.mem_singleton_self (⟨0,b-sumC xs,xs⟩:St))
def roots1C (m a k r p g b:Nat) (L:Cp):Cv:=
 if a = r then onlyRoots m a k p g b L else slowRoots m a k r p g b L
lemma liftRoots {m a k r p g b L s}
   (valid:checkNode1A m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g b k L
     (mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)) (inpA1 a)=true)
   (hs:s ∈ slowRoots m a k r p g b L):s ∈ roots1C m a k r p g b L:=by
 by_cases v:a=r
 · subst r
   simpa [roots1C] using onlySound valid hs
 · simpa [roots1C,v] using hs
def reject1C (m p g k nu:Nat) (s:St):Bool:=
 !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu s.ls s.pz s.ws
def copiedW (tt lo hi a b:Nat):W:=
 let s1:=Nat.xor lo hi
 ⟨tt,lo,hi,Nat.land lo s1,s1,a,b,Nat.lor a b⟩
lemma oneTrue {α:Type} {f:α → Bool} {x:α} (h:f x=true):[x].all f=true:=by simp [h]
lemma certifyRoots {m a k r:Nat} (p g bi:Nat) (L:Cp)
   (vs:Cv)
   (valid:checkNode1A m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L
     (mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)) (inpA1 a)=true)
   (listOK:roots1C m a k r p g bi L = vs)
   (v:vs.all (reject1C m p g k 1)=true)
   (subs:∀ j ∈ L,BankLB1 j.1 a (j.2-1)):RF1 m a k r:=by
 apply prove_rootFree1 valid subs
 change (slowRoots m a k r p g bi L).all (reject1C m p g k 1)=true
 apply Bp.mpr
 intro s mem
 have eligible:=liftRoots valid mem
 rw [listOK] at eligible
 exact Bp.mp v s eligible
lemma rejectGroup {α:Type} {a b:List α} {p:α → Bool}
   (h:a.all p=true) (t:b.all p=true):(a++b).all p=true:=by
 simp [List.all_append,h,t]
lemma splitGroup {α:Type} (l:List α) (n:Nat) {f:α → Bool}
   (front:(l.take n).all f=true) (back:(l.drop n).all f=true):l.all f=true:=by
 have v:=rejectGroup front back
 rwa [List.take_append_drop] at v
lemma singletonGroup {α:Type} {l:List α} {x:α} {f:α → Bool}
   (e:l = [x]) (val:f x=true):l.all f=true:=e ▸ oneTrue val
lemma rejectCons {α:Type} {a:α} {b:List α} {p:α → Bool}
   (h:p a=true) (t:b.all p=true):(a::b).all p=true:=by simp [h,t]
lemma fromKids {m p g k nu:Nat} (s:St) (bs us:Cv)
   (ng:isGoalW (TARGET_FULL &&& m) s.ws=false)
   (beq:(if Nat.beq nu 0 then kidsL0 m p g (k+2) s else kidsLB m p g (k+2) s) = bs)
   (ueq:(if Nat.beq nu 0 then [] else kidsLU m p g (k+2) s) = us)
   (vb:bs.all (reject1C m p g (k+2) nu)=true)
   (vu:us.all (reject1C m p g (k+2) (nu-1))=true):reject1C m p g (k+3) nu s=true:=by
 subst bs
 subst us
 have v:=expand_refute m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu [s]
   (by simp [ng]) (by
     cases h:Nat.beq nu 0 <;> simpa [h,reject1C] using vb) (by
     cases h:Nat.beq nu 0
     · simpa [h,reject1C] using vu
     · simp)
 simpa [reject1C] using v
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
variable [stateCut:StateCut]
def checkNodeS (M Aa Ah m60 Ae Aj K:ℕ) (Ac:Co):Bool:=
 let cells:=List.range NM
 let ps:=cells.filter fun c => M.testBit c&&Aa.testBit c
 let ns:=cells.filter fun c => M.testBit c&&!Aa.testBit c
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq Aa (Nat.land TARGET_FULL M)&&!Nat.beq Aa 0&&!Nat.beq Aa M &&
 Nat.beq Ah (Nat.xor M Aa) &&
 Nat.beq m60 (2 ^ (ps.length*ns.length) - 1) &&
 Nat.beq Ae (packedGuard Ac.length) &&
 Nat.beq Aj (packedBInit K Ac) &&
 Nat.ble K 30 &&
 Ac.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land TARGET_FULL p.1) 0&&!Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
   Nat.ble 1 p.2&&Nat.ble p.2 31)
lemma checkNodeA_eqS (M Aa Ah m60 Ae Aj K:ℕ) (Ac:Co) (inpw:Cu)
   (A:Cq) :
   checkNode1A M Aa Ah m60 Ae Aj K Ac inpw A =
     (checkNodeS M Aa Ah m60 Ae Aj K Ac &&
     decide (inpw.map W.tt).Nodup &&
     inpw.all (checkW M (mkPairs M Aa (List.range NM)) Ac) &&
     A.all (fun x => let y:=Nat.land x M; Nat.beq y 0||Nat.beq y M||(inpw.map W.tt).contains y) &&
     inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=by
 unfold checkNode1A checkNodeS
 dsimp only
 rw [show mkPairs M Aa (List.range NM) = BlockInputs.cross _ _ from rfl,BlockInputs.cross_length]
lemma dedupNat_mem:∀ (xs acc:Cq) (y:ℕ),y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:=by
 intro xs
 induction xs with
 | nil => intro acc y; simp [dedupNat]
 | cons x xs ih =>
   intro acc y
   by_cases hc:acc.contains x=true
   · have hx:x ∈ acc:=Bt.mp hc
     rw [dedupNat,if_pos hc,ih,List.mem_cons]
     constructor
     · rintro (h | h)
       · exact Or.inl (Or.inr h)
       · exact Or.inr h
     · rintro ((rfl | h) | h)
       · exact Or.inr hx
       · exact Or.inl h
       · exact Or.inr h
   · rw [dedupNat,if_neg hc,ih,List.mem_cons,List.mem_cons]
     tauto
lemma dedupNat_nodup:∀ (xs acc:Cq),acc.Nodup → (dedupNat xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
   intro acc h
   by_cases hc:acc.contains x=true
   · rw [dedupNat,if_pos hc]; exact ih acc h
   · rw [dedupNat,if_neg hc]
     exact ih _ (BK.mpr ⟨fun hx => hc (Bt.mpr hx),h⟩)
lemma mkW_tt (Ab Ac:Co) (w:ℕ):(mkW Ab Ac w).tt = w:=rfl
lemma map_tt_mkW (Ab Ac:Co) :
   ∀ L:Cq,(L.map (mkW Ab Ac)).map W.tt = L:=by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons,ih,mkW_tt]
lemma mkInpwA_tt (M Aa:ℕ) (Ac:Co) (A:Cq) :
   (mkInpwA1 M Aa Ac A).map W.tt =
     dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0&&!Nat.beq y M)) []:=
 by unfold mkInpwA1; rw [BlockInputs.inputs_eq]; exact map_tt_mkW _ _ _
lemma checkW_mkW {M:ℕ} {Ab Ac:Co} {y:ℕ} (hy:Nat.land y M = y)
   (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
   checkW M Ab Ac (mkW Ab Ac y)=true:=by
 have e:checkW M Ab Ac (mkW Ab Ac y) =
     (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
     Nat.beq (loOf Ab y) (loOf Ab y)&&Nat.beq (hiOf Ab y) (hiOf Ab y) &&
     Nat.beq (Nat.xor (loOf Ab y) (hiOf Ab y)) (Nat.xor (loOf Ab y) (hiOf Ab y)) &&
     Nat.beq (Nat.land (loOf Ab y) (Nat.xor (loOf Ab y) (hiOf Ab y)))
       (Nat.land (loOf Ab y) (Nat.xor (loOf Ab y) (hiOf Ab y))) &&
     Nat.beq (packFlatA y Ac) (packFlatA y Ac)&&Nat.beq (packFlatB y Ac) (packFlatB y Ac) &&
     Nat.beq (Nat.lor (packFlatA y Ac) (packFlatB y Ac))
       (Nat.lor (packFlatA y Ac) (packFlatB y Ac))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
lemma mem_mkInpwA {M Aa:ℕ} {Ac:Co} {A:Cq} {w:W}
   (hw:w ∈ mkInpwA1 M Aa Ac A) :
   ∃ x ∈ A,w = mkW (mkPairs M Aa (List.range NM)) Ac (Nat.land x M) ∧
     Nat.beq (Nat.land x M) 0=false ∧ Nat.beq (Nat.land x M) M=false:=by
 unfold mkInpwA1 at hw
 rw [BlockInputs.inputs_eq] at hw
 simp only [referenceInputs,BH] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(dedupNat_mem _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,BF,BH,AA,
   AG] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
lemma checkNodeA_mk {M Aa Ah m60 Ae Aj K:ℕ} {Ac:Co} {A:Cq}
   (h:checkNodeS M Aa Ah m60 Ae Aj K Ac=true) :
   checkNode1A M Aa Ah m60 Ae Aj K Ac (mkInpwA1 M Aa Ac A) A=true:=by
 rw [checkNodeA_eqS,h,Bool.true_and]
 simp only [AA,decide_eq_true_eq,Bp]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
 · intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
   exact checkW_mkW (by rw [land_eq,land_eq,BN,BP]) h0 h1
 · intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
     ((mkInpwA1 M Aa Ac A).map W.tt).contains (Nat.land x M))=true
   rw [mkInpwA_tt]
   cases h0:Nat.beq (Nat.land x M) 0
   · cases h1:Nat.beq (Nat.land x M) M
     · simp only [Bool.false_or]
       apply Bt.mpr
       apply (dedupNat_mem _ _ _).mpr
       left
       simp only [BF,BH,AA,AG]
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     · simp
   · simp
 · intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=mem_mkInpwA hw
   exact Bt.mpr (BH.mpr ⟨x,hx,rfl⟩)

lemma quickCert {m a k rq:Nat} (p g bi:Nat) (L:Cp)
   (h:(checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L &&
     (roots1C m a k rq p g bi L).all (reject1C m p g k 1))=true)
   (hs:∀ j ∈ L,BankLB1 j.1 a (j.2-1)):RF1 m a k rq:=by
 simp only [AA] at h
 exact certifyRoots p g bi L _ (checkNodeA_mk h.1) rfl h.2 hs
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
variable [stateCut:StateCut]
namespace Sym
def idx (i j r:Nat):=if r = i then j else if r = j then i else r
def sw (i j a:Nat):=if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
lemma bit_sw (i j a r:Nat):(sw i j a).testBit r = a.testBit (idx i j r):=by
 by_cases h:i = j
 · subst j
   simp [sw,idx]; split <;> simp_all
 by_cases hi:r = i
 · subst r
   simp only [sw,idx,if_pos rfl]
   split <;> simp_all [Ck,Cg,Ci,beq_iff_eq]
   all_goals cases h1:a.testBit i <;> cases h2:a.testBit j <;> simp_all
 by_cases hj:r = j
 · subst r
   simp only [sw,idx,if_neg hi,if_pos rfl]
   split <;> simp_all [Ck,Cg,Ci,beq_iff_eq]
   all_goals cases h1:a.testBit i <;> cases h2:a.testBit j <;> simp_all
 simp [sw,idx,hi,hj]
 split <;> simp_all [Ck,Cg,Ci,Ne.symm]
def applySw:Cp → Nat → Nat
 | [],a => a
 | (i,j)::ps,a => applySw ps (sw i j a)
def loc:Cp → Nat → Nat
 | [],r => r
 | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
lemma bit_apply (ps:Cp) (a r:Nat) :
   (applySw ps a).testBit r = a.testBit (loc ps r):=by
 induction ps generalizing a with
 | nil => rfl
 | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
lemma sw_inj (i j:Nat):Function.Injective (sw i j):=by
 intro a b eq
 apply BT
 intro r
 have ht:=congrArg (fun z:Nat => z.testBit (idx i j r)) eq
 simp only [bit_sw] at ht
 by_cases hi:r = i <;> by_cases hj:r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
lemma inj (ps:Cp):Function.Injective (applySw ps):=by
 induction ps with
 | nil => exact fun _ _ h => h
 | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
lemma zero (ps):applySw ps 0=0:=by
 apply BT; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
lemma andW (ps) (a b:Nat):applySw ps (a &&& b) = applySw ps a &&& applySw ps b:=by
 apply BT; intro r; simp [bit_apply,Cf]
set_option maxHeartbeats 1000000 in
lemma orW (ps) (a b:Nat):applySw ps (a ||| b) = applySw ps a ||| applySw ps b:=by
 apply BT; intro r; simp [bit_apply,Cg]
set_option maxHeartbeats 1000000 in
lemma xorW (ps) (a b:Nat):applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b:=by
 apply BT; intro r; simp [bit_apply,Ck]
set_option maxHeartbeats 1000000 in
lemma bmap (ps) {M a b z:Nat} (hz:z ∈ bopM M a b) :
   applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b):=by
 simp only [bopM,Ba,Bc,Bf] at hz ⊢
 exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
   fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)),fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
lemma umap (ps) {M a z:Nat} (hz:z ∈ uopM M a) :
   applySw ps z ∈ uopM (applySw ps M) (applySw ps a):=by
 simp only [uopM,Ba,Bf] at hz ⊢
 exact ⟨hz.1 ▸ xorW ps M a,fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)),fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
lemma Av (ps) {M t k nu:Nat} {av:Ct}
   (hb:build (bopM M) (uopM M) t k nu av) :
   build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)):=by
 induction k generalizing nu av with
 | zero => exact Bb _ hb
 | succ k ih =>
   rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
   · exact Or.inl (ih h)
   · exact Or.inr (Or.inl ⟨_,Bb _ ha,_,Bb _ hb,
       fun e => hab (inj ps e),_,bmap ps hz,by simpa only [AU] using ih tail⟩)
   · exact Or.inr (Or.inr ⟨_,hn,_,Bb _ ha,_,umap ps hz,
       by simpa only [AU] using ih tail⟩)
set_option maxHeartbeats 1000000 in
lemma transfer (ps:Cp) {A B k nu:Nat}
   (hm:applySw ps A = B) (ht:applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B)
   (hav:(avM A).image (applySw ps) ⊆ avM B) (hb:SubRefute B k nu):SubRefute A k nu:=by
 intro h
 have hh:=Av ps h
 rw [hm,ht] at hh
 exact hb (build_subset hh hav)
lemma reuse (ps:Cp) {A B k nu:Nat}
   (checks:decide (applySw ps A = B)&&decide (applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B) &&
     decide ((avM A).image (applySw ps) ⊆ avM B)=true)
   (h:SubRefute B k nu):SubRefute A k nu:=by
 simp only [AA,decide_eq_true_eq] at checks
 exact transfer ps checks.1.1 checks.1.2 checks.2 h
end Sym
lemma moveBank {m n a b k:Nat} (sw:Cp)
 (ok:(Sym.applySw sw m = n ∧ Sym.applySw sw (TARGET_FULL &&& m) = (TARGET_FULL &&& n)) ∧
   (avMA1 m (inpA1 a)).image (Sym.applySw sw) ⊆ avMA1 n (inpA1 b))
 (dst:BankLB1 n b k):BankLB1 m a k:=by
 intro hb
 have h:=Sym.Av sw hb
 rw [ok.1.1,ok.1.2] at h
 exact dst (build_subset h ok.2)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
variable [stateCut:StateCut]
namespace Sym
lemma mapLive (p:Cp) {m t nu zs s}
   (h:liveTrace (bopM m) (uopM m) t nu zs s) :
   liveTrace (bopM (applySw p m)) (uopM (applySw p m)) (applySw p t) nu (zs.map (applySw p)) (s.image (applySw p)):=by
 induction zs generalizing nu s with
 | nil => change s = {t} at h; subst s; simp [liveTrace]
 | cons z zs ih =>
   obtain ⟨s',u,⟨a,r,op,fresh,hs,hs'⟩,tail⟩:=h
   subst s'; subst s
   have fr:applySw p z ∉ (a ∪ r).image (applySw p):=by
     intro mem
     obtain ⟨x,hx,eq⟩:=Finset.mem_image.mp mem
     exact fresh (inj p eq ▸ hx)
   have step:Au (bopM (applySw p m)) (uopM (applySw p m)) u (a.image (applySw p)) (applySw p z):=by
     cases u
     · obtain ⟨x,y,ne,ha,op⟩:=op
       exact ⟨_,_,fun e => ne (inj p e),by simp [ha],bmap p op⟩
     · obtain ⟨x,ha,op⟩:=op
       exact ⟨_,by simp [ha],umap p op⟩
   refine ⟨(insert z r).image (applySw p),u,⟨a.image (applySw p),r.image (applySw p),step,fr,Finset.image_union a r,AU (applySw p) z r⟩,?_⟩
   cases u
   · exact ih tail
   · obtain ⟨u,hnu,hb⟩:=tail
     exact ⟨u,hnu,ih hb⟩
def admiss (perm:Nat → Nat) (zs:Cr):Prop:=¬ listLex (zs.map perm) zs
lemma existsOrbit {m t nu k:Nat} {av:Ct} (sw:Cp)
   (stable:applySw sw m = m ∧ applySw sw t = t ∧ av.image (applySw sw) ⊆ av)
   (h:build (bopM m) (uopM m) t k nu av) :
   ∃ zs,zs.length ≤ k ∧ admiss (applySw sw) zs ∧ ∃ s ⊆ av,livePor (bopM m) (uopM m) t nu 0 zs s:=by
 classical
 obtain ⟨zs0,len0,s0,inc0,tr0⟩:=compress_trace h
 let P:=fun xs => ∃ s ⊆ av,liveTrace (bopM m) (uopM m) t nu xs s
 have ex:∃ d,∃ xs:Cr,xs.length = d ∧ P xs:=⟨_,_,rfl,s0,inc0,tr0⟩
 let d:=Nat.find ex
 have len:d ≤ k:=le_trans (Nat.find_min' ex ⟨_,rfl,s0,inc0,tr0⟩) len0
 obtain ⟨zs,eq,⟨s,hs,tr⟩,lex⟩:=exists_lex_min d P (Nat.find_spec ex)
 have minlen:∀ ys,ys.length < d → ∀ s ⊆ av,¬liveTrace (bopM m) (uopM m) t nu ys s:=by
   intro ys short s hs bad
   exact Nat.find_min ex short ⟨ys,rfl,s,hs,bad⟩
 have por:=suffixFixed611 hs minlen (fun ys hl tr => lex ys hl ⟨s,hs,tr⟩) zs [] nu s rfl eq ⟨rfl,rfl⟩ tr
 refine ⟨zs,eq ▸ len,?_,s,hs,by simpa using por⟩
 obtain ⟨hm,ht,ha⟩:=stable
 have mov:=mapLive sw tr
 rw [hm,ht] at mov
 exact lex _ (by simpa using eq) ⟨_,(Finset.image_mono _ hs).trans ha,mov⟩
def nav (p:Nat → Nat) (m t mask Ae:Nat) :
   Nat → Nat → Nat → Nat → Cu → Bool
 | 0,nu,last,z,ws => noptF m t (m ^^^ t) mask Ae 0 nu last z ws
 | 1,nu,last,z,ws => noptF m t (m ^^^ t) mask Ae 1 nu last z ws
 | 2,nu,last,z,ws => noptF m t (m ^^^ t) mask Ae 2 nu last z ws
 | k+3,nu,last,z,ws =>
   if ReadOnce605.block m t (k+3) ws||ReadOnce605.boundary m t nu (k+3) mask ws ||
     SlackTwo.prune m t nu (k+3) ws then false else
   let child:=fun num v zz ww => st (p v) fun moved =>
     if moved < v then false else if moved = v then nav p m t mask Ae (k+2) num v zz ww
     else noptF m t (m ^^^ t) mask Ae (k+2) num v zz ww
   if nu=0 then stepF0 m t mask Ae (k+2) (child 0) last z ws else
     stepF m t mask Ae (k+2) (child nu) (child (nu-1)) last z ws

lemma navSound {m t:Nat} {av:Nat → Ct} {P L:Cp} {lim:Nat}
   (perm:Nat → Nat) (h0:t ≠ 0) (h1:t ≠ m)
   (hp:∀ pq ∈ P,m.testBit pq.1=true ∧ t.testBit pq.1=true ∧
                       m.testBit pq.2=true ∧ t.testBit pq.2=false)
   (hl:∀ p ∈ L,p.1 &&& m = p.1 ∧ t &&& p.1 ≠ 0 ∧ t &&& p.1 ≠ p.1 ∧
     1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (t &&& p.1) (p.2 - 1) lim (av p.1)) :
   ∀ k nu last z zs ws,(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF m P L w) →
     LaneInv av L lim nu k z ws → livePor (bopM m) (uopM m) t nu last zs (ws.map W.tt).toFinset →
     zs.length ≤ k → admiss perm zs →
     nav perm m t (2^P.length-1) (packedGuard L.length) k nu last z ws=true:=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
   intro nu last z zs ws nd wf inv por len canonical
   have vanilla:=noptF_complete h0 h1 hp hl k nu last z zs ws nd wf inv por len
   cases k with
   | zero => exact vanilla
   | succ k =>
     cases k with
     | zero => exact vanilla
     | succ k =>
       cases k with
       | zero => exact vanilla
       | succ k =>
         let m60:=2^P.length-1
         let Ae:=packedGuard L.length
         have nocut:(ReadOnce605.block m t (k+3) ws||ReadOnce605.boundary m t nu (k+3) m60 ws ||
             SlackTwo.prune m t nu (k+3) ws) ≠ true:=by
           intro blocked
           rcases AK.mp blocked with h | h
           · rcases AK.mp h with h | h
             · exact ReadOnce605.block_sound nd len por h
             · exact ReadOnce605.boundary_sound por h
           · exact SlackTwo.prune_sound nd por len h
         let child:=fun num v zz ww => st (perm v) fun moved =>
           if moved < v then false else if moved = v then nav perm m t m60 Ae (k+2) num v zz ww
           else noptF m t (m ^^^ t) m60 Ae (k+2) num v zz ww
         change (if (ReadOnce605.block m t (k+3) ws||ReadOnce605.boundary m t nu (k+3) m60 ws ||
           SlackTwo.prune m t nu (k+3) ws) then false else if nu=0 then
           stepF0 m t m60 Ae (k+2) (child 0) last z ws else
           stepF m t m60 Ae (k+2) (child nu) (child (nu-1)) last z ws)=true
         rw [if_neg nocut]
         have choose {v ys ws' num z'} (eq:zs=v::ys)
             (d:(ws'.map W.tt).Nodup) (w:∀ u ∈ ws',WWF m P L u)
             (inv':LaneInv av L lim num (k+2) z' ws')
             (p:livePor (bopM m) (uopM m) t num v ys (ws'.map W.tt).toFinset)
             (l:ys.length ≤ k+2):child num v z' ws'=true:=by
           subst zs
           have ordered:¬ perm v < v:=fun lt => canonical (Or.inl lt)
           simp only [child,st_eq,if_neg ordered]
           split
           next eq => exact ih (k+2) (by omega) num v z' ys ws' d w inv' p l (fun bad => canonical (Or.inr ⟨eq,bad⟩))
           next => exact noptF_complete h0 h1 hp hl (k+2) num v z' ys ws' d w inv' p l
         have solve (nt:ws.map W.tt ≠ [t]):=step_kidsL hp hl nd wf inv por len nt
         by_cases zero:nu=0
         · subst nu
           simp only [if_true]
           rw [show stepF0 m t m60 Ae (k+2) (child 0) last z ws = _ from
             stepF0_eq m t m60 Ae (k+2) (child 0) ⟨last,z,ws⟩]
           by_cases q:ws.map W.tt = [t]
           · simp [isGoalW_eq,q]
           obtain ⟨u,n,c,mem,num,ys,eq,l,d,w,iv,p⟩:=solve q
           simp at mem
           have n0:n=0:=by cases u <;> simp_all
           subst n
           apply AK.mpr
           exact Or.inr (Bq.mpr ⟨c,mem,choose eq d w iv p l⟩)
         · simp only [if_neg zero]
           rw [show stepF m t m60 Ae (k+2) (child nu) (child (nu-1)) last z ws = _ from
             stepF_eq m t m60 Ae (k+2) (child nu) (child (nu-1)) ⟨last,z,ws⟩]
           by_cases q:ws.map W.tt = [t]
           · simp [isGoalW_eq,q]
           obtain ⟨u,n,c,mem,num,ys,eq,l,d,w,iv,p⟩:=solve q
           have nz:Nat.beq nu 0=false:=by
             cases e:Nat.beq nu 0
             · rfl
             · exact (zero (BQ.mp e)).elim
           cases u
           · simp [nz] at mem num
             subst n
             exact AK.mpr (Or.inl (AK.mpr (Or.inr
               (Bq.mpr ⟨c,mem,choose eq d w iv p l⟩))))
           · simp [nz] at mem num
             have eqn:nu-1=n:=by omega
             rw [eqn]
             exact AK.mpr (Or.inr (Bq.mpr ⟨c,mem,choose eq d w iv p l⟩))

end Sym
namespace Sym
def OrbitRF (p:Nat → Nat) (m a k r:Nat):Prop:=
 ∀ zs S,zs.length ≤ k → S ⊆ avMA1 m (inpA1 a) → (∀ u ∈ inpA1 r,u &&& m ∈ S) →
   admiss p zs → ¬livePor (bopM m) (uopM m) (TARGET_FULL &&& m) 1 0 zs S
def orbitReject (perm:Nat → Nat) (m p g k nu:Nat) (s:St):=
 !(nav perm m (TARGET_FULL &&& m) p g k nu s.ls s.pz s.ws)
lemma orbitCert {m a k r:Nat} {p g b:Nat} (L:Cp) (perm:Nat → Nat)
   (valid:checkNode1A m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g b k L
     (mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)) (inpA1 a)=true)
   (deps:∀ j ∈ L,BankLB1 j.1 a (j.2-1))
   (all:(roots1C m a k r p g b L).all (orbitReject perm m p g k 1)=true) :
   OrbitRF perm m a k r:=by
 apply prepRoot (allow:=admiss perm) (f:=fun val ws => nav perm m (TARGET_FULL &&& m) p g k 1 0 val ws)
   valid deps
 · intro P z ws zs h0 h1 hp hl nd wf inv por len can e1 e2 e3
   rw [e2,e3]
   exact navSound perm h0 h1 hp hl k 1 0 z zs ws nd wf inv por len can
 · simp only [Bp] at all ⊢
   intro state hs
   have loc:state ∈ slowRoots m a k r p g b L:=hs
   have proof:=all state (liftRoots valid loc)
   obtain ⟨w,_,eq⟩:=BH.mp hs
   subst state
   exact proof
end Sym
namespace Sym
def childReject (perm:Nat → Nat) (m p g k nu:Nat) (s:St):Bool:=
 st (perm s.ls) fun moved => if moved < s.ls then true else if moved = s.ls then
   orbitReject perm m p g k nu s else reject1C m p g k nu s
lemma collectKids (perm:Nat → Nat) {m p g k:Nat} (s:St)
   (zero:isGoalW (TARGET_FULL &&& m) s.ws=false)
   (b:(kidsLB m p g (k+2) s).all (childReject perm m p g (k+2) 1)=true)
   (u:(kidsLU m p g (k+2) s).all (childReject perm m p g (k+2) 0)=true) :
   orbitReject perm m p g (k+3) 1 s=true:=by
 let t:=TARGET_FULL &&& m
 let test:=fun nu v zz ww => st (perm v) fun moved => if moved < v then false else if moved = v then
   nav perm m t p g (k+2) nu v zz ww else noptF m t (m ^^^ t) p g (k+2) nu v zz ww
 have flip (nu:Nat) (c:St) (h:childReject perm m p g (k+2) nu c=true) :
     test nu c.ls c.pz c.ws=false:=by
   simp only [test,childReject,st_eq,orbitReject,reject1C,t] at h ⊢
   split at h <;> simp_all
 have rb:(kidsLB m p g (k+2) s).any (fun c => test 1 c.ls c.pz c.ws)=false:=
   List.any_eq_false.mpr (fun c hc => by simp [flip 1 c (Bp.mp b c hc)])
 have ru:(kidsLU m p g (k+2) s).any (fun c => test 0 c.ls c.pz c.ws)=false:=
   List.any_eq_false.mpr (fun c hc => by simp [flip 0 c (Bp.mp u c hc)])
 simp only [orbitReject,nav]
 split
 · rfl
 · change !(stepF m t p g (k+2) (test 1) (test 0) s.ls s.pz s.ws)=true
   rw [stepF_eq m t p g (k+2) (test 1) (test 0) s]
   simp [rb,ru,t,zero]

end Sym
namespace RootEnum
def pass (p g k:Nat) (picked:Cu) (n s0 s1 pz:Nat):Bool:=
 !picked.isEmpty&&Nat.ble n (k+1)&&Nat.beq (Nat.land pz g) g &&
   Nat.beq (Bool.rec (motive:=fun _ => Nat) s0 s1 (!Nat.beq n (k+1))) p &&
   (if Nat.beq n k then disjPair p picked else true)
def go (p g k:Nat):Cu → Cu → Nat → Nat → Nat → Nat → Cv → Cv
 | [],picked,n,s0,s1,pz,acc =>
   if pass p g k picked n s0 s1 pz then ⟨0,pz,picked⟩::acc else acc
 | w::xs,picked,n,s0,s1,pz,acc =>
   go p g k xs picked n s0 s1 pz
     (go p g k xs (w::picked) (n+1) (s0 ||| w.s0) (s1 ||| w.s1) (pz-w.c) acc)
def inc (m a k p g b:Nat) (Ac:Cp):Cv:=
 go p g k (mkInpwA1 m (TARGET_FULL &&& m) Ac (inpA1 a)).reverse [] 0 0 0 b []
lemma accMem {p g k s}:∀ (xs picked:Cu) (n s0 s1 pz:Nat) (tail:Cv),
   s ∈ tail → s ∈ go p g k xs picked n s0 s1 pz tail:=by
 intro xs
 induction xs with
 | nil =>
   intro picked n s0 s1 pz tail h
   simp only [go]
   split <;> simp_all
 | cons w xs ih =>
   intro picked n s0 s1 pz tail h
   exact ih _ _ _ _ _ _ (ih _ _ _ _ _ _ h)
lemma packedOk (p g b k:Nat) (xs:Cu) :
   pass p g k xs xs.length (ncuts false xs) (ncuts true xs) (b-sumC xs) = okRoot p g b k xs:=by
 unfold pass okRoot
 cases e:!Nat.beq xs.length (k+1) <;> rfl
lemma goMem {p g b k} {ys xs:Cu} (sub:ys.Sublist xs) :
   ∀ (picked:Cu) (tail:Cv),okRoot p g b k (ys.reverse++picked)=true →
   (⟨0,b-sumC (ys.reverse++picked),ys.reverse++picked⟩:St) ∈
     go p g k xs picked picked.length (ncuts false picked) (ncuts true picked) (b-sumC picked) tail:=by
 induction sub with
 | slnil =>
   intro picked tail h
   simp only [List.reverse_nil,List.nil_append] at *
   rw [go,packedOk,if_pos h]
   exact List.mem_cons_self
 | cons w sub ih =>
   intro picked tail h
   exact ih picked _ h
 | cons_cons w sub ih =>
   intro picked tail h
   simp only [List.reverse_cons,Br,List.singleton_append] at *
   simp only [go]
   apply accMem
   have q:=ih (w::picked) tail h
   simpa [ncuts_cons,wsep,Bool.rec,BZ,Nat.sub_sub,sumC,BM] using q
lemma covers {m a k p g b L s} (h:s ∈ slowRoots m a k 0 p g b L):s ∈ inc m a k p g b L:=by
 let xs:=mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)
 change s ∈ (xs.sublists.filter _).map _ at h
 obtain ⟨ys,hys,rfl⟩:=BH.mp h
 obtain ⟨sub,yes⟩:=BF.mp hys
 have t:=BI.mp sub
 have ok:okRoot p g b k ys=true:=(AB.mp yes).2
 have result:=goMem (b:=b) t.reverse [] [] (by simpa using ok)
 simpa [inc,xs,ncuts_nil,sumC] using result
end RootEnum
lemma bankCert {m a k:Nat} (p g bi:Nat) (L:Cp)
   (h:(checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L &&
     (if a=0 then roots1C m a k 0 p g bi L else RootEnum.inc m a k p g bi L).all (reject1C m p g k 1))=true)
   (hs:∀ j ∈ L,BankLB1 j.1 a (j.2 - 1)):BankLB1 m a k:=by
 apply subRefute1From_of_rootFree1 (quickCert (m:=m) (a:=a) (k:=k) (rq:=0) p g bi L ?_ hs)
 by_cases eq:a=0
 · simpa [eq] using h
 · simp only [if_neg eq,AB,Bp] at h ⊢
   refine ⟨h.1,fun t ht => h.2 t (RootEnum.covers ?_)⟩
   simpa [roots1C,eq] using ht

end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
namespace MovingBank
structure Bank where
 mask:Nat
 budget:Nat
 pool:Cr
def Good (b:Bank):Prop:=
 ¬ build (bopM b.mask) (uopM b.mask) (TARGET_FULL &&& b.mask) b.budget 1 b.pool.toFinset
def available (b:Bank) (w:W):Bool:=
 let z:=w.tt &&& b.mask
 z == 0||z == b.mask||b.pool.contains z
def eligible (m t nu k:Nat) (ws:Cu) (b:Bank):Bool:=
 nu ≤ 1&&(b.mask &&& m == b.mask)&&(t &&& b.mask == TARGET_FULL &&& b.mask) &&
   (t &&& b.mask != 0)&&(t &&& b.mask != b.mask) &&
   (k ≤ b.budget+(ws.filter (fun w => isFlatOn b.mask w.tt)).length) &&
   ws.all (available b)
lemma countFlat (n:Nat) (ws:Cu) (nd:(ws.map W.tt).Nodup) :
   (ws.filter (fun w => isFlatOn n w.tt)).length =
   (((ws.map W.tt).toFinset).filter (fun v => isFlatOn n v=true)).card:=by
 induction ws with
 | nil => simp
 | cons w Af ih =>
   have dq:=BK.mp nd
   rw [List.map_cons,List.toFinset_cons,AT]
   cases e:isFlatOn n w.tt <;> simp [e,ih dq.2,dq.1]
lemma eligibleSound {m t nu k ls:Nat} {ws:Cu} {zs:Cr} {b:Bank}
   (good:Good b) (nd:(ws.map W.tt).Nodup)
   (tr:livePor (bopM m) (uopM m) t nu ls zs (ws.map W.tt).toFinset)
   (hl:zs.length ≤ k):eligible m t nu k ws b ≠ true:=by
 intro h
 simp only [eligible,AA,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨⟨⟨hn,hm⟩,ht⟩,h0⟩,h1⟩,hk⟩,hp⟩:=h
 have ha:∀ x ∈ (ws.map W.tt).toFinset,inAvailM b.mask b.pool.toFinset (x &&& b.mask):=by
   intro x hx
   obtain ⟨w,hw,rfl⟩:=BH.mp (BJ.mp hx)
   have wb:=Bp.mp hp w hw
   simpa only [available,AJ,beq_iff_eq,Bt,
     inAvailM,BJ,or_assoc] using wb
 obtain ⟨g,u,cost,hu,built⟩:=liveTrace_proj_submat hm h0 h1 zs _ _ (livePor_to_trace tr) ha
 rw [ht] at built
 have flat:=countFlat b.mask ws nd
 exact good (build_mono_u (build_mono built (by omega)) (by omega))
end MovingBank
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank
lemma fromBank {n a q:Nat} (given:BankLB1 n a q) (pool:Cr)
   (eq:avMA1 n (inpA1 a) = pool.toFinset):Good ⟨n,q,pool⟩:=by
 unfold Good
 change ¬ build (bopM n) (uopM n) (TARGET_FULL &&& n) q 1 pool.toFinset
 rw [← eq]
 exact given
def selectCut (key:Nat) (pick:Nat → Option {b:Bank // Good b})
   (code:Nat → Nat → Cu → Nat):StateCut where
 test m t nu k ws:=if m == key then
   match pick (code k nu ws) with
   | none => false
   | some b => eligible m t nu k ws b.val
   else false
 sound {m t nu k ls ws zs} nd tr hlen:=by
   intro cut
   try dsimp at cut
   split at cut
   · split at cut
     · contradiction
     · rename_i b _
       exact eligibleSound b.property nd tr hlen cut
   · contradiction
end PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank
def fourInputs (care:Nat):Ct:=
 ([0xaaaa &&& care,0xcccc &&& care,0xf0f0 &&& care,0xff00 &&& care]:Cr).toFinset
def patternLower (care val q:Nat):Prop:=
 ¬ build (bopM care) (uopM care) val q 1 (fourInputs care)
lemma fromPattern (b:Bank) {care val:Nat} (ps:Cp)
   (lower:patternLower care val b.budget)
   (eq:(Sym.applySw ps b.mask = care ∧ Sym.applySw ps (TARGET_FULL &&& b.mask) = val) ∧
     b.pool.toFinset.image (Sym.applySw ps) ⊆ fourInputs care):Good b:=by
 intro h
 have hh:=Sym.Av ps h
 rw [eq.1.1,eq.1.2] at hh
 exact lower (build_subset hh eq.2)
end PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.FourBank
def axes (m:Nat):Cr:=[0xaaaa,0xcccc,0xf0f0,0xff00].map (· &&& m)
def Ab (m t:Nat):Cp:=mkPairs m t (List.range 16)
def wires (m t:Nat):=(axes m).map (mkW (Ab m t) [])
lemma refute {m t k nu:Nat}
   (nz:t ≠ 0) (nt:t ≠ m)
   (hpool:(axes m).toFinset = ((wires m t).map W.tt).toFinset)
   (nd:((wires m t).map W.tt).Nodup)
   (wf:(wires m t).all (checkW m (Ab m t) [])=true)
   (check:(wires m t).sublists.all (fun l =>
     !noptF m t (m ^^^ t) (2^(Ab m t).length - 1) 0 k nu 0 0 l)=true) :
   ¬ build (bopM m) (uopM m) t k nu (axes m).toFinset:=by
 intro bad
 obtain ⟨zs,len,s,sub,tr⟩:=exists_min_por bad
 rw [hpool] at sub
 let l:=(wires m t).filter fun w => decide (w.tt ∈ s)
 have smaller:l.Sublist (wires m t):=Bv
 have poolEq:(l.map W.tt).toFinset = s:=by
   ext x
   simp only [l,BJ,BH,BF,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hw⟩,rfl⟩; exact hw
   · intro hx
     obtain ⟨w,hw,eq⟩:=BH.mp (BJ.mp (sub hx))
     exact ⟨w,⟨hw,eq ▸ hx⟩,eq⟩
 rw [← poolEq] at tr
 have no:=Bp.mp check l (BI.mpr smaller)
 have hInv:LaneInv (fun _ => ∅) [] nu nu k 0 l:=by simp [LaneInv]
 have found:=noptF_complete (Ab:=Ab m t) (Ac:=[]) nz nt
   (valid_mkPairs m t (List.range 16)) (by simp) k nu 0 0 zs l
   (nd.sublist (smaller.map W.tt))
   (fun w hw => checkW_WWF (Bp.mp wf w (smaller.subset hw))) hInv tr len
 change noptF m t (m ^^^ t) (2^(Ab m t).length-1) 0 k nu 0 0 l=true at found
 change (!noptF m t (m ^^^ t) (2^(Ab m t).length-1) 0 k nu 0 0 l)=true at no
 rw [found] at no
 contradiction
end PEqualNP.Outside.V_meta_124611__k14_aux.FourBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.FourBank
set_option maxRecDepth 100000 in
lemma c319_27_5:¬ build (bopM 319) (uopM 319) 27 5 1 (axes 319).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c623_548_5:¬ build (bopM 623) (uopM 623) 548 5 1 (axes 623).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c638_540_5:¬ build (bopM 638) (uopM 638) 540 5 1 (axes 638).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c711_134_5:¬ build (bopM 711) (uopM 711) 134 5 1 (axes 711).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c863_322_6:¬ build (bopM 863) (uopM 863) 322 6 1 (axes 863).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c863_331_6:¬ build (bopM 863) (uopM 863) 331 6 1 (axes 863).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c877_300_6:¬ build (bopM 877) (uopM 877) 300 6 1 (axes 877).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c877_577_6:¬ build (bopM 877) (uopM 877) 577 6 1 (axes 877).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c878_322_5:¬ build (bopM 878) (uopM 878) 322 5 1 (axes 878).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c905_264_4:¬ build (bopM 905) (uopM 905) 264 4 1 (axes 905).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c965_388_5:¬ build (bopM 965) (uopM 965) 388 5 1 (axes 965).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1639_582_5:¬ build (bopM 1639) (uopM 1639) 582 5 1 (axes 1639).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1654_532_5:¬ build (bopM 1654) (uopM 1654) 532 5 1 (axes 1654).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1703_646_6:¬ build (bopM 1703) (uopM 1703) 646 6 1 (axes 1703).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1914_856_5:¬ build (bopM 1914) (uopM 1914) 856 5 1 (axes 1914).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c2737_656_6:¬ build (bopM 2737) (uopM 2737) 656 6 1 (axes 2737).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c33673_33032_6:¬ build (bopM 33673) (uopM 33673) 33032 6 1 (axes 33673).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux.FourBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.FiveBank
def axes (m:Nat):Cr:=(([0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000].map (· &&& m)).eraseDups.filter (fun x => x != 0&&x != m))
def Ab (m t:Nat):Cp:=mkPairs m t (List.range 32)
def wires (m t:Nat):=(axes m).map (mkW (Ab m t) [])
lemma refute {m t k nu:Nat}
   (nz:t ≠ 0) (nt:t ≠ m)
   (hpool:(axes m).toFinset = ((wires m t).map W.tt).toFinset)
   (nd:((wires m t).map W.tt).Nodup)
   (wf:(wires m t).all (checkW m (Ab m t) [])=true)
   (check:(wires m t).sublists.all (fun l =>
     !noptF m t (m ^^^ t) (2^(Ab m t).length - 1) 0 k nu 0 0 l)=true) :
   ¬ build (bopM m) (uopM m) t k nu (axes m).toFinset:=by
 intro bad
 obtain ⟨zs,len,s,sub,tr⟩:=exists_min_por bad
 rw [hpool] at sub
 let l:=(wires m t).filter fun w => decide (w.tt ∈ s)
 have smaller:l.Sublist (wires m t):=Bv
 have poolEq:(l.map W.tt).toFinset = s:=by
   ext x
   simp only [l,BJ,BH,BF,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hw⟩,rfl⟩; exact hw
   · intro hx
     obtain ⟨w,hw,eq⟩:=BH.mp (BJ.mp (sub hx))
     exact ⟨w,⟨hw,eq ▸ hx⟩,eq⟩
 rw [← poolEq] at tr
 have no:=Bp.mp check l (BI.mpr smaller)
 have hInv:LaneInv (fun _ => ∅) [] nu nu k 0 l:=by simp [LaneInv]
 have found:=noptF_complete (Ab:=Ab m t) (Ac:=[]) nz nt
   (valid_mkPairs m t (List.range 32)) (by simp) k nu 0 0 zs l
   (nd.sublist (smaller.map W.tt))
   (fun w hw => checkW_WWF (Bp.mp wf w (smaller.subset hw))) hInv tr len
 change noptF m t (m ^^^ t) (2^(Ab m t).length-1) 0 k nu 0 0 l=true at found
 change (!noptF m t (m ^^^ t) (2^(Ab m t).length-1) 0 k nu 0 0 l)=true at no
 rw [found] at no
 contradiction
end PEqualNP.Outside.V_meta_124611__k14_aux.FiveBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.FiveBank
set_option maxRecDepth 100000 in
lemma c67450_856_6:¬ build (bopM 67450) (uopM 67450) 856 6 1 (axes 67450).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c68528_66192_7:¬ build (bopM 68528) (uopM 68528) 66192 7 1 (axes 68528).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c132981_132449_7:¬ build (bopM 132981) (uopM 132981) 132449 7 1 (axes 132981).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c136543_330_7:¬ build (bopM 136543) (uopM 136543) 330 7 1 (axes 136543).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198003_66595_7:¬ build (bopM 198003) (uopM 198003) 66595 7 1 (axes 198003).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198514_66114_6:¬ build (bopM 198514) (uopM 198514) 66114 6 1 (axes 198514).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198514_131920_6:¬ build (bopM 198514) (uopM 198514) 131920 6 1 (axes 198514).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198515_66400_7:¬ build (bopM 198515) (uopM 198515) 66400 7 1 (axes 198515).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198515_131920_7:¬ build (bopM 198515) (uopM 198515) 131920 7 1 (axes 198515).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c198516_66400_6:¬ build (bopM 198516) (uopM 198516) 66400 6 1 (axes 198516).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c201852_132176_6:¬ build (bopM 201852) (uopM 201852) 132176 6 1 (axes 201852).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c213055_65580_6:¬ build (bopM 213055) (uopM 213055) 65580 6 1 (axes 213055).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c213582_147462_7:¬ build (bopM 213582) (uopM 213582) 147462 7 1 (axes 213582).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c214222_147532_7:¬ build (bopM 214222) (uopM 214222) 147532 7 1 (axes 214222).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c214478_132160_7:¬ build (bopM 214478) (uopM 214478) 132160 7 1 (axes 214478).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c398182_266278_6:¬ build (bopM 398182) (uopM 398182) 266278 6 1 (axes 398182).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c460658_66114_7:¬ build (bopM 460658) (uopM 460658) 66114 7 1 (axes 460658).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c466990_65576_7:¬ build (bopM 466990) (uopM 466990) 65576 7 1 (axes 466990).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c487476_266272_7:¬ build (bopM 487476) (uopM 487476) 266272 7 1 (axes 487476).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c487536_405584_7:¬ build (bopM 487536) (uopM 487536) 405584 7 1 (axes 487536).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1452566_262672_7:¬ build (bopM 1452566) (uopM 1452566) 262672 7 1 (axes 1452566).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1452566_403474_7:¬ build (bopM 1452566) (uopM 1452566) 403474 7 1 (axes 1452566).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1476627_426002_7:¬ build (bopM 1476627) (uopM 1476627) 426002 7 1 (axes 1476627).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1517591_401428_7:¬ build (bopM 1517591) (uopM 1517591) 401428 7 1 (axes 1517591).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
lemma c1644953_594304_7:¬ build (bopM 1644953) (uopM 1644953) 594304 7 1 (axes 1644953).toFinset:=
 refute (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux.FiveBank
namespace PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank
lemma fromFive (b:Bank) {care val:Nat} (ps:Cp)
   (lower:¬ build (bopM care) (uopM care) val b.budget 1 (FiveBank.axes care).toFinset)
   (eq:(Sym.applySw ps b.mask = care ∧ Sym.applySw ps (TARGET_FULL &&& b.mask) = val) ∧
     b.pool.toFinset.image (Sym.applySw ps) ⊆ (FiveBank.axes care).toFinset):Good b:=by
 intro h
 have hh:=Sym.Av ps h
 rw [eq.1.1,eq.1.2] at hh
 exact lower (build_subset hh eq.2)
end PEqualNP.Outside.V_meta_124611__k14_aux.MovingBank

namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma cutBank {m a k r n b q:Nat} (bank:BankLB1 n b q)
   (ok:n &&& m = n ∧ TARGET_FULL &&& n ≠ 0 ∧ TARGET_FULL &&& n ≠ n ∧
     avMA1 n (inpA1 a) = avMA1 n (inpA1 b) ∧
     k ≤ q+(((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w=true)).card) :
   RF1 m a k r:=cutExact1 ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 bank
lemma restrictPool {m a b k:Nat} (bank:BankLB1 m b k)
   (ok:avMA1 m (inpA1 a) ⊆ avMA1 m (inpA1 b)):BankLB1 m a k:=
 fun h => bank (build_subset h ok)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
abbrev Z0:Nat:=68719476735
abbrev Z1:Nat:=528349151
abbrev Z2:Nat:=17452565520
abbrev Z3:Nat:=1056964608
abbrev Z4:Nat:=8726282760
abbrev Z5:Nat:=34905131040
abbrev Z6:Nat:=16515072
abbrev Z7:Nat:=385971671
abbrev Z8:Nat:=67645734912
abbrev Z9:Nat:=4363141380
abbrev Z10:Nat:=117469639
abbrev Z11:Nat:=352408917
abbrev Z12:Nat:=318768339
abbrev Z13:Nat:=20719862995
abbrev Z14:Nat:=494260253
abbrev Z15:Nat:=1090785345
abbrev Z16:Nat:=33806219231
abbrev Z17:Nat:=25082033623
abbrev Z18:Nat:=7516221895
abbrev Z19:Nat:=494260224
abbrev Z20:Nat:=385970199
abbrev Z21:Nat:=2181570690
abbrev Z22:Nat:=318846163
abbrev Z23:Nat:=511182750
abbrev Z24:Nat:=460175067
abbrev Z25:Nat:=391999511
abbrev Z26:Nat:=426086425
abbrev Z27:Nat:=352407573
abbrev Z28:Nat:=385877463
abbrev Z29:Nat:=323826899
abbrev Z30:Nat:=460173339
abbrev Z31:Nat:=2235018905632
abbrev Z32:Nat:=460064475
abbrev Z33:Nat:=385875991
abbrev Z36:Nat:=41439881638
abbrev Z37:Nat:=11995755200
abbrev Z38:Nat:=2235002128416
abbrev Z46:Nat:=23991510400
abbrev Z47:Nat:=0x820820820
abbrev Z48:Nat:=32715696030
abbrev mask0:Nat:=0xfffffffff
abbrev mask1:Nat:=0x7fffffffffffffff
abbrev mask2:Nat:=0xffffffffffffffff
abbrev mask3:Nat:=0xfffff
abbrev mask4:Nat:=0x7ffffffff
abbrev mask5:Nat:=0xffffffffffffffffffffffff
abbrev mask6:Nat:=0xfffffffffffffffffffffffffffffffffffffff
abbrev mask7:Nat:=0x3fffffffffffff
abbrev mask8:Nat:=0x820820820820820820820820820
abbrev mask9:Nat:=0xfffffffffffffff
abbrev mask10:Nat:=0xfffffffffffffffffffffffff
abbrev mask11:Nat:=0x7ffffffffffffffffffffffff
lemma verify {p:Prop} [Decidable p] (h:p:=by decide +kernel):p:=h
set_option maxRecDepth 100000 in
lemma reuseBank0:BankLB1 13844532 1289 7:=
 bankCert 262143 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank1:BankLB1 872628276 1285 7:=moveBank [(29,17),(28,14),(26,16),(4,2),(29,23),(26,20),(28,22)] (by decide +kernel) reuseBank0
lemma reuseBank2:BankLB1 13844532 1285 7:=moveBank [(23,29),(22,28),(20,26)] (by decide +kernel) reuseBank1
set_option maxRecDepth 100000 in
lemma reuseBank3:BankLB1 Z12 1106 7:=
 bankCert 262143 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank4:BankLB1 838864050 1169 7:=moveBank [(11,1),(10,0),(7,4),(5,25),(7,24),(11,28),(29,7),(11,6),(5,10)] (by decide +kernel) reuseBank3
lemma reuseBank5:BankLB1 838864050 1170 7:=moveBank [(5,11),(1,10),(4,7),(25,28)] (by decide +kernel) reuseBank4
lemma reuseBank6:BankLB1 Z12 195 7:=moveBank [(28,1),(25,0),(24,4),(10,25),(7,24),(6,28)] (by decide +kernel) reuseBank3
set_option maxRecDepth 100000 in
lemma reuseBank7:BankLB1 117469191 209 7:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank8:BankLB1 6656025 581 7:=moveBank [(22,14),(21,13),(18,12),(16,26),(15,25),(18,24),(4,2),(3,1)] (by decide +kernel) reuseBank7
lemma reuseBank9:BankLB1 13844532 2313 7:=moveBank [(16,17),(22,5),(20,2),(23,4)] (by decide +kernel) reuseBank0
lemma reuseBank10:BankLB1 Z12 209 7:=moveBank [(10,1),(6,0),(7,4),(28,25)] (by decide +kernel) reuseBank3
lemma reuseBank11:BankLB1 5591061 332 7:=moveBank [(4,23),(0,22),(2,20),(0,5),(18,4),(16,17),(12,16)] (by decide +kernel) reuseBank2
set_option maxRecDepth 100000 in
lemma reuseBank12:BankLB1 117469191 213 6:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank13:BankLB1 7454748 781 6:=moveBank [(22,14),(21,13),(20,12),(4,26),(3,25),(2,24),(16,2),(15,1),(22,0)] (by decide +kernel) reuseBank12
set_option maxRecDepth 100000 in
lemma reuseBank14:BankLB1 100663680 146 3:=
 bankCert 15 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank15:BankLB1 4456465 73 3:=moveBank [(22,8),(18,7),(4,26),(0,25)] (by decide +kernel) reuseBank14
set_option maxRecDepth 100000 in
lemma reuseBank16:BankLB1 7720989 845 8:=
 bankCert mask4 2080 2337 [(7454748,7),(4456465,4)] (by decide +kernel) (ball_cons (restrictPool reuseBank13 (by decide +kernel)) (ball_cons (restrictPool reuseBank15 (by decide +kernel)) ball_nil))
lemma reuseBank17:BankLB1 117469191 212 6:=restrictPool reuseBank12 (by decide +kernel)
lemma reuseBank18:BankLB1 5768598 394 6:=moveBank [(4,2),(1,14),(4,26),(22,0),(19,12),(20,24),(10,1),(7,13),(8,25)] (by decide +kernel) reuseBank17
set_option maxRecDepth 100000 in
lemma reuseBank19:BankLB1 374867350 410 8:=
 bankCert mask0 32 33 [(5768598,7)] (by decide +kernel) (ball_cons (restrictPool reuseBank18 (by decide +kernel)) ball_nil)
lemma reuseBank20:BankLB1 Z26 1109 8:=moveBank [(21,4),(3,10),(27,28),(15,22),(18,2),(0,8),(24,26),(12,20),(15,1),(21,7),(27,25),(16,19)] (by decide +kernel) reuseBank19
lemma reuseBank21:BankLB1 Z27 1093 7:=moveBank [(26,29),(24,26),(14,5),(16,4),(12,2),(12,17),(0,14)] (by decide +kernel) reuseBank1
lemma reuseBank22:BankLB1 5591061 1093 7:=moveBank [(20,26),(22,28),(18,24)] (by decide +kernel) reuseBank21
lemma reuseBank23:BankLB1 5591061 1100 7:=moveBank [(2,20),(0,22),(4,18),(12,16)] (by decide +kernel) reuseBank22
lemma reuseBank24:BankLB1 Z20 1237 8:=moveBank [(14,22),(13,21),(12,18),(16,20),(2,4),(1,3),(26,16),(25,15),(24,12),(28,14)] (by decide +kernel) reuseBank16
set_option maxRecDepth 100000 in
lemma reuseBank25:BankLB1 Z13 1107 7:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma reuseBank26:BankLB1 119275975 339 7:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank27:BankLB1 23991420310 1299 7:=moveBank [(31,19),(25,1),(32,20),(26,2),(34,18),(28,0),(4,24),(10,6)] (by decide +kernel) reuseBank26
lemma reuseBank28:BankLB1 7633633735 339 7:=moveBank [(31,19),(32,20),(30,18)] (by decide +kernel) reuseBank26
set_option maxRecDepth 100000 in
lemma reuseBank29:BankLB1 25081939415 1363 9:=
 bankCert mask1 133152 137313 [(Z13,8),(23991420310,8),(7633633735,8)] (by decide +kernel) (ball_cons (restrictPool reuseBank25 (by decide +kernel)) (ball_cons (restrictPool reuseBank27 (by decide +kernel)) (ball_cons (restrictPool reuseBank28 (by decide +kernel)) ball_nil)))
lemma reuseBank30:BankLB1 Z12 1091 7:=moveBank [(25,28),(1,10),(4,7),(0,6)] (by decide +kernel) reuseBank6
lemma reuseBank31:BankLB1 5857302 1285 7:=moveBank [(19,23),(1,5),(13,17)] (by decide +kernel) reuseBank2
lemma reuseBank32:BankLB1 5857302 1289 7:=moveBank [(13,17),(1,5),(19,23)] (by decide +kernel) reuseBank0
set_option maxRecDepth 100000 in
lemma reuseBank33:BankLB1 117440967 337 7:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma reuseBank34:BankLB1 117440967 339 6:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma reuseBank35:BankLB1 323747859 1240 6:=moveBank [(0,25),(18,26),(19,2),(4,7),(28,6),(22,8)] (by decide +kernel) reuseBank34
lemma reuseBank36:BankLB1 1170 1154 3:=moveBank [(1,8),(4,26),(10,25)] (by decide +kernel) reuseBank14
set_option maxRecDepth 100000 in
lemma reuseBank37:BankLB1 323749075 1242 8:=
 bankCert mask4 2080 2337 [(323747859,7),(1170,4)] (by decide +kernel) (ball_cons (restrictPool reuseBank35 (by decide +kernel)) (ball_cons (restrictPool reuseBank36 (by decide +kernel)) ball_nil))
lemma reuseBank38:BankLB1 Z28 1363 8:=moveBank [(1,0),(1,6),(4,24),(2,18),(25,1),(4,7),(28,25),(26,19),(28,10),(8,22)] (by decide +kernel) reuseBank37
lemma reuseBank39:BankLB1 Z27 1285 7:=moveBank [(24,29),(0,5),(12,17)] (by decide +kernel) reuseBank1
lemma reuseBank40:BankLB1 5591061 1285 7:=moveBank [(18,23),(0,5),(12,17)] (by decide +kernel) reuseBank2
lemma reuseBank41:BankLB1 5591061 1289 7:=moveBank [(12,17),(0,5),(18,23)] (by decide +kernel) reuseBank0
lemma reuseBank42:BankLB1 Z12 1169 7:=moveBank [(6,11),(0,5),(24,29)] (by decide +kernel) reuseBank4
lemma reuseBank43:BankLB1 Z12 1170 7:=moveBank [(0,5),(6,11),(24,29)] (by decide +kernel) reuseBank5
lemma reuseBank44:BankLB1 374956054 1433 8:=moveBank [(14,22),(26,21),(2,18),(13,4),(25,3),(1,0),(19,2),(28,15),(13,12)] (by decide +kernel) reuseBank16
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma top2031:RF1 Z0 2031 13 2031:=
 cutBank reuseBank1 (by decide +kernel)
lemma top2039:RF1 Z0 2039 13 2039:=
 cutBank reuseBank2 (by decide +kernel)
lemma top2043:RF1 Z0 2043 13 2043:=
 cutBank reuseBank0 (by decide +kernel)
lemma top2045:RF1 Z0 2045 13 2045:=
 cutBank reuseBank4 (by decide +kernel)
lemma top2046:RF1 Z0 2046 13 2046:=
 cutBank reuseBank5 (by decide +kernel)
lemma top3055:RF1 Z0 3055 13 3055:=
 cutBank reuseBank6 (by decide +kernel)
lemma top3063:RF1 Z0 3063 13 3063:=
 cutBank reuseBank8 (by decide +kernel)
lemma top3067:RF1 Z0 3067 13 3067:=
 cutBank reuseBank9 (by decide +kernel)
lemma top3069:RF1 Z0 3069 13 3069:=
 cutBank reuseBank10 (by decide +kernel)
lemma top3070:RF1 Z0 3070 13 3070:=
 cutBank reuseBank11 (by decide +kernel)
lemma top3071:RF1 Z0 3071 13 3071:=
 cutBank reuseBank16 (by decide +kernel)
lemma top3575:RF1 Z0 3575 13 3575:=
 cutBank reuseBank20 (by decide +kernel)
lemma top3823:RF1 Z0 3823 13 3823:=
 cutBank reuseBank21 (by decide +kernel)
lemma top3831:RF1 Z0 3831 13 3831:=
 cutBank reuseBank22 (by decide +kernel)
lemma top3835:RF1 Z0 3835 13 3835:=
 cutBank reuseBank7 (by decide +kernel)
lemma top3838:RF1 Z0 3838 13 3838:=
 cutBank reuseBank23 (by decide +kernel)
lemma top3839:RF1 Z0 3839 13 3839:=
 cutBank reuseBank24 (by decide +kernel)
lemma top3935:RF1 Z0 3935 13 3935:=
 cutBank reuseBank29 (by decide +kernel)
lemma top3951:RF1 Z0 3951 13 3951:=
 cutBank reuseBank30 (by decide +kernel)
lemma top3959:RF1 Z0 3959 13 3959:=
 cutBank reuseBank31 (by decide +kernel)
lemma top3963:RF1 Z0 3963 13 3963:=
 cutBank reuseBank32 (by decide +kernel)
lemma top3965:RF1 Z0 3965 13 3965:=
 cutBank reuseBank33 (by decide +kernel)
lemma top3966:RF1 Z0 3966 13 3966:=
 cutBank reuseBank3 (by decide +kernel)
lemma top3967:RF1 Z0 3967 13 3967:=
 cutBank reuseBank38 (by decide +kernel)
lemma top4015:RF1 Z0 4015 13 4015:=
 cutBank reuseBank39 (by decide +kernel)
lemma top4023:RF1 Z0 4023 13 4023:=
 cutBank reuseBank40 (by decide +kernel)
lemma top4027:RF1 Z0 4027 13 4027:=
 cutBank reuseBank41 (by decide +kernel)
lemma top4029:RF1 Z0 4029 13 4029:=
 cutBank reuseBank42 (by decide +kernel)
lemma top4030:RF1 Z0 4030 13 4030:=
 cutBank reuseBank43 (by decide +kernel)
lemma top4091:RF1 Z0 4091 13 4091:=
 cutBank reuseBank44 (by decide +kernel)
lemma top4094:RF1 Z0 4094 13 4094:=
 cutBank reuseBank37 (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
namespace SupportProof
inductive Plan where
 | dead (i j:Nat)
 | known
 | split (wire smaller required:Nat) (absent present:Plan)
def check (m:Nat) (ids:Cr) (a r:Nat):Plan → Bool
 | .dead i j => decide (m.testBit i=true ∧ m.testBit j=true ∧
      (TARGET_FULL &&& m).testBit i ≠ (TARGET_FULL &&& m).testBit j ∧
      ∀ w ∈ avMA1 m (inpA1 a),w.testBit i = w.testBit j)
 | .known => decide (a = r ∧ a ∈ ids)
 | .split wire b s l h =>
     (inpA1 a).all (fun t => t == wire||(inpA1 b).contains t) &&
     decide ((inpA1 s).toFinset ⊆ (wire::inpA1 r).toFinset) &&
     check m ids b r l&&check m ids a s h
lemma sound {m a r k:Nat} {ids:Cr} (given:∀ v ∈ ids,RF1 m v k v)
   (p:Plan) (ok:check m ids a r p=true):RF1 m a k r:=by
 induction p generalizing a r with
 | dead i j =>
     have h:=of_decide_eq_true ok
     exact unavailable1 h.1 h.2.1 h.2.2.1 h.2.2.2
 | known =>
     have h:=of_decide_eq_true ok
     exact h.1 ▸ given a h.2
 | split wire b s l h il ih =>
     simp only [check,AA,decide_eq_true_eq] at ok
     apply rootFree1_split wire ok.1.1.1 (il ok.1.2)
     intro zs bank len avail required live
     exact ih ok.2 zs bank len avail
       (fun x hx => required x (BJ.mp (ok.1.1.2 (BJ.mpr hx)))) live
def Banks (m k:Nat):Cr → Prop
 | [] => True
 | a::Af => RF1 m a k a ∧ Banks m k Af
lemma available {m k:Nat} {ids:Cr} (h:Banks m k ids):∀ a ∈ ids,RF1 m a k a:=by
 induction ids with
 | nil => simp
 | cons a Af ih =>
     intro v mem
     rcases List.mem_cons.mp mem with eq | tail
     · exact eq ▸ h.1
     · exact ih h.2 v tail
end SupportProof
namespace Sym
lemma ordinaryOrbit (p:Nat → Nat) {m a k r:Nat} (h:RF1 m a k r):OrbitRF p m a k r:=
 fun zs S le sub req _ ok => h zs S le sub req ok
lemma partOrbit {m a r k:Nat} {ids:Cr} {p:Nat → Nat}
   (given:∀ v ∈ ids,OrbitRF p m v k v)
   (plan:SupportProof.Plan) (ok:SupportProof.check m ids a r plan=true):OrbitRF p m a k r:=by
 induction plan generalizing a r with
 | dead i j =>
   have c:=of_decide_eq_true ok
   exact ordinaryOrbit p (unavailable1 c.1 c.2.1 c.2.2.1 c.2.2.2)
 | known =>
   have c:=of_decide_eq_true ok
   exact c.1 ▸ given a c.2
 | split wire b t left right il ih =>
   simp only [SupportProof.check,AA,decide_eq_true_eq] at ok
   intro zs S len sub req can live
   by_cases mem:wire &&& m ∈ S
   · apply ih ok.2 zs S len sub _ can live
     intro u hu
     have v:=BJ.mp (ok.1.1.2 (BJ.mpr hu))
     rcases List.mem_cons.mp v with rfl | original
     · exact mem
     · exact req u original
   · apply il ok.1.2 zs S len _ req can live
     intro x hx
     have inOld:=sub hx
     simp only [avMA1,Ba,BJ,BH] at inOld ⊢
     obtain ⟨⟨w,hw,rfl⟩,nz,non⟩:=inOld
     refine ⟨⟨w,?_,rfl⟩,nz,non⟩
     have hi:=Bp.mp ok.1.1.1 w hw
     simp only [AJ,beq_iff_eq,Bt] at hi
     rcases hi with rfl | keep
     · exact (mem hx).elim
     · exact keep
lemma closeOrbit {m a k:Nat} (sw:Cp)
   (stable:applySw sw m=m ∧ applySw sw (TARGET_FULL &&& m)=TARGET_FULL &&& m ∧
     (avMA1 m (inpA1 a)).image (applySw sw) ⊆ avMA1 m (inpA1 a))
   (root:OrbitRF (applySw sw) m a k 0):BankLB1 m a k:=by
 intro b
 obtain ⟨zs,le,can,S,sub,live⟩:=existsOrbit sw stable b
 exact root zs S le sub (by change ∀ u ∈ ([]:Cr),_; simp) can live
end Sym

structure InputCases (k:Nat):Prop where
 r1951:RF1 Z0 1951 k 1951
 r1967:RF1 Z0 1967 k 1967
 r1975:RF1 Z0 1975 k 1975
 r1979:RF1 Z0 1979 k 1979
 r1981:RF1 Z0 1981 k 1981
 r1982:RF1 Z0 1982 k 1982
 r1983:RF1 Z0 1983 k 1983
 r2015:RF1 Z0 2015 k 2015
 r2031:RF1 Z0 2031 k 2031
 r2039:RF1 Z0 2039 k 2039
 r2043:RF1 Z0 2043 k 2043
 r2045:RF1 Z0 2045 k 2045
 r2046:RF1 Z0 2046 k 2046
 r2047:RF1 Z0 2047 k 2047
 r3039:RF1 Z0 3039 k 3039
 r3055:RF1 Z0 3055 k 3055
 r3063:RF1 Z0 3063 k 3063
 r3067:RF1 Z0 3067 k 3067
 r3069:RF1 Z0 3069 k 3069
 r3070:RF1 Z0 3070 k 3070
 r3071:RF1 Z0 3071 k 3071
 r3551:RF1 Z0 3551 k 3551
 r3567:RF1 Z0 3567 k 3567
 r3575:RF1 Z0 3575 k 3575
 r3579:RF1 Z0 3579 k 3579
 r3581:RF1 Z0 3581 k 3581
 r3582:RF1 Z0 3582 k 3582
 r3583:RF1 Z0 3583 k 3583
 r3807:RF1 Z0 3807 k 3807
 r3823:RF1 Z0 3823 k 3823
 r3831:RF1 Z0 3831 k 3831
 r3835:RF1 Z0 3835 k 3835
 r3837:RF1 Z0 3837 k 3837
 r3838:RF1 Z0 3838 k 3838
 r3839:RF1 Z0 3839 k 3839
 r3935:RF1 Z0 3935 k 3935
 r3951:RF1 Z0 3951 k 3951
 r3959:RF1 Z0 3959 k 3959
 r3963:RF1 Z0 3963 k 3963
 r3965:RF1 Z0 3965 k 3965
 r3966:RF1 Z0 3966 k 3966
 r3967:RF1 Z0 3967 k 3967
 r3999:RF1 Z0 3999 k 3999
 r4015:RF1 Z0 4015 k 4015
 r4023:RF1 Z0 4023 k 4023
 r4027:RF1 Z0 4027 k 4027
 r4029:RF1 Z0 4029 k 4029
 r4030:RF1 Z0 4030 k 4030
 r4031:RF1 Z0 4031 k 4031
 r4063:RF1 Z0 4063 k 4063
 r4079:RF1 Z0 4079 k 4079
 r4087:RF1 Z0 4087 k 4087
 r4091:RF1 Z0 4091 k 4091
 r4093:RF1 Z0 4093 k 4093
 r4094:RF1 Z0 4094 k 4094
 r4095:RF1 Z0 4095 k 4095
namespace InputCases
private def ids:Cr:=[1951,1967,1975,1979,1981,1982,1983,2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
def supports:SupportProof.Plan:=
 (.split 63 4094 1 (.split 4032 4092 2 (.dead 1 7) (.split 258048 4090 6 (.dead 0 12) (.split Z6 4086 14 (.dead 0 18) (.split Z3 4078 30 (.dead 0 24) (.split Z8 4062 62 (.dead 0 30) (.split Z15 4030 126 (.split Z21 3902 190 (.dead 6 7) (.split Z9 3774 446 (.dead 0 2) (.split Z4 3518 958 (.dead 12 15) (.split Z2 3006 1982 (.dead 0 4) (.split Z5 1982 4030 .known .known))))) (.split Z21 3966 254 (.split Z9 3710 382 (.dead 1 2) (.split Z4 3454 894 (.dead 7 9) (.split Z2 2942 1918 (.dead 1 4) (.split Z5 1918 3966 (.dead 7 11) .known)))) (.split Z9 3838 510 (.split Z4 3326 766 (.dead 2 3) (.split Z2 2814 1790 (.dead 14 16) (.split Z5 1790 3838 (.dead 2 5) .known))) (.split Z4 3582 1022 (.split Z2 2558 1534 (.dead 3 4) (.split Z5 1534 3582 (.dead 15 17) .known)) (.split Z2 3070 2046 (.split Z5 1022 3070 (.dead 4 5) .known) (.split Z5 2046 4094 .known .known))))))))))) (.split Z21 3967 129 (.split Z15 3903 65 (.dead 6 7) (.split Z9 3711 321 (.dead 1 2) (.split Z4 3455 833 (.dead 7 9) (.split Z2 2943 1857 (.dead 1 4) (.split Z5 1919 3905 (.dead 7 11) (.split 4032 3965 3907 (.split 258048 3961 3909 (.dead 6 12) (.split Z6 3957 3917 (.dead 6 18) (.split Z3 3949 3933 (.dead 6 24) (.split Z8 3933 3965 (.dead 6 30) .known)))) (.split 258048 3963 3911 (.split Z6 3955 3915 (.dead 14 20) (.split Z3 3947 3931 (.dead 13 25) (.split Z8 3931 3963 (.dead 14 32) .known))) (.split Z6 3959 3919 (.split Z3 3943 3927 (.dead 19 25) (.split Z8 3927 3959 (.dead 22 34) .known)) (.split Z3 3951 3935 (.split Z8 3919 3951 (.dead 25 31) .known) (.split Z8 3935 3967 .known .known)))))))))) (.split 4032 4093 131 (.split 258048 4089 133 (.dead 6 12) (.split Z6 4085 141 (.dead 6 18) (.split Z3 4077 157 (.dead 6 24) (.split Z8 4061 189 (.dead 6 30) (.split Z15 4029 253 (.split Z9 3773 445 (.dead 0 2) (.split Z4 3517 957 (.dead 12 15) (.split Z2 3005 1981 (.dead 0 4) (.split Z5 1981 4029 .known .known)))) (.split Z9 3837 509 (.split Z4 3325 765 (.dead 2 3) (.split Z2 2813 1789 (.dead 14 16) (.split Z5 1789 3837 (.dead 2 5) .known))) (.split Z4 3581 1021 (.split Z2 2557 1533 (.dead 3 4) (.split Z5 1533 3581 (.dead 15 17) .known)) (.split Z2 3069 2045 (.split Z5 1021 3069 (.dead 4 5) .known) (.split Z5 2045 4093 .known .known))))))))) (.split Z9 3839 387 (.split Z15 3775 195 (.dead 0 2) (.split Z4 3327 707 (.dead 2 3) (.split Z2 2815 1731 (.dead 14 16) (.split Z5 1791 3779 (.dead 2 5) (.split 258048 3835 3783 (.split Z6 3827 3787 (.dead 14 20) (.split Z3 3819 3803 (.dead 13 25) (.split Z8 3803 3835 (.dead 14 32) .known))) (.split Z6 3831 3791 (.split Z3 3815 3799 (.dead 19 25) (.split Z8 3799 3831 (.dead 22 34) .known)) (.split Z3 3823 3807 (.split Z8 3791 3823 (.dead 25 31) .known) (.split Z8 3807 3839 .known .known)))))))) (.split 258048 4091 391 (.split Z6 4083 395 (.dead 14 20) (.split Z3 4075 411 (.dead 13 25) (.split Z8 4059 443 (.dead 14 32) (.split Z15 4027 507 (.split Z4 3515 955 (.dead 12 15) (.split Z2 3003 1979 (.dead 0 4) (.split Z5 1979 4027 .known .known))) (.split Z4 3579 1019 (.split Z2 2555 1531 (.dead 3 4) (.split Z5 1531 3579 (.dead 15 17) .known)) (.split Z2 3067 2043 (.split Z5 1019 3067 (.dead 4 5) .known) (.split Z5 2043 4091 .known .known))))))) (.split Z4 3583 903 (.split Z15 3519 455 (.dead 12 15) (.split Z2 2559 1479 (.dead 3 4) (.split Z5 1535 3527 (.dead 15 17) (.split Z6 3575 3535 (.split Z3 3559 3543 (.dead 19 25) (.split Z8 3543 3575 (.dead 22 34) .known)) (.split Z3 3567 3551 (.split Z8 3535 3567 (.dead 25 31) .known) (.split Z8 3551 3583 .known .known)))))) (.split Z6 4087 911 (.split Z3 4071 919 (.dead 19 25) (.split Z8 4055 951 (.dead 22 34) (.split Z15 4023 1015 (.split Z2 2999 1975 (.dead 0 4) (.split Z5 1975 4023 .known .known)) (.split Z2 3063 2039 (.split Z5 1015 3063 (.dead 4 5) .known) (.split Z5 2039 4087 .known .known))))) (.split Z2 3071 1935 (.split Z15 3007 975 (.dead 0 4) (.split Z5 1023 3023 (.dead 4 5) (.split Z3 3055 3039 (.split Z8 3023 3055 (.dead 25 31) .known) (.split Z8 3039 3071 .known .known)))) (.split Z3 4079 1951 (.split Z8 4047 1967 (.dead 25 31) (.split Z15 4015 2031 (.split Z5 1967 4015 .known .known) (.split Z5 2031 4079 .known .known))) (.split Z8 4063 1983 (.split Z15 3999 2015 (.split Z5 1951 3999 .known .known) (.split Z5 2015 4063 .known .known)) (.split Z15 4031 2047 (.split Z5 1983 4031 .known .known) (.split Z5 2047 4095 .known .known))))))))))))
set_option maxRecDepth 100000 in
private lemma covered:SupportProof.check Z0 ids 4095 0 supports=true:=verify
lemma banks {k:Nat} (h:InputCases k):SupportProof.Banks Z0 k ids:=
 ⟨h.r1951,h.r1967,h.r1975,h.r1979,h.r1981,h.r1982,h.r1983,h.r2015,h.r2031,h.r2039,h.r2043,h.r2045,h.r2046,h.r2047,h.r3039,h.r3055,h.r3063,h.r3067,h.r3069,h.r3070,h.r3071,h.r3551,h.r3567,h.r3575,h.r3579,h.r3581,h.r3582,h.r3583,h.r3807,h.r3823,h.r3831,h.r3835,h.r3837,h.r3838,h.r3839,h.r3935,h.r3951,h.r3959,h.r3963,h.r3965,h.r3966,h.r3967,h.r3999,h.r4015,h.r4023,h.r4027,h.r4029,h.r4030,h.r4031,h.r4063,h.r4079,h.r4087,h.r4091,h.r4093,h.r4094,h.r4095,True.intro⟩
lemma full {k:Nat} (h:InputCases k):SubRefute Z0 k 1:=
 subRefute_of_from_all (subRefute1From_of_rootFree1 (SupportProof.sound (SupportProof.available (banks h)) supports covered))
end InputCases
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma oneHeadGroup (l:Cv) {f:St → Bool} (len:l.length ≤ 1) (h:f (l.headD ⟨0,0,[]⟩)=true):l.all f=true:=by
 cases l with
 | nil => rfl
 | cons x xs =>
   cases xs with
   | nil => exact oneTrue h
   | cons y ys => simp at len
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PrestBank35
abbrev f:=reject1C Z36 mask7 mask8
abbrev b:=kidsLB Z36 mask7 mask8
abbrev u:=kidsLU Z36 mask7 mask8
def l0:Cv:=roots1C Z36 407 9 0 mask7 mask8 0x9659659249248e38e38e38e1861 [(40802347430,8),(41439725990,8),(637692326,8),(40802191782,6),(41439879206,6),(41439881600,6),(158118,6),(637536678,6),(637689894,6),(637692288,6),(37077649570,5),(38654855460,5),(149796,5),(570427554,5),(37077649536,4),(38654853156,4),(147492,4),(570427520,4)]
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 8 s1
def l3:Cv:=u 8 s1
def l4:Cv:=l2.take 15
def l5:Cv:=l2.drop 15
set_option maxRecDepth 100000 in
lemma h10:l4.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h15:l5.all (f 8 1)=true:=verify
lemma h16:l2.all (f 8 1)=true:=splitGroup l2 15 h10 h15
set_option maxRecDepth 100000 in
lemma h17:l3.all (f 8 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h18:l0.all (f 9 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=6) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h16 h17)
end PEqualNP.Outside.V_meta_124611__k14_aux.PrestBank35
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t1
abbrev f:=reject1C Z13 mask0 32
abbrev b:=kidsLB Z13 mask0 32
abbrev u:=kidsLU Z13 mask0 32
def l0:Cv:=roots1C Z13 211 8 0 mask0 32 34 [(20719862976,6)]
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 7 s1
def l3:Cv:=u 7 s1
def l4:Cv:=l2.take 13
def l5:Cv:=l2.drop 13
set_option maxRecDepth 100000 in
lemma h6:l4.all (f 7 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h7:l5.all (f 7 1)=true:=verify
lemma h8:l2.all (f 7 1)=true:=splitGroup l2 13 h6 h7
set_option maxRecDepth 100000 in
lemma h9:l3.all (f 7 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h10:l0.all (f 8 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=5) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h8 h9)
end PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t1
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t15
abbrev f:=reject1C Z17 mask5 133152
abbrev b:=kidsLB Z17 mask5 133152
abbrev u:=kidsLU Z17 mask5 133152
def l0:Cv:=roots1C Z17 1239 10 0 mask5 133152 137378 [(Z18,8),(Z46,8),(25082032151,9)]
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 9 s1
def l3:Cv:=u 9 s1
def l4:Cv:=l2.take 6
def l5:Cv:=l2.drop 6
set_option maxRecDepth 100000 in
lemma h6:l4.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h7:l5.all (f 9 1)=true:=verify
lemma h8:l2.all (f 9 1)=true:=splitGroup l2 6 h6 h7
set_option maxRecDepth 100000 in
lemma h9:l3.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h10:l0.all (f 10 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=7) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h8 h9)
end PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t15
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t19
end PEqualNP.Outside.V_meta_124611__k14_aux.PG4063t19
namespace PEqualNP.Outside.V_meta_124611__k14_aux.OrbitEight
def swaps:Cp:=[(0,28),(1,25),(2,26),(3,27),(4,24),(5,29),(6,10),(12,16),(18,22),(30,34)]
abbrev perm:=Sym.applySw swaps
abbrev reject:=Sym.childReject perm 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820
def root:=roots1C 33806219231 2007 11 2007 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x924923922861 [(16357848015,10),(32715696030,10),(29444015835,9),(7516221895,7),(31625170973,8),(11995755200,7),(23991510400,7),(27917395610,7)]
def start:=root.headD ⟨0,0,[]⟩
def bins:=kidsLB 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 10 start
def uns:=kidsLU 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 10 start
def ab1:=bins.take 25
def bb1:=bins.drop 25
def ab2:=ab1.take 12
def bb2:=ab1.drop 12
def ab3:=ab2.take 6
def bb3:=ab2.drop 6
def ab4:=ab3.take 3
def bb4:=ab3.drop 3
def ab5:=ab4.take 1
def bb5:=ab4.drop 1
lemma gb6:ab5.all (reject 10 1)=true:=by decide +kernel
lemma gb7:bb5.all (reject 10 1)=true:=by decide +kernel
lemma gb5:ab4.all (reject 10 1)=true:=splitGroup ab4 1 gb6 gb7
def ab8:=bb4.take 1
def bb8:=bb4.drop 1
lemma gb9:ab8.all (reject 10 1)=true:=by decide +kernel
lemma gb10:bb8.all (reject 10 1)=true:=by decide +kernel
lemma gb8:bb4.all (reject 10 1)=true:=splitGroup bb4 1 gb9 gb10
lemma gb4:ab3.all (reject 10 1)=true:=splitGroup ab3 3 gb5 gb8
def ab11:=bb3.take 3
def bb11:=bb3.drop 3
def ab12:=ab11.take 1
def bb12:=ab11.drop 1
lemma gb13:ab12.all (reject 10 1)=true:=by decide +kernel
lemma gb14:bb12.all (reject 10 1)=true:=by decide +kernel
lemma gb12:ab11.all (reject 10 1)=true:=splitGroup ab11 1 gb13 gb14
def ab15:=bb11.take 1
def bb15:=bb11.drop 1
lemma gb16:ab15.all (reject 10 1)=true:=by decide +kernel
lemma gb17:bb15.all (reject 10 1)=true:=by decide +kernel
lemma gb15:bb11.all (reject 10 1)=true:=splitGroup bb11 1 gb16 gb17
lemma gb11:bb3.all (reject 10 1)=true:=splitGroup bb3 3 gb12 gb15
lemma gb3:ab2.all (reject 10 1)=true:=splitGroup ab2 6 gb4 gb11
def ab18:=bb2.take 6
def bb18:=bb2.drop 6
def ab19:=ab18.take 3
def bb19:=ab18.drop 3
def ab20:=ab19.take 1
def bb20:=ab19.drop 1
lemma gb21:ab20.all (reject 10 1)=true:=by decide +kernel
lemma gb22:bb20.all (reject 10 1)=true:=by decide +kernel
lemma gb20:ab19.all (reject 10 1)=true:=splitGroup ab19 1 gb21 gb22
def ab23:=bb19.take 1
def bb23:=bb19.drop 1
lemma gb24:ab23.all (reject 10 1)=true:=by decide +kernel
lemma gb25:bb23.all (reject 10 1)=true:=by decide +kernel
lemma gb23:bb19.all (reject 10 1)=true:=splitGroup bb19 1 gb24 gb25
lemma gb19:ab18.all (reject 10 1)=true:=splitGroup ab18 3 gb20 gb23
def ab26:=bb18.take 3
def bb26:=bb18.drop 3
def ab27:=ab26.take 1
def bb27:=ab26.drop 1
lemma gb28:ab27.all (reject 10 1)=true:=by decide +kernel
lemma gb29:bb27.all (reject 10 1)=true:=by decide +kernel
lemma gb27:ab26.all (reject 10 1)=true:=splitGroup ab26 1 gb28 gb29
def ab30:=bb26.take 2
def bb30:=bb26.drop 2
lemma gb31:ab30.all (reject 10 1)=true:=by decide +kernel
lemma gb32:bb30.all (reject 10 1)=true:=by decide +kernel
lemma gb30:bb26.all (reject 10 1)=true:=splitGroup bb26 2 gb31 gb32
lemma gb26:bb18.all (reject 10 1)=true:=splitGroup bb18 3 gb27 gb30
lemma gb18:bb2.all (reject 10 1)=true:=splitGroup bb2 6 gb19 gb26
lemma gb2:ab1.all (reject 10 1)=true:=splitGroup ab1 12 gb3 gb18
def ab33:=bb1.take 12
def bb33:=bb1.drop 12
def ab34:=ab33.take 6
def bb34:=ab33.drop 6
def ab35:=ab34.take 3
def bb35:=ab34.drop 3
def ab36:=ab35.take 1
def bb36:=ab35.drop 1
lemma gb37:ab36.all (reject 10 1)=true:=by decide +kernel
lemma gb38:bb36.all (reject 10 1)=true:=by decide +kernel
lemma gb36:ab35.all (reject 10 1)=true:=splitGroup ab35 1 gb37 gb38
def ab39:=bb35.take 1
def bb39:=bb35.drop 1
lemma gb40:ab39.all (reject 10 1)=true:=by decide +kernel
lemma gb41:bb39.all (reject 10 1)=true:=by decide +kernel
lemma gb39:bb35.all (reject 10 1)=true:=splitGroup bb35 1 gb40 gb41
lemma gb35:ab34.all (reject 10 1)=true:=splitGroup ab34 3 gb36 gb39
def ab42:=bb34.take 3
def bb42:=bb34.drop 3
def ab43:=ab42.take 1
def bb43:=ab42.drop 1
lemma gb44:ab43.all (reject 10 1)=true:=by decide +kernel
lemma gb45:bb43.all (reject 10 1)=true:=by decide +kernel
lemma gb43:ab42.all (reject 10 1)=true:=splitGroup ab42 1 gb44 gb45
def ab46:=bb42.take 1
def bb46:=bb42.drop 1
lemma gb47:ab46.all (reject 10 1)=true:=by decide +kernel
lemma gb48:bb46.all (reject 10 1)=true:=by decide +kernel
lemma gb46:bb42.all (reject 10 1)=true:=splitGroup bb42 1 gb47 gb48
lemma gb42:bb34.all (reject 10 1)=true:=splitGroup bb34 3 gb43 gb46
lemma gb34:ab33.all (reject 10 1)=true:=splitGroup ab33 6 gb35 gb42
def ab49:=bb33.take 6
def bb49:=bb33.drop 6
def ab50:=ab49.take 3
def bb50:=ab49.drop 3
def ab51:=ab50.take 1
def bb51:=ab50.drop 1
lemma gb52:ab51.all (reject 10 1)=true:=by decide +kernel
lemma gb53:bb51.all (reject 10 1)=true:=by decide +kernel
lemma gb51:ab50.all (reject 10 1)=true:=splitGroup ab50 1 gb52 gb53
def ab54:=bb50.take 1
def bb54:=bb50.drop 1
lemma gb55:ab54.all (reject 10 1)=true:=by decide +kernel
lemma gb56:bb54.all (reject 10 1)=true:=by decide +kernel
lemma gb54:bb50.all (reject 10 1)=true:=splitGroup bb50 1 gb55 gb56
lemma gb50:ab49.all (reject 10 1)=true:=splitGroup ab49 3 gb51 gb54
def ab57:=bb49.take 3
def bb57:=bb49.drop 3
def ab58:=ab57.take 1
def bb58:=ab57.drop 1
lemma gb59:ab58.all (reject 10 1)=true:=by decide +kernel
lemma gb60:bb58.all (reject 10 1)=true:=by decide +kernel
lemma gb58:ab57.all (reject 10 1)=true:=splitGroup ab57 1 gb59 gb60
def ab61:=bb57.take 2
def bb61:=bb57.drop 2
lemma gb62:ab61.all (reject 10 1)=true:=by decide +kernel
lemma gb63:bb61.all (reject 10 1)=true:=by decide +kernel
lemma gb61:bb57.all (reject 10 1)=true:=splitGroup bb57 2 gb62 gb63
lemma gb57:bb49.all (reject 10 1)=true:=splitGroup bb49 3 gb58 gb61
lemma gb49:bb33.all (reject 10 1)=true:=splitGroup bb33 6 gb50 gb57
lemma gb33:bb1.all (reject 10 1)=true:=splitGroup bb1 12 gb34 gb49
lemma gb1:bins.all (reject 10 1)=true:=splitGroup bins 25 gb2 gb33
def au1:=uns.take 2
def bu1:=uns.drop 2
lemma gu2:au1.all (reject 10 0)=true:=by decide +kernel
def au3:=bu1.take 1
def bu3:=bu1.drop 1
lemma gu4:au3.all (reject 10 0)=true:=by decide +kernel
lemma gu5:bu3.all (reject 10 0)=true:=by decide +kernel
lemma gu3:bu1.all (reject 10 0)=true:=splitGroup bu1 1 gu4 gu5
lemma gu1:uns.all (reject 10 0)=true:=splitGroup uns 2 gu2 gu3
set_option maxRecDepth 100000 in
lemma all:root.all (Sym.orbitReject perm 33806219231 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 11 1)=true:=by
 have eqn:root = [start]:=by decide +kernel
 apply singletonGroup eqn
 exact Sym.collectKids perm (k:=8) start (by decide +kernel) gb1 gu1
set_option maxRecDepth 100000 in
lemma checked (deps:∀ j ∈ ([(16357848015,10),(32715696030,10),(29444015835,9),(7516221895,7),(31625170973,8),(11995755200,7),(23991510400,7),(27917395610,7)]:Cp),BankLB1 j.1 2007 (j.2-1)):Sym.OrbitRF perm 33806219231 2007 11 2007:=
 Sym.orbitCert (p:=0xfffffffffffffffffffffffffffffffffffffff) (g:=0x820820820820) (b:=0x924923922861) [(16357848015,10),(32715696030,10),(29444015835,9),(7516221895,7),(31625170973,8),(11995755200,7),(23991510400,7),(27917395610,7)] perm (checkNodeA_mk (by decide +kernel)) deps all
lemma addSym (D0:∀ j ∈ ([(16357848015,10),(32715696030,10),(29444015835,9),(7516221895,7),(31625170973,8),(11995755200,7)]:Cp),BankLB1 j.1 2007 (j.2-1)):∀ j ∈ ([(16357848015,10),(32715696030,10),(29444015835,9),(7516221895,7),(31625170973,8),(11995755200,7),(23991510400,7),(27917395610,7)]:Cp),BankLB1 j.1 2007 (j.2-1):=
(ball_cons (D0 (16357848015,10) (by decide)) (ball_cons (D0 (32715696030,10) (by decide)) (ball_cons (D0 (29444015835,9) (by decide)) (ball_cons (D0 (7516221895,7) (by decide)) (ball_cons (D0 (31625170973,8) (by decide)) (ball_cons (D0 (11995755200,7) (by decide)) (ball_cons (moveBank (m:=23991510400) (n:=7516221895) (a:=2007) (b:=2007) (k:=6) [(0,28),(1,25),(2,26),(3,27),(4,24),(5,29),(6,10),(12,16),(18,22),(30,34)] (by decide +kernel) (D0 (7516221895,7) (by decide))) (ball_cons (moveBank (m:=27917395610) (n:=11995755200) (a:=2007) (b:=2007) (k:=6) [(0,28),(1,25),(2,26),(3,27),(4,24),(5,29),(6,10),(12,16),(18,22),(30,34)] (by decide +kernel) (D0 (11995755200,7) (by decide))) ball_nil))))))))
end PEqualNP.Outside.V_meta_124611__k14_aux.OrbitEight

namespace PEqualNP.Outside.V_meta_124611__k14_aux
namespace Minor4063
set_option maxRecDepth 100000 in
lemma t0:BankLB1 20719862976 210 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t1:BankLB1 Z13 211 8:=
 subRefute1From_of_rootFree1 (certifyRoots (m:=Z13) (a:=211) (k:=8) (r:=0) mask0 32 34 [(20719862976,6)] PG4063t1.l0 (checkNodeA_mk (by decide +kernel)) rfl PG4063t1.h10 (ball_cons (samePool1 (m:=20719862976) (a:=inpA1 211) (b:=inpA1 210) (by decide +kernel) t0) ball_nil))
lemma t2:RF1 Z16 983 11 983:=
 cutBank t1 (by decide +kernel)
lemma t3:BankLB1 15267267456 402 5:=moveBank [(33,34),(31,30),(32,31),(27,10),(25,6),(26,7),(9,28),(26,24),(8,25)] (by decide +kernel) t0
lemma t4:BankLB1 30534647808 1300 5:=moveBank [(32,31),(34,32),(15,27),(14,25),(16,26),(15,9),(16,7),(28,8)] (by decide +kernel) t3
set_option maxRecDepth 100000 in
lemma t5:BankLB1 28353603200 1174 5:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t6:BankLB1 32715696000 1430 8:=
 bankCert mask2 133152 141474 [(15267267456,6),(30534647808,6),(28353603200,6)] (by decide +kernel) (ball_cons (samePool1 (m:=15267267456) (a:=inpA1 1430) (b:=inpA1 402) (by decide +kernel) t3) (ball_cons (samePool1 (m:=30534647808) (a:=inpA1 1430) (b:=inpA1 1300) (by decide +kernel) t4) (ball_cons (samePool1 (m:=28353603200) (a:=inpA1 1430) (b:=inpA1 1174) (by decide +kernel) t5) ball_nil)))
set_option maxRecDepth 100000 in
lemma t7:BankLB1 30534647836 1301 7:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
lemma t8:BankLB1 27917395610 1159 7:=moveBank [(3,15),(9,27),(31,32),(1,14),(7,26),(13,2),(4,16),(10,28)] (by decide +kernel) t7
lemma t9:BankLB1 15032386446 387 5:=moveBank [(3,27),(1,25),(2,26)] (by decide +kernel) t3
set_option maxRecDepth 100000 in
lemma t10:BankLB1 Z48 1431 10:=
 bankCert mask10 8521760 9578657 [(32715696000,9),(30534647836,8),(27917395610,8),(15032386446,6)] (by decide +kernel) (ball_cons (samePool1 (m:=32715696000) (a:=inpA1 1431) (b:=inpA1 1430) (by decide +kernel) t6) (ball_cons (samePool1 (m:=30534647836) (a:=inpA1 1431) (b:=inpA1 1301) (by decide +kernel) t7) (ball_cons (samePool1 (m:=27917395610) (a:=inpA1 1431) (b:=inpA1 1159) (by decide +kernel) t8) (ball_cons (samePool1 (m:=15032386446) (a:=inpA1 1431) (b:=inpA1 387) (by decide +kernel) t9) ball_nil))))
lemma t11:RF1 Z16 1495 11 1495:=
 cutBank t10 (by decide +kernel)
lemma t12:BankLB1 Z18 199 7:=moveBank [(32,31),(8,1),(14,25),(2,7),(13,26),(6,0),(12,24)] (by decide +kernel) reuseBank28
lemma t13:BankLB1 Z46 1174 7:=moveBank [(26,2),(25,1),(34,30),(10,6),(16,12),(28,0)] (by decide +kernel) t12
set_option maxRecDepth 100000 in
lemma t14:BankLB1 25082032151 1237 8:=
 bankCert 0x7fffffffffffff 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t15:BankLB1 Z17 1239 10:=
 subRefute1From_of_rootFree1 (certifyRoots (m:=Z17) (a:=1239) (k:=10) (r:=0) mask5 133152 137378 [(Z18,8),(Z46,8),(25082032151,9)] PG4063t15.l0 (checkNodeA_mk (by decide +kernel)) rfl PG4063t15.h10 (ball_cons (samePool1 (m:=Z18) (a:=inpA1 1239) (b:=inpA1 199) (by decide +kernel) t12) (ball_cons (samePool1 (m:=Z46) (a:=inpA1 1239) (b:=inpA1 1174) (by decide +kernel) t13) (ball_cons (samePool1 (m:=25082032151) (a:=inpA1 1239) (b:=inpA1 1237) (by decide +kernel) t14) ball_nil))))
lemma t16:RF1 Z16 1751 11 1751:=
 cutBank t15 (by decide +kernel)
lemma t17:RF1 Z16 1879 11 1879:=
 cutBank reuseBank29 (by decide +kernel)
lemma t19:BankLB1 Z13 1171 8:=moveBank [(30,34),(0,10),(6,28),(24,4),(31,30),(1,6),(7,24),(25,0)] (by decide +kernel) t1
lemma t20:RF1 Z16 1943 11 1943:=
 cutBank t19 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma t21:BankLB1 7633633735 467 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t22:BankLB1 Z37 726 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
lemma t23:BankLB1 14176800781 853 6:=moveBank [(0,6),(12,24),(32,31),(2,7),(14,25),(26,13),(3,9),(15,27)] (by decide +kernel) t22
set_option maxRecDepth 100000 in
lemma t24:BankLB1 16106189775 967 7:=
 bankCert mask2 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t25:BankLB1 16357848015 983 9:=
 bankCert mask10 8521760 8792226 [(7633633735,7),(Z37,7),(14176800781,7),(16106189775,8)] (by decide +kernel) (ball_cons (samePool1 (m:=7633633735) (a:=inpA1 983) (b:=inpA1 467) (by decide +kernel) t21) (ball_cons (samePool1 (m:=Z37) (a:=inpA1 983) (b:=inpA1 726) (by decide +kernel) t22) (ball_cons (samePool1 (m:=14176800781) (a:=inpA1 983) (b:=inpA1 853) (by decide +kernel) t23) (ball_cons (samePool1 (m:=16106189775) (a:=inpA1 983) (b:=inpA1 967) (by decide +kernel) t24) ball_nil))))
lemma t26:BankLB1 Z46 1430 6:=moveBank [(31,32),(25,8),(7,2),(13,26),(34,30),(28,6),(10,0),(16,24),(13,7),(25,1),(14,25)] (by decide +kernel) t21
lemma t30:BankLB1 Z48 1943 9:=moveBank [(34,30),(10,0),(28,6),(16,24),(4,12),(32,31),(8,1),(26,7),(14,25),(2,13),(26,2),(14,8),(9,3),(27,9),(15,27)] (by decide +kernel) t25
set_option maxRecDepth 100000 in
lemma t31:BankLB1 Z13 1235 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t32:BankLB1 11995710144 722 4:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma t33:BankLB1 27262976025 1617 4:=moveBank [(0,6),(34,31),(4,7),(28,25),(3,9)] (by decide +kernel) t32
lemma t34:BankLB1 27917289114 1667 4:=moveBank [(31,30),(1,0),(7,24),(10,28),(9,27)] (by decide +kernel) t33
set_option maxRecDepth 100000 in
lemma t35:BankLB1 28991031003 1731 5:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t36:BankLB1 29444015835 1747 8:=
 bankCert mask1 545392672 579746017 [(Z13,7),(11995710144,5),(27262976025,5),(27917289114,5),(28991031003,6)] (by decide +kernel) (ball_cons (samePool1 (m:=Z13) (a:=inpA1 1747) (b:=inpA1 1235) (by decide +kernel) t31) (ball_cons (samePool1 (m:=11995710144) (a:=inpA1 1747) (b:=inpA1 722) (by decide +kernel) t32) (ball_cons (samePool1 (m:=27262976025) (a:=inpA1 1747) (b:=inpA1 1617) (by decide +kernel) t33) (ball_cons (samePool1 (m:=27917289114) (a:=inpA1 1747) (b:=inpA1 1667) (by decide +kernel) t34) (ball_cons (samePool1 (m:=28991031003) (a:=inpA1 1747) (b:=inpA1 1731) (by decide +kernel) t35) ball_nil)))))
lemma t37:BankLB1 Z18 455 6:=moveBank [(1,25),(30,34),(0,28),(6,10),(12,16),(2,26)] (by decide +kernel) t26
set_option maxRecDepth 100000 in
lemma t38:BankLB1 31625170973 1877 7:=
 bankCert mask9 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma t39:Sym.OrbitRF OrbitEight.perm Z16 2007 11 2007:=
 OrbitEight.checked (OrbitEight.addSym (ball_cons (samePool1 (m:=16357848015) (a:=inpA1 2007) (b:=inpA1 983) (by decide +kernel) t25) (ball_cons (samePool1 (m:=Z48) (a:=inpA1 2007) (b:=inpA1 1943) (by decide +kernel) t30) (ball_cons (samePool1 (m:=29444015835) (a:=inpA1 2007) (b:=inpA1 1747) (by decide +kernel) t36) (ball_cons (samePool1 (m:=Z18) (a:=inpA1 2007) (b:=inpA1 455) (by decide +kernel) t37) (ball_cons (samePool1 (m:=31625170973) (a:=inpA1 2007) (b:=inpA1 1877) (by decide +kernel) t38) (ball_cons (samePool1 (m:=Z37) (a:=inpA1 2007) (b:=inpA1 726) (by decide +kernel) t22) ball_nil)))))))
def chosen:Cr:=[983,1495,1751,1879,1943,2007]
private def splitPlan:SupportProof.Plan:=(.split 63 2006 1 (.dead 0 30) (.split 4032 2005 3 (.dead 6 30) (.split 258048 2003 7 (.dead 14 32) (.split Z3 1991 23 (.dead 25 31) (.split Z15 1943 87 (.split Z21 1815 151 (.dead 6 7) (.split Z9 1687 407 (.dead 0 2) (.split Z4 1431 919 (.dead 12 15) (.split Z2 919 1943 (.dead 0 4) .known)))) (.split Z21 1879 215 (.split Z9 1623 343 (.dead 1 2) (.split Z4 1367 855 (.dead 7 9) (.split Z2 855 1879 (.dead 1 4) .known))) (.split Z9 1751 471 (.split Z4 1239 727 (.dead 2 3) (.split Z2 727 1751 (.dead 14 16) .known)) (.split Z4 1495 983 (.split Z2 471 1495 (.dead 3 4) .known) (.split Z2 983 2007 .known .known)))))))))
set_option maxRecDepth 100000 in
lemma covered:SupportProof.check Z16 chosen 2007 0 splitPlan=true:=verify
lemma supplied (v:Nat) (ok:v ∈ chosen):Sym.OrbitRF OrbitEight.perm 33806219231 v 11 v:=by
 simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at ok
 rcases ok with rfl|rfl|rfl|rfl|rfl|rfl
 · exact Sym.ordinaryOrbit _ t2
 · exact Sym.ordinaryOrbit _ t11
 · exact Sym.ordinaryOrbit _ t16
 · exact Sym.ordinaryOrbit _ t17
 · exact Sym.ordinaryOrbit _ t20
 · exact t39
lemma global5:BankLB1 33806219231 2007 11:=
 Sym.closeOrbit OrbitEight.swaps (by decide +kernel) (Sym.partOrbit supplied splitPlan covered)
end Minor4063
lemma top4063:RF1 Z0 4063 13 4063:=
 cutBank Minor4063.global5 (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma short5_0:BankLB1 5591061 1289 7:=reuseBank41
set_option maxRecDepth 100000 in
lemma short5_1:BankLB1 5592405 1291 8:=bankCert mask0 32 32 [(5591061,8)] (by decide +kernel) (ball_cons (moveBank (m:=5591061) (n:=5591061) (a:=1291) (b:=1289) (k:=7) [] (by decide +kernel) short5_0) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_2:BankLB1 6125015 1419 9:=bankCert mask1 32 32 [(5592405,9)] (by decide +kernel) (ball_cons (moveBank (m:=5592405) (n:=5592405) (a:=1419) (b:=1291) (k:=8) [] (by decide +kernel) short5_1) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_3:BankLB1 8255455 1931 10:=bankCert mask10 32 32 [(6125015,10)] (by decide +kernel) (ball_cons (moveBank (m:=6125015) (n:=6125015) (a:=1931) (b:=1419) (k:=9) [] (by decide +kernel) short5_2) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_4:BankLB1 20485 257 3:=bankCert 15 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma short5_5:BankLB1 Z10 403 8:=bankCert mask0 32 36 [(20485,4)] (by decide +kernel) (ball_cons (moveBank (m:=20485) (n:=20485) (a:=403) (b:=257) (k:=3) [] (by decide +kernel) short5_4) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_6:BankLB1 119304647 411 9:=bankCert mask7 32 32 [(Z10,9)] (by decide +kernel) (ball_cons (moveBank (m:=Z10) (n:=Z10) (a:=411) (b:=403) (k:=8) [] (by decide +kernel) short5_5) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_7:BankLB1 255652815 923 10:=bankCert mask10 32 32 [(119304647,10)] (by decide +kernel) (ball_cons (moveBank (m:=119304647) (n:=119304647) (a:=923) (b:=411) (k:=9) [] (by decide +kernel) short5_6) ball_nil)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma short5_9:BankLB1 Z22 1171 8:=moveBank [(12,30),(13,31),(16,34)] (by decide +kernel) Minor4063.t19
set_option maxRecDepth 100000 in
lemma short5_10:BankLB1 Z29 1179 9:=bankCert 0xffffffffffffff 32 32 [(Z22,9)] (by decide +kernel) (ball_cons (moveBank (m:=Z22) (n:=Z22) (a:=1179) (b:=1171) (k:=8) [] (by decide +kernel) short5_9) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_11:BankLB1 Z24 1691 10:=bankCert mask11 32 32 [(Z29,10)] (by decide +kernel) (ball_cons (moveBank (m:=Z29) (n:=Z29) (a:=1691) (b:=1179) (k:=9) [] (by decide +kernel) short5_10) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_12:BankLB1 357912597 1305 8:=bankCert 0xffffffff 32 32 [(5591061,8)] (by decide +kernel) (ball_cons (moveBank (m:=5591061) (n:=5591061) (a:=1305) (b:=1289) (k:=7) [] (by decide +kernel) short5_0) ball_nil)
set_option maxRecDepth 100000 in
lemma short5_13:BankLB1 Z25 1433 9:=bankCert mask9 32 32 [(357912597,9)] (by decide +kernel) (ball_cons (moveBank (m:=357912597) (n:=357912597) (a:=1433) (b:=1305) (k:=8) [] (by decide +kernel) short5_12) ball_nil)
lemma short5_15:BankLB1 Z11 1299 8:=moveBank [(24,18),(26,20),(28,22)] (by decide +kernel) short5_1
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
set_option maxRecDepth 100000 in
lemma short5_16:BankLB1 486659933 1811 9:=bankCert mask9 32 32 [(Z11,9)] (by decide +kernel) (ball_cons (moveBank (m:=Z11) (n:=Z11) (a:=1811) (b:=1299) (k:=8) [] (by decide +kernel) short5_15) ball_nil)
lemma short5_17:BankLB1 Z19 1816 7:=moveBank [(12,32),(15,8),(16,26),(18,31),(21,7),(20,13),(22,25),(24,34),(27,10)] (by decide +kernel) Minor4063.t13
set_option maxRecDepth 100000 in
lemma short5_18:BankLB1 392000960 1434 8:=bankCert mask1 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma short5_19:BankLB1 Z30 1689 8:=bankCert mask2 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma short5_20:BankLB1 Z1 1947 12:=bankCert mask6 0x820820820820 0x8e39228a1861 [(8255455,11),(255652815,11),(Z24,11),(Z25,10),(486659933,10),(Z19,8),(392000960,9),(Z30,9)] (by decide +kernel) (ball_cons (moveBank (m:=8255455) (n:=8255455) (a:=1947) (b:=1931) (k:=10) [] (by decide +kernel) short5_3) (ball_cons (moveBank (m:=255652815) (n:=255652815) (a:=1947) (b:=923) (k:=10) [] (by decide +kernel) short5_7) (ball_cons (moveBank (m:=Z24) (n:=Z24) (a:=1947) (b:=1691) (k:=10) [] (by decide +kernel) short5_11) (ball_cons (moveBank (m:=Z25) (n:=Z25) (a:=1947) (b:=1433) (k:=9) [] (by decide +kernel) short5_13) (ball_cons (moveBank (m:=486659933) (n:=486659933) (a:=1947) (b:=1811) (k:=9) [] (by decide +kernel) short5_16) (ball_cons (moveBank (m:=Z19) (n:=Z19) (a:=1947) (b:=1816) (k:=7) [] (by decide +kernel) short5_17) (ball_cons (moveBank (m:=392000960) (n:=392000960) (a:=1947) (b:=1434) (k:=8) [] (by decide +kernel) short5_18) (ball_cons (moveBank (m:=Z30) (n:=Z30) (a:=1947) (b:=1689) (k:=8) [] (by decide +kernel) short5_19) ball_nil))))))))
lemma short5_21:BankLB1 Z12 1169 7:=reuseBank42
set_option maxRecDepth 100000 in
lemma short5_22:BankLB1 Z10 405 8:=bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma short5_23:BankLB1 Z11 1301 8:=bankCert mask0 0 0 [] (by decide +kernel) ball_nil
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
set_option maxRecDepth 100000 in
lemma short5_24:BankLB1 Z7 1429 10:=bankCert mask2 133152 137314 [(Z12,8),(Z10,9),(Z11,9)] (by decide +kernel) (ball_cons (moveBank (m:=Z12) (n:=Z12) (a:=1429) (b:=1169) (k:=7) [] (by decide +kernel) short5_21) (ball_cons (moveBank (m:=Z10) (n:=Z10) (a:=1429) (b:=405) (k:=8) [] (by decide +kernel) short5_22) (ball_cons (moveBank (m:=Z11) (n:=Z11) (a:=1429) (b:=1301) (k:=8) [] (by decide +kernel) short5_23) ball_nil)))
set_option maxRecDepth 100000 in
lemma short5_25:BankLB1 392000983 1437 11:=bankCert mask11 32 32 [(Z7,11)] (by decide +kernel) (ball_cons (moveBank (m:=Z7) (n:=Z7) (a:=1437) (b:=1429) (k:=10) [] (by decide +kernel) short5_24) ball_nil)
lemma short5_26:BankLB1 Z12 1170 7:=reuseBank43
set_option maxRecDepth 100000 in
lemma short5_27:BankLB1 6030807 1418 8:=bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma short5_28:BankLB1 4981971 1162 6:=bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma short5_29:BankLB1 323747859 1176 6:=restrictPool reuseBank35 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma short5_30:BankLB1 391906775 1434 10:=bankCert mask2 8521760 9320546 [(Z12,8),(6030807,9),(4981971,7),(323747859,7)] (by decide +kernel) (ball_cons (moveBank (m:=Z12) (n:=Z12) (a:=1434) (b:=1170) (k:=7) [] (by decide +kernel) short5_26) (ball_cons (moveBank (m:=6030807) (n:=6030807) (a:=1434) (b:=1418) (k:=8) [] (by decide +kernel) short5_27) (ball_cons (moveBank (m:=4981971) (n:=4981971) (a:=1434) (b:=1162) (k:=6) [] (by decide +kernel) short5_28) (ball_cons (moveBank (m:=323747859) (n:=323747859) (a:=1434) (b:=1176) (k:=6) [] (by decide +kernel) short5_29) ball_nil))))
set_option maxRecDepth 100000 in
lemma short5_31:BankLB1 392000983 1438 11:=bankCert mask11 32 32 [(391906775,11)] (by decide +kernel) (ball_cons (moveBank (m:=391906775) (n:=391906775) (a:=1438) (b:=1434) (k:=10) [] (by decide +kernel) short5_30) ball_nil)
lemma sub5r1947:RF1 Z1 1947 12 1947:=rootFree1_of_subRefute1From (inpA1 1947) short5_20
lemma sub5r1949:RF1 Z1 1949 12 1949:=cutBank short5_25 (by decide +kernel)
lemma sub5r1950:RF1 Z1 1950 12 1950:=cutBank short5_31 (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
def maskedSet611 (m:Nat) (s:Ct):Ct:=
 (s.image (· &&& m)).filter (fun w => w ≠ 0 ∧ w ≠ m)
def flatCount611 (m:Nat) (s:Ct):Nat:=
 (s.filter (fun w => isFlatOn m w=true)).card
def flatFlag611 (m w:Nat):Nat:=if isFlatOn m w then 1 else 0
lemma maskedSetUnion611 (m:Nat) (a b:Ct) :
   maskedSet611 m (a ∪ b) = maskedSet611 m a ∪ maskedSet611 m b:=by
 simp [maskedSet611,Finset.image_union,Finset.filter_union]
lemma maskedInsert611 (m v:Nat) (s:Ct) :
   maskedSet611 m (insert v s) = if isFlatOn m v then maskedSet611 m s else insert (v &&& m) (maskedSet611 m s):=by
 by_cases h:v &&& m=0 ∨ v &&& m = m
 · rcases h with h|h <;> simp [maskedSet611,AT,isFlatOn,h]
 · push Not at h
   simp [maskedSet611,AT,isFlatOn,h]
lemma maskedSub611 {m w:Nat} {s:Ct} (hw:w ∈ s) (hn:isFlatOn m w=false) :
   (w &&& m) ∈ maskedSet611 m s:=by
 simp only [isFlatOn,decide_eq_false_iff_not] at hn
 push Not at hn
 exact Ba.mpr ⟨Finset.mem_image.mpr ⟨w,hw,rfl⟩,hn⟩
lemma flatInsertLe611 (m w:Nat) (s:Ct) :
   flatCount611 m (insert w s) ≤ flatCount611 m s+flatFlag611 m w:=by
 unfold flatCount611 flatFlag611
 rw [AT]
 cases h:isFlatOn m w <;> simp [h,AL]
lemma flatInsertEq611 (m w:Nat) {s:Ct} (neww:w ∉ s) :
   flatCount611 m (insert w s) = flatCount611 m s+flatFlag611 m w:=by
 unfold flatCount611 flatFlag611
 rw [AT]
 cases h:isFlatOn m w <;> simp [h,neww]
def prepStep611 (M m:Nat) (s s':Ct) (isU:Bool) (z:Nat):Prop:=
 (maskedSet611 m s = maskedSet611 m s' ∧ flatCount611 m s ≤ flatCount611 m s'+1) ∨
 (liveStep (bopM m) (uopM m) (maskedSet611 m s) isU (z &&& m) (maskedSet611 m s') ∧ flatCount611 m s ≤ flatCount611 m s') ∨
 (maskedSet611 m s' ⊆ maskedSet611 m s ∧ flatCount611 m s ≤ flatCount611 m s')
lemma combine611 {M m a b z:Nat} (hz:z ∈ bopM M a b) :
 z &&& m = (a &&& m) &&& (b &&& m) ∨ z &&& m = (a &&& m) ||| (b &&& m):=by
 rcases Bc.mp (Ba.mp hz).1 with v | v
 · exact Or.inl (v ▸ restrict_and m a b)
 · have he:=Bf.mp v
   exact Or.inr (he ▸ restrict_or m a b)
lemma neutral611 {M m a b z:Nat} (hz:z ∈ bopM M a b) (fa:isFlatOn m a=true)
   (fz:isFlatOn m z=false):z &&& m = b &&& m:=by
 have hzn:z &&& m ≠ 0 ∧ z &&& m ≠ m:=by simpa [isFlatOn,not_or] using fz
 have sub:(b &&& m) &&& m = b &&& m:=by rw [BN,BP]
 rcases (isFlatOn_iff _ _).mp fa with h|h <;> rcases combine611 (m:=m) hz with op|op
 · simp [h] at op; exact (hzn.1 op).elim
 · simpa [h] using op
 · simpa [h,BO m (b &&& m),sub] using op
 · rw [h,BZ m (b &&& m),lor_M_of_sub sub] at op; exact (hzn.2 op).elim
lemma bstep611 {M m a b z:Nat} {Af:Ct}
   (hz:z ∈ bopM M a b) (fresh:z ∉ Af) :
   prepStep611 M m (insert a (insert b Af)) (insert z Af) false z:=by
 let pres:=maskedSet611 m (insert a (insert b Af))
 have hc:=flatInsertLe611 m a (insert b Af)
 have hd:=flatInsertLe611 m b Af
 have he:=flatInsertEq611 m z fresh
 unfold prepStep611
 by_cases fa:isFlatOn m a=true <;> by_cases fb:isFlatOn m b=true <;> by_cases fz:isFlatOn m z=true
 · left; refine ⟨by simp [maskedInsert611,fa,fb,fz],?_⟩
   simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · have h:=neutral611 hz fa (AE.mpr fz)
   have zflat:isFlatOn m z=true:=(isFlatOn_iff _ _).mpr (h ▸ (isFlatOn_iff _ _).mp fb)
   exact (fz zflat).elim
 · right; right; refine ⟨by simp [maskedInsert611,fa,fb,fz],?_⟩
   simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · left; refine ⟨by simp [maskedInsert611,fa,fb,fz,neutral611 hz fa (AE.mpr fz)],?_⟩
   simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · right; right; refine ⟨by simp [maskedInsert611,fa,fb,fz],?_⟩
   simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · left
   have h:=neutral611 (bopM_comm M a b ▸ hz) fb (AE.mpr fz)
   refine ⟨by simp [maskedInsert611,fa,fb,fz,h],?_⟩
   simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · right; right
   refine ⟨?_,?_⟩
   · simp only [maskedInsert611,fa,fb,fz,↓reduceIte]; exact (Bm _ _).trans (Bm _ _)
   · simp [flatFlag611,fa,fb,fz] at hc hd he; omega
 · have nonzero:z &&& m ≠ 0 ∧ z &&& m ≠ m:=by simpa [isFlatOn,not_or] using fz
   have hcost:flatCount611 m (insert a (insert b Af)) ≤ flatCount611 m (insert z Af):=by
     simp [flatFlag611,fa,fb,fz] at hc hd he; omega
   by_cases old:z &&& m ∈ pres
   · right; right; refine ⟨?_,hcost⟩
     rw [maskedInsert611,if_neg fz]
     refine AX old ?_
     rw [maskedInsert611,if_neg fa,maskedInsert611,if_neg fb]
     exact (Bm _ _).trans (Bm _ _)
   · have different:a &&& m ≠ b &&& m:=by
       intro hab
       have heq:z &&& m = a &&& m:=by rcases combine611 (m:=m) hz with h|h <;> simpa [←hab] using h
       apply old; rw [heq]; exact maskedSub611 (by simp) (AE.mpr fa)
     right; left; refine ⟨?_,hcost⟩
     refine ⟨{a &&& m,b &&& m},maskedSet611 m Af,⟨a &&& m,b &&& m,different,rfl,?_⟩,old,?_,?_⟩
     · apply Ba.mpr; refine ⟨?_,nonzero⟩
       rcases combine611 (m:=m) hz with v|v
       · exact Bc.mpr (Or.inl v)
       · exact Bc.mpr (Or.inr (Bf.mpr v))
     · ext x; simp [maskedInsert611,fa,fb,or_assoc]
     · simp [maskedInsert611,fz]
lemma projectStep611 {M m z:Nat} (sub:m &&& M = m) {s s':Ct} {un:Bool}
   (h:liveStep (bopM M) (uopM M) s un z s'):prepStep611 M m s s' un z:=by
 obtain ⟨A,Af,ok,fresh,src,rfl⟩:=h
 have zr:z ∉ Af:=fun hz => fresh (src ▸ Bj _ hz)
 cases un
 · obtain ⟨a,b,_,rfl,hz⟩:=ok
   have hs:s = insert a (insert b Af):=by rw [src]; ext; simp [or_assoc]
   rw [hs]; exact bstep611 hz zr
 · obtain ⟨a,rfl,hz⟩:=ok
   have hs:s = insert a Af:=by rw [src]; simp
   rw [hs]
   have hzeq:z = M ^^^ a:=Bf.mp (Ba.mp hz).1
   have proj:z &&& m = m ^^^ (a &&& m):=by rw [hzeq,restrict_xor sub]
   have fe:isFlatOn m z = isFlatOn m a:=by
     rw [Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,proj]
     constructor
     · rintro (h|h)
       · right; have:=congrArg (m ^^^ ·) h; simpa [← Cl] using this
       · left; have:=congrArg (m ^^^ ·) h; simpa [← Cl] using this
     · rintro (h|h)
       · right; simp [h]
       · left; simp [h]
   have hc:=flatInsertLe611 m a Af
   have hd:=flatInsertEq611 m z zr
   have hcost:flatCount611 m (insert a Af) ≤ flatCount611 m (insert z Af):=by
     have hf:flatFlag611 m z = flatFlag611 m a:=by simp [flatFlag611,fe]
     omega
   unfold prepStep611
   by_cases fa:isFlatOn m a=true
   · left; exact ⟨by simp [maskedInsert611,fe,fa],by omega⟩
   · by_cases old:z &&& m ∈ maskedSet611 m (insert a Af)
     · right; right; refine ⟨?_,hcost⟩
       rw [maskedInsert611,fe,if_neg fa]
       exact AX old (by rw [maskedInsert611,if_neg fa]; exact Bm _ _)
     · right; left; refine ⟨?_,hcost⟩
       refine ⟨{a &&& m},maskedSet611 m Af,⟨a &&& m,rfl,?_⟩,old,?_,?_⟩
       · apply Ba.mpr
         have nf:¬ (z &&& m=0 ∨ z &&& m = m):=fun h => fa (fe ▸ (isFlatOn_iff _ _).mpr h)
         exact ⟨Bf.mpr proj,not_or.mp nf⟩
       · simp [maskedInsert611,fa]
       · simp [maskedInsert611,fe,fa]
lemma tightProject611 {M m t:Nat} (sub:m &&& M = m) (t0:t &&& m ≠ 0) (t1:t &&& m ≠ m)
   {nu:Nat} {zs:Cr} {s:Ct} (h:liveTrace (bopM M) (uopM M) t nu zs s) :
   (∃ q,q+flatCount611 m s < zs.length ∧
     build (bopM m) (uopM m) (t &&& m) q nu (maskedSet611 m s)) ∨
   (∃ bs:Cr,bs.length+flatCount611 m s ≤ zs.length ∧
     liveTrace (bopM m) (uopM m) (t &&& m) nu bs (maskedSet611 m s)):=by
 induction zs generalizing nu s with
 | nil =>
   change s = {t} at h; subst s
   right; refine ⟨[],?_,?_⟩
   · simp [flatCount611,isFlatOn,t0,t1]
   · change maskedSet611 m {t} = {t &&& m}
     simp [maskedSet611,t0,t1]
 | cons z zs ih =>
   obtain ⟨s',un,step,tail⟩:=h
   obtain ⟨u,hu,tr⟩:∃ u,nu = u+(if un then 1 else 0) ∧ liveTrace (bopM M) (uopM M) t u zs s':=by
     cases un
     · exact ⟨nu,rfl,tail⟩
     · obtain ⟨u,rfl,tr⟩:=tail; exact ⟨u,rfl,tr⟩
   have smaller:u ≤ nu:=by omega
   have projected:=ih tr
   rcases projectStep611 sub step with ⟨same,cost⟩ | ⟨Aw,cost⟩ | ⟨contains,cost⟩
   · rw [same]
     rcases projected with ⟨q,hq,build⟩ | ⟨bs,hbs,run⟩
     · left; exact ⟨q,by simp; omega,build_mono_u build smaller⟩
     · right; exact ⟨bs,by simp; omega,liveTrace_mono_u run smaller⟩
   · rcases projected with ⟨q,hq,build⟩ | ⟨bs,hbs,run⟩
     · left
       have trivial:reachAv (bopM m) (uopM m) 0 0 (maskedSet611 m s) (maskedSet611 m s):=Finset.Subset.refl _
       have reached:=liveStep_reachAv trivial Aw
       have projectedBuild:=reachAv_build reached build
       refine ⟨1+q,by simp; omega,?_⟩
       simpa [hu,BM] using projectedBuild
     · right; refine ⟨(z &&& m)::bs,by simp; omega,?_⟩
       cases un
       · simp at hu; subst nu; exact ⟨_,false,Aw,run⟩
       · simp at hu; subst nu; exact ⟨_,true,Aw,u,rfl,run⟩
   · left
     obtain ⟨q,hq,build⟩:∃ q,q+flatCount611 m s' ≤ zs.length ∧
         build (bopM m) (uopM m) (t &&& m) q u (maskedSet611 m s'):=by
       rcases projected with ⟨q,hq,hb⟩ | ⟨bs,hbs,run⟩
       · exact ⟨q,by omega,hb⟩
       · exact ⟨bs.length,hbs,liveTrace_to_build run⟩
     exact ⟨q,by simp; omega,build_mono_u (build_subset build contains) smaller⟩
variable {bop:Nat → Nat → Ct} {uop:Nat → Ct} {goal:Nat}
lemma fixedPor611 {nu:Nat} {zs:Cr} {s:Ct}
   (tr:liveTrace bop uop goal nu zs s)
   (minimal:∀ xs,xs.length < zs.length → ∀ a ⊆ s,¬ liveTrace bop uop goal nu xs a) :
   ∃ bs:Cr,bs.length = zs.length ∧ livePor bop uop goal nu 0 bs s:=by
 obtain ⟨bs,hlen,run,lex⟩:=exists_lex_min zs.length (fun bs => liveTrace bop uop goal nu bs s) ⟨zs,rfl,tr⟩
 have normalized:=suffixFixed611 (Finset.Subset.refl s) minimal lex bs [] nu s rfl hlen ⟨rfl,rfl⟩ run
 exact ⟨bs,hlen,by simpa using normalized⟩
lemma tightSlice611 {M m t nu k:Nat} (hm:m &&& M = m) (ht0:t &&& m ≠ 0) (ht1:t &&& m ≠ m)
   {s:Ct} {zs:Cr}
   (cheap:¬ build (bopM m) (uopM m) (t &&& m) (k-1) nu (maskedSet611 m s))
   (full:∀ bs:Cr,bs.length ≤ k → ¬ livePor (bopM m) (uopM m) (t &&& m) nu 0 bs (maskedSet611 m s))
   (len:zs.length ≤ k+flatCount611 m s)
   (tr:liveTrace (bopM M) (uopM M) t nu zs s):False:=by
 rcases tightProject611 hm ht0 ht1 tr with ⟨q,cost,build⟩|⟨bs,cost,run⟩
 · exact cheap (build_mono build (by omega))
 · have minimal:∀ xs:Cr,xs.length < bs.length → ∀ a ⊆ maskedSet611 m s,¬ liveTrace (bopM m) (uopM m) (t &&& m) nu xs a:=by
     intro xs hshort a ha htr
     exact cheap (build_mono (build_subset (liveTrace_to_build htr) ha) (by omega))
   obtain ⟨bs',same,por⟩:=fixedPor611 run minimal
   exact full bs' (by omega) por
lemma exactBankRoot611 {m a k:Nat} (h:RF1 m a k a) {bs:Cr} (le:bs.length ≤ k)
   (nonflat:∀ r ∈ inpA1 a,r &&& m ≠ 0 ∧ r &&& m ≠ m) :
   ¬ livePor (bopM m) (uopM m) (TARGET_FULL &&& m) 1 0 bs (avMA1 m (inpA1 a)):=by
 refine h bs _ le (Finset.Subset.refl _) ?_
 intro r hr
 exact Ba.mpr ⟨BJ.mpr (BH.mpr ⟨r,hr,rfl⟩),nonflat r hr⟩
lemma exactCut611 {M m a b k h:Nat}
   (sub:m &&& M = m) (h0:TARGET_FULL &&& m ≠ 0) (h1:TARGET_FULL &&& m ≠ m)
   (eqBank:maskedSet611 m (avMA1 M (inpA1 a)) = avMA1 m (inpA1 b))
   (nonflat:∀ r ∈ inpA1 b,r &&& m ≠ 0 ∧ r &&& m ≠ m)
   (loss:k ≤ h+flatCount611 m (avMA1 M (inpA1 a)))
   (cheap:BankLB1 m b (h-1)) (full:RF1 m b h b):RF1 M a k a:=by
 intro zs S len available required trace
 have eq:S = avMA1 M (inpA1 a):=by
   apply Finset.Subset.antisymm available
   intro w hw
   obtain ⟨⟨v,hv,rfl⟩,_⟩:=(by simpa only [avMA1,Ba,BJ,BH] using hw:(∃ v ∈ inpA1 a,v &&& M = w) ∧ (w ≠ 0 ∧ w ≠ M))
   exact required v hv
 subst S
 have gt:TARGET_FULL &&& M &&& m = TARGET_FULL &&& m:=by
   rw [BN,BO M m,sub]
 apply tightSlice611 sub (gt ▸ h0) (gt ▸ h1) (k:=h) (s:=avMA1 M (inpA1 a)) (zs:=zs)
 · rw [gt,eqBank]; exact cheap
 · rw [gt,eqBank]; intro bs hlen; exact exactBankRoot611 full hlen nonflat
 · omega
 · exact livePor_to_trace trace
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Q1983_1935
abbrev f:=reject1C Z1 mask6 0x20820820820
abbrev b:=kidsLB Z1 mask6 0x20820820820
abbrev u:=kidsLU Z1 mask6 0x20820820820
def w0:W:=copiedW 31 mask0 0x3003003003003003003003003003003003003 0x40040000 0
def w1:W:=copiedW 1984 0xffffffffffff000000000 0x4004004004004004004004004004004004004 64 0
def w2:W:=copiedW 126976 0xffffff000000000000000000000 0x38038038038038038038038038038038038038 16777216 0
def w3:W:=copiedW 8126464 0xfff000000000000000000000000000 0x3c03c03c03c03c03c03c03c03c03c03c03c03c0 68719476737 0
def w4:W:=copiedW 34087042 0xfff000000000000000000000000fff000 0x94094094094094094094094094094094094094 0x40000001 0
def w5:W:=copiedW 68174084 0xfff000000fff000000000000 0x901901901901901901901901901901901901901 16781312 0
def w6:W:=copiedW 0x8208208 0xfff000000fff000000fff000000fff000000 0x200200200200200200200200200200200200200 68719476801 0
def w7:W:=copiedW 272696336 0xfff000000fff000000fff000000000000000000 0x22022022022022022022022022022022022022 68719476736 0
def s0:St:=⟨0,Z31,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
def w8:W:=copiedW 127007 0xffffff000000000000fffffffff 0x3b03b03b03b03b03b03b03b03b03b03b03b03b 0 0
def s1:St:=⟨127007,Z38,[w8,w2,w1,w3,w4,w5,w6,w7]⟩
def w9:W:=copiedW 34087071 0xfff000000000000000000000fffffffff 0x97097097097097097097097097097097097097 0x40000000 0
def s2:St:=⟨34087071,Z31,[w9,w1,w2,w3,w5,w6,w7]⟩
def w10:W:=copiedW 75251972 0xfff000fff000000fff000000000000 0xbc1bc1bc1bc1bc1bc1bc1bc1bc1bc1bc1bc1bc1 0 0
def s3:St:=⟨75251972,Z31,[w10,w9,w1,w2,w6,w7]⟩
def w11:W:=copiedW 0x820821f 0xfff000000fff000000fff000000fffffffff 0x203203203203203203203203203203203203203 0 0
def s4:St:=⟨136348191,Z31,[w11,w1,w2,w3,w4,w5,w7]⟩
def w12:W:=copiedW 128960 0xffffffffffffffffff000000000 0x3c03c03c03c03c03c03c03c03c03c03c03c03c 0 0
def s5:St:=⟨128960,Z38,[w12,w2,w0,w3,w4,w5,w6,w7]⟩
def w13:W:=copiedW 0x82087c8 0xfff000000fff000fffffffffffffff000000 0x204204204204204204204204204204204204204 64 0
def s6:St:=⟨136349640,Z31,[w13,w0,w2,w3,w4,w5,w7]⟩
def w14:W:=copiedW 272697296 0xfff000000fff000000ffffffffffff000000000 0x26026026026026026026026026026026026026 0 0
def s7:St:=⟨272697296,Z31,[w14,w0,w2,w3,w4,w5,w6]⟩
def w15:W:=copiedW 8253440 0xfffffffff000000000000000000000 0x3f83f83f83f83f83f83f83f83f83f83f83f83f8 0 0
def s8:St:=⟨8253440,Z38,[w15,w2,w0,w1,w4,w5,w6,w7]⟩
def w16:W:=copiedW 34205826 0xfff000ffffff000000000000000fff000 0xbc0bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0bc 0 0
def s9:St:=⟨34205826,Z38,[w16,w2,w0,w1,w3,w5,w6,w7]⟩
def w17:W:=copiedW 272757776 0xfff000000ffffffffffff000000000000000000 0x3a03a03a03a03a03a03a03a03a03a03a03a03a 0 0
def s10:St:=⟨272757776,Z38,[w17,w2,w0,w1,w3,w4,w5,w6]⟩
def s11:St:=⟨75251972,Z31,[w10,w0,w1,w2,w4,w6,w7]⟩
def w18:W:=copiedW 528222175 0xffffffffffff000000fffffffffffffffffffff 0xfc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7 0 16777216
def s12:St:=⟨528222175,Z38,[w18,w0,w1,w3,w4,w5,w6,w7]⟩
def l0:Cv:=b 10 s1
def l1:Cv:=u 10 s1
set_option maxRecDepth 100000 in
lemma h14:l0.all (f 10 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h15:l1.all (f 10 0)=true:=verify
lemma h16:f 11 1 s1=true:=fromKids (k:=8) (nu:=1) s1 l0 l1 (by decide +kernel) rfl rfl h14 h15
def l17:Cv:=b 10 s2
def l18:Cv:=u 10 s2
def l19:Cv:=l17.take 4
def l20:Cv:=l17.drop 4
set_option maxRecDepth 100000 in
lemma h25:l19.all (f 10 1)=true:=verify
def l26:Cv:=l20.take 1
def l27:Cv:=l20.drop 1
set_option maxRecDepth 100000 in
lemma h28:l26.all (f 10 1)=true:=verify
def l29:Cv:=b 9 s3
def l30:Cv:=u 9 s3
set_option maxRecDepth 100000 in
lemma h35:l29.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h36:l30.all (f 9 0)=true:=verify
lemma h37:f 10 1 s3=true:=fromKids (k:=7) (nu:=1) s3 l29 l30 (by decide +kernel) rfl rfl h35 h36
lemma h38:l27.all (f 10 1)=true:=singletonGroup (l:=l27) (x:=s3) (by decide +kernel) h37
lemma h39:l20.all (f 10 1)=true:=splitGroup l20 1 h28 h38
lemma h40:l17.all (f 10 1)=true:=splitGroup l17 4 h25 h39
set_option maxRecDepth 100000 in
lemma h41:l18.all (f 10 0)=true:=verify
lemma h42:f 11 1 s2=true:=fromKids (k:=8) (nu:=1) s2 l17 l18 (by decide +kernel) rfl rfl h40 h41
set_option maxRecDepth 100000 in
lemma h43:f 11 1 s4=true:=verify
def l44:Cv:=b 10 s5
def l45:Cv:=u 10 s5
set_option maxRecDepth 100000 in
lemma h58:l44.all (f 10 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h59:l45.all (f 10 0)=true:=verify
lemma h60:f 11 1 s5=true:=fromKids (k:=8) (nu:=1) s5 l44 l45 (by decide +kernel) rfl rfl h58 h59
set_option maxRecDepth 100000 in
lemma h61:f 11 1 s6=true:=verify
set_option maxRecDepth 100000 in
lemma h62:f 11 1 s7=true:=verify
set_option maxRecDepth 100000 in
lemma h63:f 11 1 s8=true:=verify
def l64:Cv:=b 10 s9
def l65:Cv:=u 10 s9
set_option maxRecDepth 100000 in
lemma h78:l64.all (f 10 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h79:l65.all (f 10 0)=true:=verify
lemma h80:f 11 1 s9=true:=fromKids (k:=8) (nu:=1) s9 l64 l65 (by decide +kernel) rfl rfl h78 h79
set_option maxRecDepth 100000 in
lemma h81:f 11 1 s10=true:=verify
def l82:Cv:=b 10 s11
def l83:Cv:=u 10 s11
def l84:Cv:=l82.take 3
def l85:Cv:=l82.drop 3
set_option maxRecDepth 100000 in
lemma h94:l84.all (f 10 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h99:l85.all (f 10 1)=true:=verify
lemma h100:l82.all (f 10 1)=true:=splitGroup l82 3 h94 h99
set_option maxRecDepth 100000 in
lemma h101:l83.all (f 10 0)=true:=verify
lemma h102:f 11 1 s11=true:=fromKids (k:=8) (nu:=1) s11 l82 l83 (by decide +kernel) rfl rfl h100 h101
set_option maxRecDepth 100000 in
lemma h103:f 11 0 s12=true:=verify
def binChildren:Cv:=[s1,s2,s4,s5,s6,s7,s8,s9,s10,s11]
lemma hbinChildren:binChildren.all (f 11 1)=true:=(rejectCons h16 (rejectCons h42 (rejectCons h43 (rejectCons h60 (rejectCons h61 (rejectCons h62 (rejectCons h63 (rejectCons h80 (rejectCons h81 (rejectCons h102 (by rfl)))))))))))
def unChildren:Cv:=[s12]
lemma hunChildren:unChildren.all (f 11 0)=true:=(rejectCons h103 (by rfl))
lemma checked:f 12 1 s0=true:=fromKids (k:=9) (nu:=1) s0 binChildren unChildren (by decide +kernel) (by decide +kernel) (by decide +kernel) hbinChildren hunChildren
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootStep (deps:∀ j ∈ ([(Z11,9),(Z25,10),(Z24,11),(528349120,11),(Z32,9),(494262080,9),(Z10,9)]:Cp),BankLB1 j.1 1935 (j.2-1)):RF1 Z1 1935 12 1935:=by
 apply certifyRoots mask6 0x20820820820 0x238e38618a3 [(Z11,9),(Z25,10),(Z24,11),(528349120,11),(Z32,9),(494262080,9),(Z10,9)] [s0]
 · exact checkNodeA_mk (by decide +kernel)
 · decide +kernel
 · exact oneTrue checked
 · exact deps
end PEqualNP.Outside.V_meta_124611__k14_aux.Q1983_1935
namespace PEqualNP.Outside.V_meta_124611__k14_aux.T1983_1813
abbrev f:=reject1C Z14 mask1 32
abbrev b:=kidsLB Z14 mask1 32
abbrev u:=kidsLU Z14 mask1 32
def w0:W:=copiedW 29 262143 0xc06030180c0603 0 0
def w1:W:=copiedW 118784 0xffffc0000 0x30180c06030180c 0 0
def w2:W:=copiedW 486539264 0x7fffe00000000000 0x6030180c06030180 1 0
def w3:W:=copiedW 68173828 0x7fc0000 0x486432190c864321 0 0
def w4:W:=copiedW 0x8208008 0x3fe00ff803fe00 0x1008040201008040 1 0
def w5:W:=copiedW 272695312 0x7fc01ff000000000 0x28140a05028140a 0 0
def s0:St:=⟨0,32,[w0,w1,w2,w3,w4,w5]⟩
def w6:W:=copiedW 118813 mask0 0x3c1e0f0783c1e0f 0 0
def s1:St:=⟨118813,32,[w6,w0,w2,w3,w4,w5]⟩
def s2:St:=⟨118813,32,[w6,w1,w2,w3,w4,w5]⟩
def s3:St:=⟨118813,32,[w6,w0,w1,w2,w3,w4,w5]⟩
def w7:W:=copiedW 486539293 0x7fffe0000003ffff 0x60f0783c1e0f0783 0 0
def s4:St:=⟨486539293,32,[w7,w0,w1,w3,w4,w5]⟩
def w8:W:=copiedW 4 0 0x40201008040201 0 0
def s5:St:=⟨4,32,[w8,w0,w3,w1,w2,w4,w5]⟩
def w9:W:=copiedW 68173853 0x7ffffff 0x48e472391c8e4723 0 0
def s6:St:=⟨68173853,32,[w9,w3,w1,w2,w4,w5]⟩
def s7:St:=⟨68173853,32,[w9,w0,w3,w1,w2,w4,w5]⟩
def w10:W:=copiedW 0x820801d 0x3fe00ff803ffff 0x10c86432190c8643 0 0
def s8:St:=⟨136347677,32,[w10,w0,w1,w2,w3,w5]⟩
def w11:W:=copiedW 16 0 0x80402010080402 0 0
def s9:St:=⟨16,32,[w11,w0,w5,w1,w2,w3,w4]⟩
def w12:W:=copiedW 272695325 0x7fc01ff00003ffff 0x2c160b0582c160b 0 0
def s10:St:=⟨272695325,32,[w12,w0,w5,w1,w2,w3,w4]⟩
def w13:W:=copiedW 486658048 0x7fffe00ffffc0000 0x633198cc6633198c 0 0
def s11:St:=⟨486658048,32,[w13,w1,w0,w3,w4,w5]⟩
def w14:W:=copiedW 16384 0x7fc0000 0 0 0
def s12:St:=⟨16384,32,[w14,w1,w3,w0,w2,w4,w5]⟩
def w15:W:=copiedW 68276228 0xffffc0000 0x4b65b2d96cb65b2d 0 0
def s13:St:=⟨68276228,32,[w15,w1,w3,w0,w2,w4,w5]⟩
def w16:W:=copiedW 65536 0 0x201008040201008 0 0
def s14:St:=⟨65536,32,[w16,w1,w5,w0,w2,w3,w4]⟩
def w17:W:=copiedW 272748560 0x7fc01ffffffc0000 0x381c0e070381c0e 0 0
def s15:St:=⟨272748560,32,[w17,w1,w0,w2,w3,w4]⟩
def s16:St:=⟨272748560,32,[w17,w1,w5,w0,w2,w3,w4]⟩
def w18:W:=copiedW 487604228 0x7fffe00007fc0000 0x68743a1d0e8743a1 0 0
def s17:St:=⟨487604228,32,[w18,w0,w1,w4,w5]⟩
def s18:St:=⟨487604228,32,[w18,w3,w0,w1,w4,w5]⟩
def w19:W:=copiedW 490799120 0x7ffffff000000000 0x62b158ac562b158a 0 0
def s19:St:=⟨490799120,32,[w19,w5,w0,w1,w3,w4]⟩
def w20:W:=copiedW 0xc30c00c 0x3fe00ffffffe00 0x586c361b0d86c361 0 0
def s20:St:=⟨204521484,32,[w20,w3,w0,w1,w2,w5]⟩
def w21:W:=copiedW 340869140 0x7fc01ff007fc0000 0x4ae572b95cae572b 0 0
def s21:St:=⟨340869140,32,[w21,w3,w0,w1,w2,w4]⟩
def s22:St:=⟨340869140,32,[w21,w5,w0,w1,w2,w4]⟩
def s23:St:=⟨340869140,32,[w21,w3,w5,w0,w1,w2,w4]⟩
def w22:W:=copiedW 409042968 0x7ffffffff803fe00 0x128944a25128944a 0 0
def s24:St:=⟨409042968,32,[w22,w5,w0,w1,w2,w3]⟩
def w23:W:=copiedW Z19 0x7ffffffffffc0000 0x7f3f9fcfe7f3f9fc 0 0
def s25:St:=⟨Z19,32,[w23,w1,w2,w3,w4,w5]⟩
def s26:St:=⟨Z19,32,[w23,w0,w1,w2,w3,w4,w5]⟩
def w24:W:=copiedW 494141469 0x7ffffff00003ffff 0x7cfe7f3f9fcfe7f3 0 0
def s27:St:=⟨494141469,32,[w24,w0,w2,w3,w4,w5]⟩
def s28:St:=⟨494141469,32,[w24,w1,w0,w2,w3,w4,w5]⟩
def w25:W:=copiedW Z26 0x7ffffffff803ffff 0x379bcde6f379bcde 0 0
def s29:St:=⟨Z26,32,[w25,w0,w1,w2,w4,w5]⟩
def s30:St:=⟨Z26,32,[w25,w3,w0,w1,w2,w4,w5]⟩
def w26:W:=copiedW 0xd34d00d 0x3fe00fffffffff 0x7d7ebf5fafd7ebf5 0 0
def s31:St:=⟨221564941,32,[w26,w0,w1,w2,w3,w4]⟩
def s32:St:=⟨221564941,32,[w26,w5,w0,w1,w2,w3,w4]⟩
def l0:Cv:=b 8 s1
def l1:Cv:=u 8 s1
set_option maxRecDepth 100000 in
lemma h14:l0.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h15:l1.all (f 8 0)=true:=verify
lemma h16:f 9 1 s1=true:=fromKids (k:=6) (nu:=1) s1 l0 l1 (by decide +kernel) rfl rfl h14 h15
def l17:Cv:=b 8 s2
def l18:Cv:=u 8 s2
set_option maxRecDepth 100000 in
lemma h23:l17.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h24:l18.all (f 8 0)=true:=verify
lemma h25:f 9 1 s2=true:=fromKids (k:=6) (nu:=1) s2 l17 l18 (by decide +kernel) rfl rfl h23 h24
def l26:Cv:=b 8 s3
def l27:Cv:=u 8 s3
set_option maxRecDepth 100000 in
lemma h40:l26.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h41:l27.all (f 8 0)=true:=verify
lemma h42:f 9 1 s3=true:=fromKids (k:=6) (nu:=1) s3 l26 l27 (by decide +kernel) rfl rfl h40 h41
set_option maxRecDepth 100000 in
lemma h43:f 9 1 s4=true:=verify
set_option maxRecDepth 100000 in
lemma h44:f 9 1 s5=true:=verify
def l45:Cv:=b 8 s6
def l46:Cv:=u 8 s6
set_option maxRecDepth 100000 in
lemma h59:l45.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h60:l46.all (f 8 0)=true:=verify
lemma h61:f 9 1 s6=true:=fromKids (k:=6) (nu:=1) s6 l45 l46 (by decide +kernel) rfl rfl h59 h60
def l62:Cv:=b 8 s7
def l63:Cv:=u 8 s7
set_option maxRecDepth 100000 in
lemma h68:l62.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h69:l63.all (f 8 0)=true:=verify
lemma h70:f 9 1 s7=true:=fromKids (k:=6) (nu:=1) s7 l62 l63 (by decide +kernel) rfl rfl h68 h69
def l71:Cv:=b 8 s8
def l72:Cv:=u 8 s8
set_option maxRecDepth 100000 in
lemma h85:l71.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h86:l72.all (f 8 0)=true:=verify
lemma h87:f 9 1 s8=true:=fromKids (k:=6) (nu:=1) s8 l71 l72 (by decide +kernel) rfl rfl h85 h86
def l88:Cv:=b 8 s9
def l89:Cv:=u 8 s9
set_option maxRecDepth 100000 in
lemma h102:l88.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h103:l89.all (f 8 0)=true:=verify
lemma h104:f 9 1 s9=true:=fromKids (k:=6) (nu:=1) s9 l88 l89 (by decide +kernel) rfl rfl h102 h103
set_option maxRecDepth 100000 in
lemma h105:f 9 1 s10=true:=verify
set_option maxRecDepth 100000 in
lemma h106:f 9 1 s11=true:=verify
set_option maxRecDepth 100000 in
lemma h107:f 9 1 s12=true:=verify
def l108:Cv:=b 8 s13
def l109:Cv:=u 8 s13
set_option maxRecDepth 100000 in
lemma h110:l108.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h111:l109.all (f 8 0)=true:=verify
lemma h112:f 9 1 s13=true:=fromKids (k:=6) (nu:=1) s13 l108 l109 (by decide +kernel) rfl rfl h110 h111
set_option maxRecDepth 100000 in
lemma h113:f 9 1 s14=true:=verify
set_option maxRecDepth 100000 in
lemma h114:f 9 1 s15=true:=verify
set_option maxRecDepth 100000 in
lemma h115:f 9 1 s16=true:=verify
def l116:Cv:=b 8 s17
def l117:Cv:=u 8 s17
set_option maxRecDepth 100000 in
lemma h122:l116.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h123:l117.all (f 8 0)=true:=verify
lemma h124:f 9 1 s17=true:=fromKids (k:=6) (nu:=1) s17 l116 l117 (by decide +kernel) rfl rfl h122 h123
set_option maxRecDepth 100000 in
lemma h125:f 9 1 s18=true:=verify
set_option maxRecDepth 100000 in
lemma h126:f 9 1 s19=true:=verify
def l127:Cv:=b 8 s20
def l128:Cv:=u 8 s20
set_option maxRecDepth 100000 in
lemma h133:l127.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h134:l128.all (f 8 0)=true:=verify
lemma h135:f 9 1 s20=true:=fromKids (k:=6) (nu:=1) s20 l127 l128 (by decide +kernel) rfl rfl h133 h134
set_option maxRecDepth 100000 in
lemma h136:f 9 1 s21=true:=verify
set_option maxRecDepth 100000 in
lemma h137:f 9 1 s22=true:=verify
set_option maxRecDepth 100000 in
lemma h138:f 9 1 s23=true:=verify
def l139:Cv:=b 8 s24
def l140:Cv:=u 8 s24
set_option maxRecDepth 100000 in
lemma h145:l139.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h146:l140.all (f 8 0)=true:=verify
lemma h147:f 9 1 s24=true:=fromKids (k:=6) (nu:=1) s24 l139 l140 (by decide +kernel) rfl rfl h145 h146
set_option maxRecDepth 100000 in
lemma h148:f 9 0 s25=true:=verify
set_option maxRecDepth 100000 in
lemma h149:f 9 0 s26=true:=verify
set_option maxRecDepth 100000 in
lemma h150:f 9 0 s27=true:=verify
set_option maxRecDepth 100000 in
lemma h151:f 9 0 s28=true:=verify
set_option maxRecDepth 100000 in
lemma h152:f 9 0 s29=true:=verify
set_option maxRecDepth 100000 in
lemma h153:f 9 0 s30=true:=verify
set_option maxRecDepth 100000 in
lemma h154:f 9 0 s31=true:=verify
set_option maxRecDepth 100000 in
lemma h155:f 9 0 s32=true:=verify
def binChildren:Cv:=[s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24]
lemma hbinChildren:binChildren.all (f 9 1)=true:=(rejectCons h16 (rejectCons h25 (rejectCons h42 (rejectCons h43 (rejectCons h44 (rejectCons h61 (rejectCons h70 (rejectCons h87 (rejectCons h104 (rejectCons h105 (rejectCons h106 (rejectCons h107 (rejectCons h112 (rejectCons h113 (rejectCons h114 (rejectCons h115 (rejectCons h124 (rejectCons h125 (rejectCons h126 (rejectCons h135 (rejectCons h136 (rejectCons h137 (rejectCons h138 (rejectCons h147 (by rfl)))))))))))))))))))))))))
def unChildren:Cv:=[s25,s26,s27,s28,s29,s30,s31,s32]
lemma hunChildren:unChildren.all (f 9 0)=true:=(rejectCons h148 (rejectCons h149 (rejectCons h150 (rejectCons h151 (rejectCons h152 (rejectCons h153 (rejectCons h154 (rejectCons h155 (by rfl)))))))))
lemma checked:f 10 1 s0=true:=fromKids (k:=7) (nu:=1) s0 binChildren unChildren (by decide +kernel) (by decide +kernel) (by decide +kernel) hbinChildren hunChildren
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootStep (deps:∀ j ∈ ([(5591061,8)]:Cp),BankLB1 j.1 1813 (j.2-1)):RF1 Z14 1813 10 1813:=by
 apply certifyRoots mask1 32 34 [(5591061,8)] [s0]
 · exact checkNodeA_mk (by decide +kernel)
 · decide +kernel
 · exact oneTrue checked
 · exact deps
end PEqualNP.Outside.V_meta_124611__k14_aux.T1983_1813
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Moving1983
open MovingBank
set_option maxRecDepth 100000 in
def c1:{b:Bank // Good b}:=⟨⟨352408917,8,[21,86016,67125508,268502032,352321536]⟩,fromBank short5_23 [21,86016,67125508,268502032,352321536] (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c2:{b:Bank // Good b}:=⟨⟨28869,5,[192,8325,16388,28672]⟩,fromPattern ⟨28869,5,[192,8325,16388,28672]⟩ [(0,1),(2,5),(6,8),(7,9),(12,2),(13,3),(14,6)] (care:=878) (val:=322) FourBank.c878_322_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c3:{b:Bank // Good b}:=⟨⟨117440709,5,[5,33554560,67109060,117440512]⟩,fromPattern ⟨117440709,5,[5,33554560,67109060,117440512]⟩ [(0,8),(2,9),(6,1),(7,5),(24,2),(25,6),(26,3)] (care:=878) (val:=322) FourBank.c878_322_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c4:{b:Bank // Good b}:=⟨⟨385877073,5,[33554449,67109952,268436496,385875968]⟩,fromPattern ⟨385877073,5,[33554449,67109952,268436496,385875968]⟩ [(0,8),(4,10),(6,4),(24,1),(25,9),(26,5),(28,3)] (care:=1914) (val:=856) FourBank.c1914_856_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c5:{b:Bank // Good b}:=⟨⟨285295621,6,[5,17412,81920,268502016]⟩,fromPattern ⟨285295621,6,[5,17412,81920,268502016]⟩ [(0,8),(2,9),(10,3),(14,5),(16,6),(24,0),(28,2)] (care:=877) (val:=300) FourBank.c877_300_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c6:{b:Bank // Good b}:=⟨⟨4551,5,[7,130,260,448]⟩,fromPattern ⟨4551,5,[7,130,260,448]⟩ [(0,1),(0,9),(2,5),(6,2),(7,10),(8,6),(12,0)] (care:=1639) (val:=582) FourBank.c1639_582_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c7:{b:Bank // Good b}:=⟨⟨318768339,7,[19,1235,33554562,268436496,318767104]⟩,fromFive ⟨318768339,7,[19,1235,33554562,268436496,318767104]⟩ [(0,12),(1,13),(4,14),(6,4),(7,5),(10,6),(24,16),(25,17),(28,18)] (care:=487536) (val:=405584) FiveBank.c487536_405584_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c8:{b:Bank // Good b}:=⟨⟨318768339,7,[1216,1235,33554562,268436496,318767104]⟩,fromFive ⟨318768339,7,[1216,1235,33554562,268436496,318767104]⟩ [(0,4),(1,6),(0,5),(1,12),(7,14),(10,13),(24,16),(25,18),(28,17)] (care:=487536) (val:=405584) FiveBank.c487536_405584_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c9:{b:Bank // Good b}:=⟨⟨318768339,7,[2,1216,33554562,268436496,318767104]⟩,fromFive ⟨318768339,7,[2,1216,33554562,268436496,318767104]⟩ [(1,17),(4,2),(6,8),(7,9),(24,4),(25,5),(28,6)] (care:=132981) (val:=132449) FiveBank.c132981_132449_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c10:{b:Bank // Good b}:=⟨⟨117469377,6,[192,28672,33562753,67125248,117440512]⟩,fromFive ⟨117469377,6,[192,28672,33562753,67125248,117440512]⟩ [(0,1),(6,16),(7,17),(12,4),(13,5),(14,6),(24,8),(25,9),(26,10)] (care:=198514) (val:=66114) FiveBank.c198514_66114_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c11:{b:Bank // Good b}:=⟨⟨318772433,6,[17,1216,33558656,268436496,318767104]⟩,fromFive ⟨318772433,6,[17,1216,33558656,268436496,318767104]⟩ [(0,16),(4,17),(6,8),(7,10),(7,9),(12,2),(24,4),(25,6),(28,5)] (care:=198516) (val:=66400) FiveBank.c198516_66400_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c12:{b:Bank // Good b}:=⟨⟨385896469,6,[20480,33554453,67125252,268435472,385875968]⟩,fromFive ⟨385896469,6,[20480,33554453,67125252,268435472,385875968]⟩ [(0,4),(2,5),(0,12),(0,16),(14,17),(24,2),(25,6),(26,3),(28,10)] (care:=201852) (val:=132176) FiveBank.c201852_132176_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c13:{b:Bank // Good b}:=⟨⟨352407637,7,[21,86016,67125316,268501008,352321536]⟩,fromFive ⟨352407637,7,[21,86016,67125316,268501008,352321536]⟩ [(0,16),(2,17),(4,18),(6,1),(12,8),(14,9),(0,10),(24,4),(26,5),(28,6)] (care:=460658) (val:=66114) FiveBank.c460658_66114_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c14:{b:Bank // Good b}:=⟨⟨352407637,7,[21,86016,67125252,268501072,352321536]⟩,fromFive ⟨352407637,7,[21,86016,67125252,268501072,352321536]⟩ [(0,16),(2,18),(4,17),(6,1),(12,4),(14,6),(0,5),(24,8),(26,10),(28,9)] (care:=460658) (val:=66114) FiveBank.c460658_66114_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c15:{b:Bank // Good b}:=⟨⟨117461187,7,[192,20480,33554562,67125248,117440512]⟩,fromFive ⟨117461187,7,[192,20480,33554562,67125248,117440512]⟩ [(6,16),(7,17),(12,8),(14,10),(24,4),(25,5),(26,6)] (care:=198003) (val:=66595) FiveBank.c198003_66595_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c16:{b:Bank // Good b}:=⟨⟨352407633,6,[17,86016,67125248,268501072,352321536]⟩,fromFive ⟨352407633,6,[17,86016,67125248,268501072,352321536]⟩ [(0,16),(4,17),(6,1),(12,4),(14,6),(0,5),(24,8),(26,10),(28,9)] (care:=198514) (val:=66114) FiveBank.c198514_66114_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c17:{b:Bank // Good b}:=⟨⟨318768339,7,[1216,33554562,268436496,268436499,318767104]⟩,fromFive ⟨318768339,7,[1216,33554562,268436496,268436499,318767104]⟩ [(0,1),(0,17),(4,9),(6,4),(7,20),(10,13),(24,2),(25,18),(28,11)] (care:=1452566) (val:=403474) FiveBank.c1452566_403474_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c18:{b:Bank // Good b}:=⟨⟨50352325,7,[16388,20480,20672,33554565,50331648]⟩,fromFive ⟨50352325,7,[16388,20480,20672,33554565,50331648]⟩ [(0,1),(2,9),(6,2),(7,3),(12,6),(24,16),(25,17)] (care:=213582) (val:=147462) FiveBank.c213582_147462_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c19:{b:Bank // Good b}:=⟨⟨318768339,7,[19,33554562,33555650,268436496,318767104]⟩,fromFive ⟨318768339,7,[19,33554562,33555650,268436496,318767104]⟩ [(0,4),(1,13),(0,20),(6,1),(7,9),(10,17),(24,2),(25,11),(28,18)] (care:=1452566) (val:=403474) FiveBank.c1452566_403474_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c20:{b:Bank // Good b}:=⟨⟨86471,6,[7,130,16644,65984,86016]⟩,fromFive ⟨86471,6,[7,130,16644,65984,86016]⟩ [(0,2),(1,18),(0,6),(0,1),(7,17),(8,5),(12,8),(14,12),(16,9)] (care:=398182) (val:=266278) FiveBank.c398182_266278_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c21:{b:Bank // Good b}:=⟨⟨16798151,6,[7,448,16644,20610,16777216]⟩,fromFive ⟨16798151,6,[7,448,16644,20610,16777216]⟩ [(0,8),(1,9),(2,10),(6,4),(7,5),(0,6),(12,1),(14,3),(24,16)] (care:=67450) (val:=856) FiveBank.c67450_856_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c22:{b:Bank // Good b}:=⟨⟨285283539,7,[19,130,1216,268502032,285212672]⟩,fromFive ⟨285283539,7,[19,130,1216,268502032,285212672]⟩ [(0,4),(1,6),(0,5),(1,8),(7,10),(7,9),(12,0),(16,1),(24,16),(28,17)] (care:=198515) (val:=131920) FiveBank.c198515_131920_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c23:{b:Bank // Good b}:=⟨⟨352407573,7,[21,67125252,67194884,268501008,352321536]⟩,fromFive ⟨352407573,7,[21,67125252,67194884,268501008,352321536]⟩ [(0,4),(2,13),(0,20),(12,1),(14,9),(16,17),(24,2),(26,11),(28,18)] (care:=1452566) (val:=262672) FiveBank.c1452566_262672_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c24:{b:Bank // Good b}:=⟨⟨318771411,6,[19,192,33554562,268439568,318767104]⟩,fromFive ⟨318771411,6,[19,192,33554562,268439568,318767104]⟩ [(0,8),(1,9),(4,10),(6,16),(7,17),(12,2),(24,4),(25,5),(28,6)] (care:=198516) (val:=66400) FiveBank.c198516_66400_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c25:{b:Bank // Good b}:=⟨⟨83907015,7,[7,130,448,20480,67125508]⟩,fromFive ⟨83907015,7,[7,130,448,20480,67125508]⟩ [(0,4),(1,6),(2,5),(1,8),(7,10),(1,9),(12,16),(14,17),(24,0),(26,1)] (care:=198515) (val:=131920) FiveBank.c198515_131920_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c26:{b:Bank // Good b}:=⟨⟨50336199,6,[7,448,4096,33554562,50331908]⟩,fromFive ⟨50336199,6,[7,448,4096,33554562,50331908]⟩ [(0,4),(1,6),(2,5),(1,8),(7,10),(1,9),(12,16),(24,1),(25,3)] (care:=67450) (val:=856) FiveBank.c67450_856_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c27:{b:Bank // Good b}:=⟨⟨16798151,6,[7,130,448,20480,16793860]⟩,fromFive ⟨16798151,6,[7,130,448,20480,16793860]⟩ [(0,4),(1,6),(2,5),(1,8),(7,10),(1,9),(12,16),(14,17),(24,1)] (care:=198514) (val:=131920) FiveBank.c198514_131920_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c28:{b:Bank // Good b}:=⟨⟨352407573,7,[21,86016,67125252,268501008,352387088]⟩,fromFive ⟨352407573,7,[21,86016,67125252,268501008,352387088]⟩ [(0,4),(2,20),(0,13),(12,2),(14,18),(16,11),(24,1),(26,17),(28,9)] (care:=1452566) (val:=262672) FiveBank.c1452566_262672_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c29:{b:Bank // Good b}:=⟨⟨28743,7,[7,64,8194,24582,28672]⟩,fromFive ⟨28743,7,[7,64,8194,24582,28672]⟩ [(0,4),(1,7),(2,5),(6,16),(12,8),(13,11),(14,9)] (care:=68528) (val:=66192) FiveBank.c68528_66192_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c30:{b:Bank // Good b}:=⟨⟨117440961,7,[1,448,67109120,100663680,117440512]⟩,fromFive ⟨117440961,7,[1,448,67109120,100663680,117440512]⟩ [(0,16),(6,4),(7,5),(8,7),(24,8),(25,9),(26,11)] (care:=68528) (val:=66192) FiveBank.c68528_66192_7 (by decide +kernel)⟩
def pick:Nat → Option {b:Bank // Good b}
 | 1 => some c1
 | 2 => some c2
 | 3 => some c3
 | 4 => some c4
 | 5 => some c5
 | 6 => some c6
 | 7 => some c7
 | 8 => some c8
 | 9 => some c9
 | 10 => some c10
 | 11 => some c11
 | 12 => some c12
 | 13 => some c13
 | 14 => some c14
 | 15 => some c15
 | 16 => some c16
 | 17 => some c17
 | 18 => some c18
 | 19 => some c19
 | 20 => some c20
 | 21 => some c21
 | 22 => some c22
 | 23 => some c23
 | 24 => some c24
 | 25 => some c25
 | 26 => some c26
 | 27 => some c27
 | 28 => some c28
 | 29 => some c29
 | 30 => some c30
 | _ => none
def dataBits (i:Nat):Nat:=(if i < 4096 then (if i < 2048 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then 0x6400000000000000020000000000000000001c0001c000000000000000000000000006800000000000000000000000000000000004c0000000b80009800000000000000000000000000020001a else 0x300003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000) else (if i < 384 then 0x1300000000000000000000000000380000000000000000000000000000000000000000000026000000000000000000000000000000000000000000000000000980000000000000000000000000000 else 0x398b80000000005c000000000000900000000000000000000000000000000000000003800000000000000000000000280000000000000000000000002600000000100)) else (if i < 768 then (if i < 640 then 0x3c000000002c000001504c16002970000000000008000000005c0004c130741300000000e006c0000000000000000038000000000000000000008000000000120002e00032005800000000000000000 else 0xc0007000000000000000000000000000000000000000100400d001e0000000000000000000000000000000000000000580000000000000000000000000011b80000000000000000000000004400) else (if i < 896 then 0x9ac000000000000028000000000000000000001700000000000000000000000000000000000a800001c0000000000000000000060000000000d000000000005800000000000000000 else 0x12000000000004d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then 0x2c0000000000006400034000000000000000000000000000000000000000000000000000000000000000000000140b000000000000000000004400000000000000000000000000000000 else 0x800000340000000000000000000000000b00000000006080000000000000030000000000000000000000000000000000000580000000000000000000000000000000000000000000000000000000000) else (if i < 1408 then 0x23800000000000000000000000000000c000008800000000000000000000000000000008000000000000000002c000001a0000000000054000001700000000000000000000000000000000011b0380 else 0xb000000000000000301c000000000000000000000000000000580005800000000000000000000000582a05800000000000000000000000)) else (if i < 1792 then (if i < 1664 then 0x1300ee0000000000003c00700e000000000000000000000000000000000000000000000000000 else 0x200000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000400) else (if i < 1920 then 0x4c00000000000000000000000000000000c8000000000000000000002a00000000000000000000000000000000000060000000000000000000000000000000000000000000000000060000000000000 else 0x100000000110000005800000000000000000001a0000000000000000068000000000000000000000000c0000000000000000000000)))) else (if i < 3072 then (if i < 2560 then (if i < 2304 then (if i < 2176 then 0x80000000000000000000000000000000000000006000110000000000000000001600000000000000000000000000000000000e00009800000000000001000000000 else 0xb00000000000000380000000000000000000000000000000000000000000000000000000017000000000b0000200000000000000000000000000000000000000000000000000000000000000000) else (if i < 2432 then 0x380000000000000000000000002c000000000080000000000000000000000000000160000000000000000000000400000000000000140000000000000000000000000000000700180030058000 else 0xb00000000000000001c0700000000000000000000000000000000000000000280000000000000000a80000340001c000000000000000000000000000a80000001700000000c0000000000001800)) else (if i < 2816 then (if i < 2688 then 0xb80000000013c00000000000000000000000000000000000000000000000280a00000000000680000028000000 else 0xd80000001c000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000) else (if i < 2944 then 0xd00000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x2c000005000000000000000000000000000000000000000000001000000000000000000000000000000002a000001680000040005816000000000000040))) else (if i < 3584 then (if i < 3328 then (if i < 3200 then 0x13050000000008000000000000000260000000000000000000007800000000000000000000000000000000600016000160000004c0000000000000000000000000020000000000000000000000000 else 0x80000000000000000000000000000000000000005c0000000000000000000000000000000000000058000002000000000000002000000002e0000160000000000000000001600013) else (if i < 3456 then 0x34000000000000000000000000000000000000070000000000000b0000000000000000000000000000004c0000000000000000000000000000000005400000000001800000000000000000000 else 0x60000000000000000000000000000000000000170000000000000000000000000000000240000000b80000000000000002c05800000000000000000000000000000001600016)) else (if i < 3840 then (if i < 3712 then 0x9800000000002e00000000000000000000000000000000000000000002e0000000000000000000000000000000000000000000000000000000000000 else 0x5800002a00000000000000000000000000000000000000300000000000000000002c0b800000000000030080000000000000000000000000001800000000000000141600000) else (if i < 3968 then 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000 else 0x17000000000000000002c00000000000000000000000000000000000000000000000000000000000a0b80000000000000008000000000000058000600000000000000004000000000000000000000))))) else (if i < 6144 then (if i < 5120 then (if i < 4608 then (if i < 4352 then (if i < 4224 then 0x600e000000600004000c0133000000601800000c0000000000000400000000000001800000000ef002e000800000000000000000001c0000000000000000000c0000005800000000000000000000000 else 0x380200000000000381d0001d000000580000000000000000000000000000000000000001c00000000000000000000000000000000026005000c00400000000000000000000000001000000000000007) else (if i < 4480 then 0xc06000000000000000000000000000000000000000000000000000000000000000000000000000007802007020000000072a07000070000000000000000000000000000000000000000000000000 else 0x300000000000000080a0001c000000000000000d0000003600000000000000000000000000000130000010000000000000000000b01c000000000000000000000001a00000000009000000000000000)) else (if i < 4864 then (if i < 4736 then 0x3000000000003800000078000000009800000000000000000000000000000000098000600000000000000070000000000000000000000000000000000000000000300000000038000 else 0xc000000000000000000000000000000000000340001600014000013000130000000000000000000050000118400104000000000000000000000880000000010000000000000000000000000000000000) else (if i < 4992 then 0x38020000e000000000000000000000000000000000000000000000018000000700000000000000000000680060000000000e00000000000000000000000000000000000000000000000000000000000 else 0x600000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c00002a0000150000200000000002001500002))) else (if i < 5632 then (if i < 5376 then (if i < 5248 then 0x7000000000022e000000000000000000000002c000000000000000000000000000000000016000000000000000 else 0x1600016000160001600000000000000000000000000000000000000000000100000000000000000000002e00000000000) else (if i < 5504 then 0x11000000000000000000000000000000b0000000000000000000b0000000000000000000000000000000000000000001a0000000000000000000000000000000000000000 else 0x240000000000000000002a00000000100000000036000000d0000100400000000000002c0003000000000000000000001c000000000000000000000000000000000000000000000000000000000000)) else (if i < 5888 then (if i < 5760 then 0x5800000000100000000c000000000000000000828000b0001000000000000000700000000000000000000800000000000000000000000000000000000000000000000000000 else 0x6000000000000000000000000000000000000000000000001b0000000000000000000000000c04000000e00000000000000008008000000000000000003400000000000000001000000000001e0) else (if i < 6016 then 0xb0000000000080000000000000018000000000000000004240000000000000630005c000000000001000000080000000000000000000000000000000000000030000000100000000000002000000 else 0x2c00803800000002c000000000000000000000000000000000016900009800000000000000000000000000000000000000000000000010000003600000003000000004000100000000000000000000)))) else (if i < 7168 then (if i < 6656 then (if i < 6400 then (if i < 6272 then 0x1b00014000000000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e else 0x1a001c000000000000000000000000000000000000000000000000000000000) else (if i < 6528 then 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000e70020000000000000000000000000000000 else 0xe00000000000000000000580000000070000700000000000000024000000000000001c00000000000000000000000000000c00000000000000000000000000)) else (if i < 6912 then (if i < 6784 then 0x10000000d0000d0000000280400000000000000000000000000000000000000060000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000000 else 0x60000038000000000000000000000000000000000000000000000000000000000000000001b008000000000000000000000000180000000000000000000000000000000000000000000136) else (if i < 7040 then 0x340d0000000000000000000000000000000000000000000000000000000001a000000000007800000000001a0001a0000000000000000000000340000000000000000000000000000000000000 else 0x3400000000000006000000000000000000000800000000000000000000000000002c000000000000000d6806068000000020000000000000000000000000000000000000000380000000000000))) else (if i < 7680 then (if i < 7424 then (if i < 7296 then 0x4400000000000e06400000000000005c0008000000000000000000000000001c04c000000000013000000000040000034000000000000000000000000000000000000000000000000000000000 else 0x260000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000001a00000000220000000000000000000000000000000000000000006000) else (if i < 7552 then 0x1a0b80000000000000000000000000016000000000000000000000000000000000000000000000000000000000000 else 0x580000034000000003000000000000000000000000000000000000000000002c0000000000000000000000000000000002a00030000000000000022000000000000040003413)) else (if i < 7936 then (if i < 7808 then 0x5c00020000000000000070000000000000070000000100000000000000000000003a00000000000 else 0x6000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000c000000000000000016000000800000000000000e8000) else (if i < 8064 then 0x38000000000000000000140000009800000000000000000000000005200000000000000007000008020000130000000000000000000000000001a00001b98800 else 0x2c00000f000140001400000000000000000000000170000001000000000000000000000000000000000001e00001c00000000000000008018000000000000000000000000000000000000000000000))))))
def index (k nu:Nat) (ws:Cu):Nat:=match ws with
 | [] => 0
 | w::_ => stT (ws.foldl (fun t v => t+v.tt) (997*w.tt+199*k+97*nu)) fun x =>
   stT ((x ^^^ (x >>> 12) ^^^ (x >>> 24)) &&& 8191) fun i =>
   ((dataBits i) >>> (5*(i &&& 127))) &&& 31
def context:=selectCut 385971671 pick index
end PEqualNP.Outside.V_meta_124611__k14_aux.Moving1983
namespace PEqualNP.Outside.V_meta_124611__k14_aux.T1983_1431
local instance active611:StateCut:=Moving1983.context
abbrev f:=reject1C Z7 mask2 32
abbrev b:=kidsLB Z7 mask2 32
abbrev u:=kidsLU Z7 mask2 32
def w0:W:=copiedW 23 65535 0x303030303030303 0 0
def w1:W:=copiedW 1472 0xffffff0000 0x404040404040404 0 0
def w2:W:=copiedW 94208 0xff0000000000 0x3838383838383838 0 0
def w3:W:=copiedW 385875968 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0 0
def w4:W:=copiedW 33562754 0xff00000000ff00 0x1414141414141414 0 0
def w5:W:=copiedW 67125508 0xff00ff000000 0x8181818181818181 0 0
def w6:W:=copiedW 268502032 0xff0000ff00000000 0x2222222222222222 1 0
def s0:St:=⟨0,33,[w0,w1,w2,w3,w4,w5,w6]⟩
def w7:W:=copiedW 1495 0xffffffffff 0x707070707070707 0 0
def s1:St:=⟨1495,33,[w7,w0,w2,w3,w4,w5,w6]⟩
def s2:St:=⟨1495,33,[w7,w1,w2,w3,w4,w5,w6]⟩
def s3:St:=⟨1495,33,[w7,w0,w1,w2,w3,w4,w5,w6]⟩
def w8:W:=copiedW 94231 0xff000000ffff 0x3b3b3b3b3b3b3b3b 0 0
def s4:St:=⟨94231,33,[w8,w0,w1,w3,w4,w5,w6]⟩
def s5:St:=⟨94231,33,[w8,w2,w1,w3,w4,w5,w6]⟩
def s6:St:=⟨94231,33,[w8,w0,w2,w1,w3,w4,w5,w6]⟩
def w9:W:=copiedW Z33 0xffff00000000ffff 0xc3c3c3c3c3c3c3c3 0 0
def s7:St:=⟨Z33,33,[w9,w0,w1,w2,w4,w5,w6]⟩
def s8:St:=⟨Z33,33,[w9,w3,w1,w2,w4,w5,w6]⟩
def s9:St:=⟨Z33,33,[w9,w0,w3,w1,w2,w4,w5,w6]⟩
def w10:W:=copiedW 2 65280 0 0 0
def s10:St:=⟨2,33,[w10,w4,w1,w2,w3,w5,w6]⟩
def s11:St:=⟨2,33,[w10,w0,w4,w1,w2,w3,w5,w6]⟩
def w11:W:=copiedW 33562775 0xff00000000ffff 0x1717171717171717 0 0
def s12:St:=⟨33562775,33,[w11,w1,w2,w3,w5,w6]⟩
def w12:W:=copiedW 67126724 0xffffffff0000 0x8585858585858585 0 0
def s13:St:=⟨67126724,33,[w12,w11,w2,w3,w6]⟩
def s14:St:=⟨33562775,33,[w11,w0,w1,w2,w3,w5,w6]⟩
def s15:St:=⟨33562775,33,[w11,w4,w1,w2,w3,w5,w6]⟩
def s16:St:=⟨33562775,33,[w11,w0,w4,w1,w2,w3,w5,w6]⟩
def w13:W:=copiedW 4 0 0x101010101010101 0 0
def s17:St:=⟨4,33,[w13,w5,w1,w2,w3,w4,w6]⟩
def s18:St:=⟨4,33,[w13,w0,w5,w1,w2,w3,w4,w6]⟩
def w14:W:=copiedW 67125527 0xff00ff00ffff 0x8383838383838383 0 0
def s19:St:=⟨67125527,33,[w14,w5,w1,w2,w3,w4,w6]⟩
def s20:St:=⟨67125527,33,[w14,w0,w5,w1,w2,w3,w4,w6]⟩
def w15:W:=copiedW 268502039 0xff0000ff0000ffff 0x2323232323232323 0 0
def s21:St:=⟨268502039,32,[w15,w6,w1,w2,w3,w4,w5]⟩
def s22:St:=⟨268502039,32,[w15,w0,w6,w1,w2,w3,w4,w5]⟩
def w16:W:=copiedW 95680 0xffffffff0000 0x3c3c3c3c3c3c3c3c 0 0
def s23:St:=⟨95680,33,[w16,w1,w0,w3,w4,w5,w6]⟩
def s24:St:=⟨95680,33,[w16,w2,w0,w3,w4,w5,w6]⟩
def s25:St:=⟨95680,33,[w16,w1,w2,w0,w3,w4,w5,w6]⟩
def w17:W:=copiedW 385877440 0xffff00ffffff0000 0xc4c4c4c4c4c4c4c4 0 0
def s26:St:=⟨385877440,33,[w17,w1,w0,w2,w4,w5,w6]⟩
def s27:St:=⟨385877440,33,[w17,w3,w0,w2,w4,w5,w6]⟩
def s28:St:=⟨385877440,33,[w17,w1,w3,w0,w2,w4,w5,w6]⟩
def w18:W:=copiedW 128 0 0x404040404040404 0 0
def s29:St:=⟨128,33,[w18,w4,w0,w2,w3,w5,w6]⟩
def s30:St:=⟨128,33,[w18,w1,w4,w0,w2,w3,w5,w6]⟩
def w19:W:=copiedW 33564098 0xff00ffffffff00 0x1414141414141414 0 0
def s31:St:=⟨33564098,33,[w19,w4,w0,w2,w3,w5,w6]⟩
def s32:St:=⟨33564098,33,[w19,w1,w4,w0,w2,w3,w5,w6]⟩
def w20:W:=copiedW 256 0xff000000 0 0 0
def s33:St:=⟨256,33,[w20,w5,w0,w2,w3,w4,w6]⟩
def s34:St:=⟨256,33,[w20,w1,w5,w0,w2,w3,w4,w6]⟩
def s35:St:=⟨67126724,33,[w12,w0,w2,w3,w4,w6]⟩
def s36:St:=⟨67126724,33,[w12,w1,w0,w2,w3,w4,w6]⟩
def s37:St:=⟨67126724,33,[w12,w5,w0,w2,w3,w4,w6]⟩
def s38:St:=⟨67126724,33,[w12,w1,w5,w0,w2,w3,w4,w6]⟩
def w21:W:=copiedW 268502480 0xff0000ffffff0000 0x2626262626262626 0 0
def s39:St:=⟨268502480,33,[w21,w0,w2,w3,w4,w5]⟩
def s40:St:=⟨268502480,33,[w21,w1,w0,w2,w3,w4,w5]⟩
def s41:St:=⟨268502480,32,[w21,w6,w0,w2,w3,w4,w5]⟩
def s42:St:=⟨268502480,32,[w21,w1,w6,w0,w2,w3,w4,w5]⟩
def w22:W:=copiedW 385970176 0xffffff0000000000 0xf8f8f8f8f8f8f8f8 0 0
def s43:St:=⟨385970176,33,[w22,w2,w0,w1,w4,w5,w6]⟩
def s44:St:=⟨385970176,33,[w22,w3,w0,w1,w4,w5,w6]⟩
def s45:St:=⟨385970176,33,[w22,w2,w3,w0,w1,w4,w5,w6]⟩
def w23:W:=copiedW 8192 0 0x1010101010101010 0 0
def s46:St:=⟨8192,33,[w23,w4,w0,w1,w3,w5,w6]⟩
def s47:St:=⟨8192,33,[w23,w2,w4,w0,w1,w3,w5,w6]⟩
def w24:W:=copiedW 33648770 0xffff000000ff00 0x3c3c3c3c3c3c3c3c 0 0
def s48:St:=⟨33648770,33,[w24,w0,w1,w3,w5,w6]⟩
def s49:St:=⟨33648770,33,[w24,w2,w0,w1,w3,w5,w6]⟩
def s50:St:=⟨33648770,33,[w24,w4,w0,w1,w3,w5,w6]⟩
def s51:St:=⟨33648770,33,[w24,w2,w4,w0,w1,w3,w5,w6]⟩
def w25:W:=copiedW 16384 0xff0000000000 0 0 0
def s52:St:=⟨16384,33,[w25,w5,w0,w1,w3,w4,w6]⟩
def s53:St:=⟨16384,33,[w25,w2,w5,w0,w1,w3,w4,w6]⟩
def w26:W:=copiedW 67203332 0xff00ff000000 0xb9b9b9b9b9b9b9b9 0 0
def s54:St:=⟨67203332,33,[w26,w5,w0,w1,w3,w4,w6]⟩
def s55:St:=⟨67203332,33,[w26,w2,w5,w0,w1,w3,w4,w6]⟩
def w27:W:=copiedW 268530704 0xff00ffff00000000 0x3a3a3a3a3a3a3a3a 0 0
def s56:St:=⟨268530704,33,[w27,w0,w1,w3,w4,w5]⟩
def s57:St:=⟨268530704,33,[w27,w2,w0,w1,w3,w4,w5]⟩
def s58:St:=⟨268530704,32,[w27,w6,w0,w1,w3,w4,w5]⟩
def s59:St:=⟨268530704,32,[w27,w2,w6,w0,w1,w3,w4,w5]⟩
def w28:W:=copiedW 33554432 0xff000000000000 0 0 0
def s60:St:=⟨33554432,33,[w28,w4,w0,w1,w2,w5,w6]⟩
def s61:St:=⟨33554432,33,[w28,w3,w4,w0,w1,w2,w5,w6]⟩
def w29:W:=copiedW 385884290 0xffff00000000ff00 0xd4d4d4d4d4d4d4d4 0 0
def s62:St:=⟨385884290,33,[w29,w4,w0,w1,w2,w5,w6]⟩
def s63:St:=⟨385884290,33,[w29,w3,w4,w0,w1,w2,w5,w6]⟩
def w30:W:=copiedW 67108864 0 0x8080808080808080 0 0
def s64:St:=⟨67108864,33,[w30,w5,w0,w1,w2,w4,w6]⟩
def s65:St:=⟨67108864,33,[w30,w3,w5,w0,w1,w2,w4,w6]⟩
def w31:W:=copiedW 385892612 0xffffff00ff000000 0xc1c1c1c1c1c1c1c1 0 0
def s66:St:=⟨385892612,33,[w31,w0,w1,w2,w4,w6]⟩
def s67:St:=⟨385892612,33,[w31,w3,w0,w1,w2,w4,w6]⟩
def s68:St:=⟨385892612,33,[w31,w5,w0,w1,w2,w4,w6]⟩
def s69:St:=⟨385892612,33,[w31,w3,w5,w0,w1,w2,w4,w6]⟩
def w32:W:=copiedW 385942544 0xffff00ff00000000 0xe2e2e2e2e2e2e2e2 0 0
def s70:St:=⟨385942544,32,[w32,w6,w0,w1,w2,w4,w5]⟩
def s71:St:=⟨385942544,32,[w32,w3,w6,w0,w1,w2,w4,w5]⟩
def w33:W:=copiedW 0x6006186 0xffff00ff00ff00 0x9595959595959595 0 0
def s72:St:=⟨100688262,33,[w33,w4,w0,w1,w2,w3,w6]⟩
def s73:St:=⟨100688262,33,[w33,w5,w0,w1,w2,w3,w6]⟩
def s74:St:=⟨100688262,33,[w33,w4,w5,w0,w1,w2,w3,w6]⟩
def w34:W:=copiedW 302064786 0xffff00ff0000ff00 0x3636363636363636 0 0
def s75:St:=⟨302064786,33,[w34,w4,w0,w1,w2,w3,w5]⟩
def s76:St:=⟨302064786,32,[w34,w6,w0,w1,w2,w3,w5]⟩
def s77:St:=⟨302064786,32,[w34,w4,w6,w0,w1,w2,w3,w5]⟩
def w35:W:=copiedW 335627540 0xff00ffffff000000 0xa3a3a3a3a3a3a3a3 0 0
def s78:St:=⟨335627540,33,[w35,w5,w0,w1,w2,w3,w4]⟩
def s79:St:=⟨335627540,32,[w35,w6,w0,w1,w2,w3,w4]⟩
def s80:St:=⟨335627540,32,[w35,w5,w6,w0,w1,w2,w3,w4]⟩
def w36:W:=copiedW 385971648 0xffffffffffff0000 0xfcfcfcfcfcfcfcfc 0 0
def s81:St:=⟨385971648,33,[w36,w1,w2,w3,w4,w5,w6]⟩
def s82:St:=⟨385971648,33,[w36,w0,w1,w2,w3,w4,w5,w6]⟩
def w37:W:=copiedW Z20 0xffffff000000ffff 0xfbfbfbfbfbfbfbfb 0 0
def s83:St:=⟨Z20,33,[w37,w0,w2,w3,w4,w5,w6]⟩
def s84:St:=⟨Z20,33,[w37,w1,w0,w2,w3,w4,w5,w6]⟩
def w38:W:=copiedW Z28 0xffff00ffffffffff 0xc7c7c7c7c7c7c7c7 0 0
def s85:St:=⟨Z28,33,[w38,w0,w1,w3,w4,w5,w6]⟩
def s86:St:=⟨Z28,33,[w38,w2,w0,w1,w3,w4,w5,w6]⟩
def w39:W:=copiedW 95703 0xffffffffffff 0x3f3f3f3f3f3f3f3f 0 0
def s87:St:=⟨95703,33,[w39,w0,w1,w2,w4,w5,w6]⟩
def s88:St:=⟨95703,33,[w39,w3,w0,w1,w2,w4,w5,w6]⟩
def w40:W:=copiedW Z11 0xff00ffffffff00ff 0xebebebebebebebeb 0 0
def s89:St:=⟨Z11,33,[w40,w0,w1,w2,w3,w5,w6]⟩
def s90:St:=⟨Z11,33,[w40,w4,w0,w1,w2,w3,w5,w6]⟩
def w41:W:=copiedW Z22 0xffff00ff00ffffff 0x7e7e7e7e7e7e7e7e 0 0
def s91:St:=⟨Z22,33,[w41,w0,w1,w2,w3,w4,w6]⟩
def s92:St:=⟨Z22,33,[w41,w5,w0,w1,w2,w3,w4,w6]⟩
def w42:W:=copiedW 0x70071c7 0xffff00ffffffff 0xdddddddddddddddd 0 1
def s93:St:=⟨Z10,32,[w42,w0,w1,w2,w3,w4,w5]⟩
def l0:Cv:=b 8 s1
def l1:Cv:=u 8 s1
set_option maxRecDepth 100000 in
lemma h6:l0.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h7:l1.all (f 8 0)=true:=verify
lemma h8:f 9 1 s1=true:=fromKids (k:=6) (nu:=1) s1 l0 l1 (by decide +kernel) rfl rfl h6 h7
def l9:Cv:=b 8 s2
def l10:Cv:=u 8 s2
set_option maxRecDepth 100000 in
lemma h11:l9.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h12:l10.all (f 8 0)=true:=verify
lemma h13:f 9 1 s2=true:=fromKids (k:=6) (nu:=1) s2 l9 l10 (by decide +kernel) rfl rfl h11 h12
set_option maxRecDepth 100000 in
lemma h14:f 9 1 s3=true:=verify
def l15:Cv:=b 8 s4
def l16:Cv:=u 8 s4
set_option maxRecDepth 100000 in
lemma h21:l15.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h22:l16.all (f 8 0)=true:=verify
lemma h23:f 9 1 s4=true:=fromKids (k:=6) (nu:=1) s4 l15 l16 (by decide +kernel) rfl rfl h21 h22
def l24:Cv:=b 8 s5
def l25:Cv:=u 8 s5
set_option maxRecDepth 100000 in
lemma h38:l24.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h39:l25.all (f 8 0)=true:=verify
lemma h40:f 9 1 s5=true:=fromKids (k:=6) (nu:=1) s5 l24 l25 (by decide +kernel) rfl rfl h38 h39
set_option maxRecDepth 100000 in
lemma h41:f 9 1 s6=true:=verify
set_option maxRecDepth 100000 in
lemma h42:f 9 1 s7=true:=verify
set_option maxRecDepth 100000 in
lemma h43:f 9 1 s8=true:=verify
set_option maxRecDepth 100000 in
lemma h44:f 9 1 s9=true:=verify
def l45:Cv:=b 8 s10
def l46:Cv:=u 8 s10
set_option maxRecDepth 100000 in
lemma h51:l45.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h52:l46.all (f 8 0)=true:=verify
lemma h53:f 9 1 s10=true:=fromKids (k:=6) (nu:=1) s10 l45 l46 (by decide +kernel) rfl rfl h51 h52
set_option maxRecDepth 100000 in
lemma h54:f 9 1 s11=true:=verify
def l55:Cv:=b 8 s12
def l56:Cv:=u 8 s12
def l57:Cv:=l55.take 21
def l58:Cv:=l55.drop 21
def l59:Cv:=l57.take 12
def l60:Cv:=l57.drop 12
set_option maxRecDepth 100000 in
lemma h73:l59.all (f 8 1)=true:=verify
def l74:Cv:=l60.take 7
def l75:Cv:=l60.drop 7
set_option maxRecDepth 100000 in
lemma h76:l74.all (f 8 1)=true:=verify
def l77:Cv:=l75.take 1
def l78:Cv:=l75.drop 1
def l79:Cv:=b 7 s13
def l80:Cv:=u 7 s13
set_option maxRecDepth 100000 in
lemma h85:l79.all (f 7 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h86:l80.all (f 7 0)=true:=verify
lemma h87:f 8 1 s13=true:=fromKids (k:=5) (nu:=1) s13 l79 l80 (by decide +kernel) rfl rfl h85 h86
lemma h88:l77.all (f 8 1)=true:=singletonGroup (l:=l77) (x:=s13) (by decide +kernel) h87
set_option maxRecDepth 100000 in
lemma h89:l78.all (f 8 1)=true:=verify
lemma h90:l75.all (f 8 1)=true:=splitGroup l75 1 h88 h89
lemma h91:l60.all (f 8 1)=true:=splitGroup l60 7 h76 h90
lemma h92:l57.all (f 8 1)=true:=splitGroup l57 12 h73 h91
def l93:Cv:=l58.take 10
def l94:Cv:=l58.drop 10
set_option maxRecDepth 100000 in
lemma h111:l93.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h128:l94.all (f 8 1)=true:=verify
lemma h129:l58.all (f 8 1)=true:=splitGroup l58 10 h111 h128
lemma h130:l55.all (f 8 1)=true:=splitGroup l55 21 h92 h129
set_option maxRecDepth 100000 in
lemma h131:l56.all (f 8 0)=true:=verify
lemma h132:f 9 1 s12=true:=fromKids (k:=6) (nu:=1) s12 l55 l56 (by decide +kernel) rfl rfl h130 h131
def l133:Cv:=b 8 s14
def l134:Cv:=u 8 s14
set_option maxRecDepth 100000 in
lemma h147:l133.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h148:l134.all (f 8 0)=true:=verify
lemma h149:f 9 1 s14=true:=fromKids (k:=6) (nu:=1) s14 l133 l134 (by decide +kernel) rfl rfl h147 h148
def l150:Cv:=b 8 s15
def l151:Cv:=u 8 s15
set_option maxRecDepth 100000 in
lemma h164:l150.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h165:l151.all (f 8 0)=true:=verify
lemma h166:f 9 1 s15=true:=fromKids (k:=6) (nu:=1) s15 l150 l151 (by decide +kernel) rfl rfl h164 h165
set_option maxRecDepth 100000 in
lemma h167:f 9 1 s16=true:=verify
def l168:Cv:=b 8 s17
def l169:Cv:=u 8 s17
set_option maxRecDepth 100000 in
lemma h174:l168.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h175:l169.all (f 8 0)=true:=verify
lemma h176:f 9 1 s17=true:=fromKids (k:=6) (nu:=1) s17 l168 l169 (by decide +kernel) rfl rfl h174 h175
set_option maxRecDepth 100000 in
lemma h177:f 9 1 s18=true:=verify
def l178:Cv:=b 8 s19
def l179:Cv:=u 8 s19
set_option maxRecDepth 100000 in
lemma h184:l178.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h185:l179.all (f 8 0)=true:=verify
lemma h186:f 9 1 s19=true:=fromKids (k:=6) (nu:=1) s19 l178 l179 (by decide +kernel) rfl rfl h184 h185
set_option maxRecDepth 100000 in
lemma h187:f 9 1 s20=true:=verify
def l188:Cv:=b 8 s21
def l189:Cv:=u 8 s21
set_option maxRecDepth 100000 in
lemma h194:l188.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h195:l189.all (f 8 0)=true:=verify
lemma h196:f 9 1 s21=true:=fromKids (k:=6) (nu:=1) s21 l188 l189 (by decide +kernel) rfl rfl h194 h195
set_option maxRecDepth 100000 in
lemma h197:f 9 1 s22=true:=verify
def l198:Cv:=b 8 s23
def l199:Cv:=u 8 s23
set_option maxRecDepth 100000 in
lemma h212:l198.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h213:l199.all (f 8 0)=true:=verify
lemma h214:f 9 1 s23=true:=fromKids (k:=6) (nu:=1) s23 l198 l199 (by decide +kernel) rfl rfl h212 h213
def l215:Cv:=b 8 s24
def l216:Cv:=u 8 s24
set_option maxRecDepth 100000 in
lemma h229:l215.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h230:l216.all (f 8 0)=true:=verify
lemma h231:f 9 1 s24=true:=fromKids (k:=6) (nu:=1) s24 l215 l216 (by decide +kernel) rfl rfl h229 h230
set_option maxRecDepth 100000 in
lemma h232:f 9 1 s25=true:=verify
set_option maxRecDepth 100000 in
lemma h233:f 9 1 s26=true:=verify
set_option maxRecDepth 100000 in
lemma h234:f 9 1 s27=true:=verify
set_option maxRecDepth 100000 in
lemma h235:f 9 1 s28=true:=verify
def l236:Cv:=b 8 s29
def l237:Cv:=u 8 s29
set_option maxRecDepth 100000 in
lemma h242:l236.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h243:l237.all (f 8 0)=true:=verify
lemma h244:f 9 1 s29=true:=fromKids (k:=6) (nu:=1) s29 l236 l237 (by decide +kernel) rfl rfl h242 h243
set_option maxRecDepth 100000 in
lemma h245:f 9 1 s30=true:=verify
def l246:Cv:=b 8 s31
def l247:Cv:=u 8 s31
set_option maxRecDepth 100000 in
lemma h260:l246.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h261:l247.all (f 8 0)=true:=verify
lemma h262:f 9 1 s31=true:=fromKids (k:=6) (nu:=1) s31 l246 l247 (by decide +kernel) rfl rfl h260 h261
set_option maxRecDepth 100000 in
lemma h263:f 9 1 s32=true:=verify
def l264:Cv:=b 8 s33
def l265:Cv:=u 8 s33
set_option maxRecDepth 100000 in
lemma h270:l264.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h271:l265.all (f 8 0)=true:=verify
lemma h272:f 9 1 s33=true:=fromKids (k:=6) (nu:=1) s33 l264 l265 (by decide +kernel) rfl rfl h270 h271
set_option maxRecDepth 100000 in
lemma h273:f 9 1 s34=true:=verify
def l274:Cv:=b 8 s35
def l275:Cv:=u 8 s35
set_option maxRecDepth 100000 in
lemma h304:l274.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h305:l275.all (f 8 0)=true:=verify
lemma h306:f 9 1 s35=true:=fromKids (k:=6) (nu:=1) s35 l274 l275 (by decide +kernel) rfl rfl h304 h305
def l307:Cv:=b 8 s36
def l308:Cv:=u 8 s36
set_option maxRecDepth 100000 in
lemma h313:l307.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h314:l308.all (f 8 0)=true:=verify
lemma h315:f 9 1 s36=true:=fromKids (k:=6) (nu:=1) s36 l307 l308 (by decide +kernel) rfl rfl h313 h314
def l316:Cv:=b 8 s37
def l317:Cv:=u 8 s37
set_option maxRecDepth 100000 in
lemma h322:l316.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h323:l317.all (f 8 0)=true:=verify
lemma h324:f 9 1 s37=true:=fromKids (k:=6) (nu:=1) s37 l316 l317 (by decide +kernel) rfl rfl h322 h323
set_option maxRecDepth 100000 in
lemma h325:f 9 1 s38=true:=verify
def l326:Cv:=b 8 s39
def l327:Cv:=u 8 s39
set_option maxRecDepth 100000 in
lemma h340:l326.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h341:l327.all (f 8 0)=true:=verify
lemma h342:f 9 1 s39=true:=fromKids (k:=6) (nu:=1) s39 l326 l327 (by decide +kernel) rfl rfl h340 h341
def l343:Cv:=b 8 s40
def l344:Cv:=u 8 s40
set_option maxRecDepth 100000 in
lemma h349:l343.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h350:l344.all (f 8 0)=true:=verify
lemma h351:f 9 1 s40=true:=fromKids (k:=6) (nu:=1) s40 l343 l344 (by decide +kernel) rfl rfl h349 h350
def l352:Cv:=b 8 s41
def l353:Cv:=u 8 s41
set_option maxRecDepth 100000 in
lemma h358:l352.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h359:l353.all (f 8 0)=true:=verify
lemma h360:f 9 1 s41=true:=fromKids (k:=6) (nu:=1) s41 l352 l353 (by decide +kernel) rfl rfl h358 h359
set_option maxRecDepth 100000 in
lemma h361:f 9 1 s42=true:=verify
set_option maxRecDepth 100000 in
lemma h362:f 9 1 s43=true:=verify
set_option maxRecDepth 100000 in
lemma h363:f 9 1 s44=true:=verify
set_option maxRecDepth 100000 in
lemma h364:f 9 1 s45=true:=verify
def l365:Cv:=b 8 s46
def l366:Cv:=u 8 s46
set_option maxRecDepth 100000 in
lemma h371:l365.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h372:l366.all (f 8 0)=true:=verify
lemma h373:f 9 1 s46=true:=fromKids (k:=6) (nu:=1) s46 l365 l366 (by decide +kernel) rfl rfl h371 h372
set_option maxRecDepth 100000 in
lemma h374:f 9 1 s47=true:=verify
def l375:Cv:=b 8 s48
def l376:Cv:=u 8 s48
def l377:Cv:=l375.take 22
def l378:Cv:=l375.drop 22
set_option maxRecDepth 100000 in
lemma h403:l377.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h428:l378.all (f 8 1)=true:=verify
lemma h429:l375.all (f 8 1)=true:=splitGroup l375 22 h403 h428
set_option maxRecDepth 100000 in
lemma h430:l376.all (f 8 0)=true:=verify
lemma h431:f 9 1 s48=true:=fromKids (k:=6) (nu:=1) s48 l375 l376 (by decide +kernel) rfl rfl h429 h430
def l432:Cv:=b 8 s49
def l433:Cv:=u 8 s49
set_option maxRecDepth 100000 in
lemma h446:l432.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h447:l433.all (f 8 0)=true:=verify
lemma h448:f 9 1 s49=true:=fromKids (k:=6) (nu:=1) s49 l432 l433 (by decide +kernel) rfl rfl h446 h447
def l449:Cv:=b 8 s50
def l450:Cv:=u 8 s50
set_option maxRecDepth 100000 in
lemma h463:l449.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h464:l450.all (f 8 0)=true:=verify
lemma h465:f 9 1 s50=true:=fromKids (k:=6) (nu:=1) s50 l449 l450 (by decide +kernel) rfl rfl h463 h464
set_option maxRecDepth 100000 in
lemma h466:f 9 1 s51=true:=verify
def l467:Cv:=b 8 s52
def l468:Cv:=u 8 s52
set_option maxRecDepth 100000 in
lemma h473:l467.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h474:l468.all (f 8 0)=true:=verify
lemma h475:f 9 1 s52=true:=fromKids (k:=6) (nu:=1) s52 l467 l468 (by decide +kernel) rfl rfl h473 h474
set_option maxRecDepth 100000 in
lemma h476:f 9 1 s53=true:=verify
def l477:Cv:=b 8 s54
def l478:Cv:=u 8 s54
set_option maxRecDepth 100000 in
lemma h483:l477.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h484:l478.all (f 8 0)=true:=verify
lemma h485:f 9 1 s54=true:=fromKids (k:=6) (nu:=1) s54 l477 l478 (by decide +kernel) rfl rfl h483 h484
set_option maxRecDepth 100000 in
lemma h486:f 9 1 s55=true:=verify
def l487:Cv:=b 8 s56
def l488:Cv:=u 8 s56
set_option maxRecDepth 100000 in
lemma h513:l487.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h514:l488.all (f 8 0)=true:=verify
lemma h515:f 9 1 s56=true:=fromKids (k:=6) (nu:=1) s56 l487 l488 (by decide +kernel) rfl rfl h513 h514
set_option maxRecDepth 100000 in
lemma h516:f 9 1 s57=true:=verify
def l517:Cv:=b 8 s58
def l518:Cv:=u 8 s58
set_option maxRecDepth 100000 in
lemma h523:l517.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h524:l518.all (f 8 0)=true:=verify
lemma h525:f 9 1 s58=true:=fromKids (k:=6) (nu:=1) s58 l517 l518 (by decide +kernel) rfl rfl h523 h524
set_option maxRecDepth 100000 in
lemma h526:f 9 1 s59=true:=verify
def l527:Cv:=b 8 s60
def l528:Cv:=u 8 s60
set_option maxRecDepth 100000 in
lemma h533:l527.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h534:l528.all (f 8 0)=true:=verify
lemma h535:f 9 1 s60=true:=fromKids (k:=6) (nu:=1) s60 l527 l528 (by decide +kernel) rfl rfl h533 h534
set_option maxRecDepth 100000 in
lemma h536:f 9 1 s61=true:=verify
set_option maxRecDepth 100000 in
lemma h537:f 9 1 s62=true:=verify
set_option maxRecDepth 100000 in
lemma h538:f 9 1 s63=true:=verify
def l539:Cv:=b 8 s64
def l540:Cv:=u 8 s64
set_option maxRecDepth 100000 in
lemma h545:l539.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h546:l540.all (f 8 0)=true:=verify
lemma h547:f 9 1 s64=true:=fromKids (k:=6) (nu:=1) s64 l539 l540 (by decide +kernel) rfl rfl h545 h546
set_option maxRecDepth 100000 in
lemma h548:f 9 1 s65=true:=verify
def l549:Cv:=b 8 s66
def l550:Cv:=u 8 s66
set_option maxRecDepth 100000 in
lemma h563:l549.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h564:l550.all (f 8 0)=true:=verify
lemma h565:f 9 1 s66=true:=fromKids (k:=6) (nu:=1) s66 l549 l550 (by decide +kernel) rfl rfl h563 h564
set_option maxRecDepth 100000 in
lemma h566:f 9 1 s67=true:=verify
set_option maxRecDepth 100000 in
lemma h567:f 9 1 s68=true:=verify
set_option maxRecDepth 100000 in
lemma h568:f 9 1 s69=true:=verify
set_option maxRecDepth 100000 in
lemma h569:f 9 1 s70=true:=verify
set_option maxRecDepth 100000 in
lemma h570:f 9 1 s71=true:=verify
def l571:Cv:=b 8 s72
def l572:Cv:=u 8 s72
set_option maxRecDepth 100000 in
lemma h573:l571.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h574:l572.all (f 8 0)=true:=verify
lemma h575:f 9 1 s72=true:=fromKids (k:=6) (nu:=1) s72 l571 l572 (by decide +kernel) rfl rfl h573 h574
def l576:Cv:=b 8 s73
def l577:Cv:=u 8 s73
set_option maxRecDepth 100000 in
lemma h582:l576.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h583:l577.all (f 8 0)=true:=verify
lemma h584:f 9 1 s73=true:=fromKids (k:=6) (nu:=1) s73 l576 l577 (by decide +kernel) rfl rfl h582 h583
set_option maxRecDepth 100000 in
lemma h585:f 9 1 s74=true:=verify
set_option maxRecDepth 100000 in
lemma h586:f 9 1 s75=true:=verify
set_option maxRecDepth 100000 in
lemma h587:f 9 1 s76=true:=verify
set_option maxRecDepth 100000 in
lemma h588:f 9 1 s77=true:=verify
set_option maxRecDepth 100000 in
lemma h589:f 9 1 s78=true:=verify
set_option maxRecDepth 100000 in
lemma h590:f 9 1 s79=true:=verify
set_option maxRecDepth 100000 in
lemma h591:f 9 1 s80=true:=verify
set_option maxRecDepth 100000 in
lemma h592:f 9 0 s81=true:=verify
set_option maxRecDepth 100000 in
lemma h593:f 9 0 s82=true:=verify
set_option maxRecDepth 100000 in
lemma h594:f 9 0 s83=true:=verify
set_option maxRecDepth 100000 in
lemma h595:f 9 0 s84=true:=verify
set_option maxRecDepth 100000 in
lemma h596:f 9 0 s85=true:=verify
set_option maxRecDepth 100000 in
lemma h597:f 9 0 s86=true:=verify
set_option maxRecDepth 100000 in
lemma h598:f 9 0 s87=true:=verify
set_option maxRecDepth 100000 in
lemma h599:f 9 0 s88=true:=verify
set_option maxRecDepth 100000 in
lemma h600:f 9 0 s89=true:=verify
set_option maxRecDepth 100000 in
lemma h601:f 9 0 s90=true:=verify
set_option maxRecDepth 100000 in
lemma h602:f 9 0 s91=true:=verify
set_option maxRecDepth 100000 in
lemma h603:f 9 0 s92=true:=verify
set_option maxRecDepth 100000 in
lemma h604:f 9 0 s93=true:=verify
def binChildren:Cv:=[s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80]
lemma hbinChildren:binChildren.all (f 9 1)=true:=(rejectCons h8 (rejectCons h13 (rejectCons h14 (rejectCons h23 (rejectCons h40 (rejectCons h41 (rejectCons h42 (rejectCons h43 (rejectCons h44 (rejectCons h53 (rejectCons h54 (rejectCons h132 (rejectCons h149 (rejectCons h166 (rejectCons h167 (rejectCons h176 (rejectCons h177 (rejectCons h186 (rejectCons h187 (rejectCons h196 (rejectCons h197 (rejectCons h214 (rejectCons h231 (rejectCons h232 (rejectCons h233 (rejectCons h234 (rejectCons h235 (rejectCons h244 (rejectCons h245 (rejectCons h262 (rejectCons h263 (rejectCons h272 (rejectCons h273 (rejectCons h306 (rejectCons h315 (rejectCons h324 (rejectCons h325 (rejectCons h342 (rejectCons h351 (rejectCons h360 (rejectCons h361 (rejectCons h362 (rejectCons h363 (rejectCons h364 (rejectCons h373 (rejectCons h374 (rejectCons h431 (rejectCons h448 (rejectCons h465 (rejectCons h466 (rejectCons h475 (rejectCons h476 (rejectCons h485 (rejectCons h486 (rejectCons h515 (rejectCons h516 (rejectCons h525 (rejectCons h526 (rejectCons h535 (rejectCons h536 (rejectCons h537 (rejectCons h538 (rejectCons h547 (rejectCons h548 (rejectCons h565 (rejectCons h566 (rejectCons h567 (rejectCons h568 (rejectCons h569 (rejectCons h570 (rejectCons h575 (rejectCons h584 (rejectCons h585 (rejectCons h586 (rejectCons h587 (rejectCons h588 (rejectCons h589 (rejectCons h590 (rejectCons h591 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def unChildren:Cv:=[s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93]
lemma hunChildren:unChildren.all (f 9 0)=true:=(rejectCons h592 (rejectCons h593 (rejectCons h594 (rejectCons h595 (rejectCons h596 (rejectCons h597 (rejectCons h598 (rejectCons h599 (rejectCons h600 (rejectCons h601 (rejectCons h602 (rejectCons h603 (rejectCons h604 (by rfl))))))))))))))
lemma checked:f 10 1 s0=true:=fromKids (k:=7) (nu:=1) s0 binChildren unChildren (by decide +kernel) (by decide +kernel) (by decide +kernel) hbinChildren hunChildren
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootStep (deps:∀ j ∈ ([(Z10,8)]:Cp),BankLB1 j.1 1431 (j.2-1)):RF1 Z7 1431 10 1431:=by
 apply certifyRoots mask2 32 34 [(Z10,8)] [s0]
 · exact checkNodeA_mk (by decide +kernel)
 · decide +kernel
 · exact oneTrue checked
 · exact deps
end PEqualNP.Outside.V_meta_124611__k14_aux.T1983_1431
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Minor1983
lemma b0:BankLB1 Z11 1287 8:=moveBank [(24,12),(28,14),(10,8),(4,2),(16,26)] (by decide +kernel) short5_15
set_option maxRecDepth 100000 in
lemma b1:BankLB1 Z20 1413 8:=
 bankCert mask4 32 32 [(Z27,8)] (by decide +kernel) (ball_cons (restrictPool (m:=Z27) (a:=1413) (b:=1285) (k:=7) reuseBank39 (by decide +kernel)) ball_nil)
set_option maxRecDepth 100000 in
lemma b2:BankLB1 Z25 1421 9:=
 bankCert mask9 32 32 [(Z20,9)] (by decide +kernel) (ball_cons (restrictPool (m:=Z20) (a:=1421) (b:=1413) (k:=8) b1 (by decide +kernel)) ball_nil)
lemma b3:BankLB1 460173312 1676 7:=moveBank [(24,33),(27,3),(28,9),(25,15),(12,31),(25,1),(16,7),(18,34),(21,4),(22,10),(19,16)] (by decide +kernel) Minor4063.t8
set_option maxRecDepth 100000 in
lemma b4:BankLB1 443129856 1676 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b5:BankLB1 443131520 1678 7:=
 bankCert mask4 32 33 [(443129856,6)] (by decide +kernel) (ball_cons (restrictPool (m:=443129856) (a:=1678) (b:=1676) (k:=5) b4 (by decide +kernel)) ball_nil)
set_option maxRecDepth 100000 in
lemma b6:BankLB1 187478720 654 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
lemma b7:BankLB1 323826880 1166 6:=moveBank [(18,12),(19,13),(28,27),(10,9),(22,15),(16,21)] (by decide +kernel) b6
set_option maxRecDepth 100000 in
lemma b8:BankLB1 453097152 1670 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
lemma b9:BankLB1 460064448 1674 6:=moveBank [(28,27),(18,12),(22,15),(21,16),(19,13),(10,9)] (by decide +kernel) b8
set_option maxRecDepth 100000 in
lemma b10:BankLB1 426088000 1550 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b11:BankLB1 51130560 142 5:=
 bankCert 4095 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b12:BankLB1 184595136 646 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b13:BankLB1 187433664 650 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma b14:BankLB1 318846144 1158 5:=moveBank [(12,18),(13,19),(28,27),(10,9),(16,21)] (by decide +kernel) b13
lemma b15:BankLB1 323749056 1162 5:=moveBank [(18,12),(19,13),(28,27),(10,9),(22,15)] (by decide +kernel) b12
lemma b16:BankLB1 426086400 1548 5:=moveBank [(24,33),(12,31),(18,32),(15,25),(21,26),(28,9),(16,7),(22,8)] (by decide +kernel) Minor4063.t3
set_option maxRecDepth 100000 in
lemma b17:BankLB1 452986560 1666 5:=
 bankCert 4095 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b18:BankLB1 50344128 134 4:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
lemma b19:BankLB1 51118272 138 4:=moveBank [(18,12),(19,13)] (by decide +kernel) b18
set_option maxRecDepth 100000 in
lemma b20:BankLB1 184550080 642 4:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
lemma b21:BankLB1 318768320 1154 4:=moveBank [(28,27),(10,9)] (by decide +kernel) b20
set_option maxRecDepth 100000 in
lemma b22:BankLB1 460175040 1678 9:=
 bankCert mask2 mask8 0x9249248e38e38e38e28a28a2861 [(460173312,8),(443131520,8),(187478720,7),(323826880,7),(453097152,7),(460064448,7),(426088000,7),(51130560,6),(184595136,6),(187433664,6),(318846144,6),(323749056,6),(426086400,6),(452986560,6),(50344128,5),(51118272,5),(184550080,5),(318768320,5)] (by decide +kernel) (ball_cons (restrictPool (m:=460173312) (a:=1678) (b:=1676) (k:=7) b3 (by decide +kernel)) (ball_cons b5 (ball_cons (restrictPool (m:=187478720) (a:=1678) (b:=654) (k:=6) b6 (by decide +kernel)) (ball_cons (restrictPool (m:=323826880) (a:=1678) (b:=1166) (k:=6) b7 (by decide +kernel)) (ball_cons (restrictPool (m:=453097152) (a:=1678) (b:=1670) (k:=6) b8 (by decide +kernel)) (ball_cons (restrictPool (m:=460064448) (a:=1678) (b:=1674) (k:=6) b9 (by decide +kernel)) (ball_cons (restrictPool (m:=426088000) (a:=1678) (b:=1550) (k:=6) b10 (by decide +kernel)) (ball_cons (restrictPool (m:=51130560) (a:=1678) (b:=142) (k:=5) b11 (by decide +kernel)) (ball_cons (restrictPool (m:=184595136) (a:=1678) (b:=646) (k:=5) b12 (by decide +kernel)) (ball_cons (restrictPool (m:=187433664) (a:=1678) (b:=650) (k:=5) b13 (by decide +kernel)) (ball_cons (restrictPool (m:=318846144) (a:=1678) (b:=1158) (k:=5) b14 (by decide +kernel)) (ball_cons (restrictPool (m:=323749056) (a:=1678) (b:=1162) (k:=5) b15 (by decide +kernel)) (ball_cons (restrictPool (m:=426086400) (a:=1678) (b:=1548) (k:=5) b16 (by decide +kernel)) (ball_cons (restrictPool (m:=452986560) (a:=1678) (b:=1666) (k:=5) b17 (by decide +kernel)) (ball_cons (restrictPool (m:=50344128) (a:=1678) (b:=134) (k:=4) b18 (by decide +kernel)) (ball_cons (restrictPool (m:=51118272) (a:=1678) (b:=138) (k:=4) b19 (by decide +kernel)) (ball_cons (restrictPool (m:=184550080) (a:=1678) (b:=642) (k:=4) b20 (by decide +kernel)) (ball_cons (restrictPool (m:=318768320) (a:=1678) (b:=1154) (k:=4) b21 (by decide +kernel)) ball_nil))))))))))))))))))
set_option maxRecDepth 100000 in
lemma b23:BankLB1 Z30 1677 8:=
 bankCert mask2 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b24:BankLB1 Z32 1675 8:=
 bankCert mask9 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b25:BankLB1 443131546 1679 8:=
 bankCert mask7 32 32 [(443131520,8)] (by decide +kernel) (ball_cons (restrictPool (m:=443131520) (a:=1679) (b:=1678) (k:=7) b5 (by decide +kernel)) ball_nil)
lemma b26:BankLB1 4456465 1033 3:=moveBank [(0,22),(4,18)] (by decide +kernel) reuseBank15
set_option maxRecDepth 100000 in
lemma b27:BankLB1 4981971 1163 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b28:BankLB1 6656025 1549 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b29:BankLB1 7190235 1679 8:=
 bankCert mask2 133152 141476 [(4456465,4),(4981971,6),(6656025,6)] (by decide +kernel) (ball_cons (restrictPool (m:=4456465) (a:=1679) (b:=1033) (k:=3) b26 (by decide +kernel)) (ball_cons (restrictPool (m:=4981971) (a:=1679) (b:=1163) (k:=5) b27 (by decide +kernel)) (ball_cons (restrictPool (m:=6656025) (a:=1679) (b:=1549) (k:=5) b28 (by decide +kernel)) ball_nil)))
set_option maxRecDepth 100000 in
lemma b30:BankLB1 187478731 655 7:=
 bankCert 0xffffffffffffff 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b31:BankLB1 Z29 1167 7:=
 bankCert 0xffffffffffffff 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b32:BankLB1 426088025 1551 7:=
 bankCert mask7 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b33:BankLB1 453097179 1671 7:=
 bankCert mask9 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b34:BankLB1 443129882 1677 7:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b35:BankLB1 323825683 1165 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b36:BankLB1 Z26 1549 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
lemma b37:BankLB1 453095451 1669 6:=moveBank [(25,28),(13,16),(0,6),(3,9),(1,10),(4,7)] (by decide +kernel) b8
set_option maxRecDepth 100000 in
lemma b38:BankLB1 Z24 1679 10:=
 bankCert mask11 mask8 0x8e38e38e38a28a28a28618a1860 [(460175040,10),(Z30,9),(Z32,9),(460173312,8),(443131546,9),(7190235,9),(187478731,8),(Z29,8),(426088025,8),(453097179,8),(443131520,8),(443129882,8),(187478720,7),(323825683,7),(323826880,7),(Z26,7),(453095451,7),(453097152,7)] (by decide +kernel) (ball_cons (restrictPool (m:=460175040) (a:=1679) (b:=1678) (k:=9) b22 (by decide +kernel)) (ball_cons (restrictPool (m:=Z30) (a:=1679) (b:=1677) (k:=8) b23 (by decide +kernel)) (ball_cons (restrictPool (m:=Z32) (a:=1679) (b:=1675) (k:=8) b24 (by decide +kernel)) (ball_cons (restrictPool (m:=460173312) (a:=1679) (b:=1676) (k:=7) b3 (by decide +kernel)) (ball_cons b25 (ball_cons b29 (ball_cons (restrictPool (m:=187478731) (a:=1679) (b:=655) (k:=7) b30 (by decide +kernel)) (ball_cons (restrictPool (m:=Z29) (a:=1679) (b:=1167) (k:=7) b31 (by decide +kernel)) (ball_cons (restrictPool (m:=426088025) (a:=1679) (b:=1551) (k:=7) b32 (by decide +kernel)) (ball_cons (restrictPool (m:=453097179) (a:=1679) (b:=1671) (k:=7) b33 (by decide +kernel)) (ball_cons (restrictPool (m:=443131520) (a:=1679) (b:=1678) (k:=7) b5 (by decide +kernel)) (ball_cons (restrictPool (m:=443129882) (a:=1679) (b:=1677) (k:=7) b34 (by decide +kernel)) (ball_cons (restrictPool (m:=187478720) (a:=1679) (b:=654) (k:=6) b6 (by decide +kernel)) (ball_cons (restrictPool (m:=323825683) (a:=1679) (b:=1165) (k:=6) b35 (by decide +kernel)) (ball_cons (restrictPool (m:=323826880) (a:=1679) (b:=1166) (k:=6) b7 (by decide +kernel)) (ball_cons (restrictPool (m:=Z26) (a:=1679) (b:=1549) (k:=6) b36 (by decide +kernel)) (ball_cons (restrictPool (m:=453095451) (a:=1679) (b:=1669) (k:=6) b37 (by decide +kernel)) (ball_cons (restrictPool (m:=453097152) (a:=1679) (b:=1670) (k:=6) b8 (by decide +kernel)) ball_nil))))))))))))))))))
set_option maxRecDepth 100000 in
lemma b39:BankLB1 117469632 390 6:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b40:BankLB1 Z19 1804 7:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b41:BankLB1 460175040 1678 8:=
 bankCert mask2 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b42:BankLB1 528349120 1934 10:=
 bankCert mask10 133152 137379 [(117469632,7),(Z19,8),(460175040,9)] (by decide +kernel) (ball_cons (restrictPool (m:=117469632) (a:=1934) (b:=390) (k:=6) b39 (by decide +kernel)) (ball_cons (restrictPool (m:=Z19) (a:=1934) (b:=1804) (k:=7) b40 (by decide +kernel)) (ball_cons (restrictPool (m:=460175040) (a:=1934) (b:=1678) (k:=8) b41 (by decide +kernel)) ball_nil)))
set_option maxRecDepth 100000 in
lemma b43:BankLB1 Z32 1691 8:=
 bankCert mask9 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b44:BankLB1 494262080 1806 8:=
 bankCert mask1 32 32 [(Z19,8)] (by decide +kernel) (ball_cons (restrictPool (m:=Z19) (a:=1806) (b:=1804) (k:=7) b40 (by decide +kernel)) ball_nil)
lemma b45:BankLB1 Z10 391 8:=moveBank [(24,12),(0,6),(25,14),(1,8),(7,2),(13,26)] (by decide +kernel) short5_5
set_option maxRecDepth 100000 in
lemma b46:BankLB1 Z14 1813 9:=
 bankCert mask1 32 33 [(5591061,8)] (by decide +kernel) (ball_cons (restrictPool (m:=5591061) (a:=1813) (b:=1285) (k:=7) reuseBank40 (by decide +kernel)) ball_nil)
set_option maxRecDepth 100000 in
lemma b47:BankLB1 Z10 407 7:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b48:BankLB1 95703 1415 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b49:BankLB1 385971648 1430 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b50:BankLB1 Z28 1427 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b51:BankLB1 Z20 1429 6:=
 bankCert mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b52:BankLB1 Z22 1175 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b53:BankLB1 Z11 1303 6:=
 bankCert mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b54:BankLB1 Z33 1425 5:=
 bankCert 65535 0 0 [] (by decide +kernel) ball_nil
lemma b55:BankLB1 29127 391 5:=moveBank [(12,18),(14,22),(13,19),(8,10),(2,4)] (by decide +kernel) b27
lemma b56:BankLB1 117440967 403 5:=moveBank [(24,12),(25,14),(26,13),(0,6),(1,8),(2,7)] (by decide +kernel) b55
lemma b57:BankLB1 117469191 405 5:=moveBank [(24,12),(25,15),(26,16),(1,3),(2,4),(24,18),(13,21),(14,22)] (by decide +kernel) b28
lemma b58:BankLB1 117469632 406 5:=moveBank [(12,24),(14,25),(13,26),(6,0),(8,1),(7,2)] (by decide +kernel) b57
set_option maxRecDepth 100000 in
lemma b59:BankLB1 Z12 1171 5:=
 bankCert 262143 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b60:BankLB1 Z27 1301 5:=
 bankCert 262143 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b61:BankLB1 87381 1287 5:=
 bankCert mask3 0 0 [] (by decide +kernel) ball_nil
lemma b62:BankLB1 352322901 1299 5:=moveBank [(4,2),(24,12),(28,14),(26,16),(10,8)] (by decide +kernel) b61
set_option maxRecDepth 100000 in
lemma b63:BankLB1 86037 1285 4:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b64:BankLB1 318767123 1169 4:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma b65:BankLB1 Z7 1431 9:=
 bankCert mask2 mask8 0x9248e38e38e38e38e28a28a28a1 [(Z10,8),(95703,7),(385971648,7),(Z28,7),(Z20,7),(Z22,7),(Z11,7),(Z33,6),(29127,6),(117440967,6),(117469191,6),(117469632,6),(Z12,6),(Z27,6),(87381,6),(352322901,6),(86037,5),(318767123,5)] (by decide +kernel) (ball_cons (restrictPool (m:=Z10) (a:=1431) (b:=407) (k:=7) b47 (by decide +kernel)) (ball_cons (restrictPool (m:=95703) (a:=1431) (b:=1415) (k:=6) b48 (by decide +kernel)) (ball_cons (restrictPool (m:=385971648) (a:=1431) (b:=1430) (k:=6) b49 (by decide +kernel)) (ball_cons (restrictPool (m:=Z28) (a:=1431) (b:=1427) (k:=6) b50 (by decide +kernel)) (ball_cons (restrictPool (m:=Z20) (a:=1431) (b:=1429) (k:=6) b51 (by decide +kernel)) (ball_cons (restrictPool (m:=Z22) (a:=1431) (b:=1175) (k:=6) b52 (by decide +kernel)) (ball_cons (restrictPool (m:=Z11) (a:=1431) (b:=1303) (k:=6) b53 (by decide +kernel)) (ball_cons (restrictPool (m:=Z33) (a:=1431) (b:=1425) (k:=5) b54 (by decide +kernel)) (ball_cons (restrictPool (m:=29127) (a:=1431) (b:=391) (k:=5) b55 (by decide +kernel)) (ball_cons (restrictPool (m:=117440967) (a:=1431) (b:=403) (k:=5) b56 (by decide +kernel)) (ball_cons (restrictPool (m:=117469191) (a:=1431) (b:=405) (k:=5) b57 (by decide +kernel)) (ball_cons (restrictPool (m:=117469632) (a:=1431) (b:=406) (k:=5) b58 (by decide +kernel)) (ball_cons (restrictPool (m:=Z12) (a:=1431) (b:=1171) (k:=5) b59 (by decide +kernel)) (ball_cons (restrictPool (m:=Z27) (a:=1431) (b:=1301) (k:=5) b60 (by decide +kernel)) (ball_cons (restrictPool (m:=87381) (a:=1431) (b:=1287) (k:=5) b61 (by decide +kernel)) (ball_cons (restrictPool (m:=352322901) (a:=1431) (b:=1299) (k:=5) b62 (by decide +kernel)) (ball_cons (restrictPool (m:=86037) (a:=1431) (b:=1285) (k:=4) b63 (by decide +kernel)) (ball_cons (restrictPool (m:=318767123) (a:=1431) (b:=1169) (k:=4) b64 (by decide +kernel)) ball_nil))))))))))))))))))
lemma hard1935:RF1 Z1 1935 12 1935:=Q1983_1935.rootStep (ball_cons (restrictPool (m:=Z11) (a:=1935) (b:=1287) (k:=8) b0 (by decide +kernel)) (ball_cons (restrictPool (m:=Z25) (a:=1935) (b:=1421) (k:=9) b2 (by decide +kernel)) (ball_cons (restrictPool (m:=Z24) (a:=1935) (b:=1679) (k:=10) b38 (by decide +kernel)) (ball_cons (restrictPool (m:=528349120) (a:=1935) (b:=1934) (k:=10) b42 (by decide +kernel)) (ball_cons (restrictPool (m:=Z32) (a:=1935) (b:=1691) (k:=8) b43 (by decide +kernel)) (ball_cons (restrictPool (m:=494262080) (a:=1935) (b:=1806) (k:=8) b44 (by decide +kernel)) (ball_cons (restrictPool (m:=Z10) (a:=1935) (b:=391) (k:=8) b45 (by decide +kernel)) ball_nil)))))))
lemma slice1943:RF1 Z14 1813 10 1813:=T1983_1813.rootStep (ball_cons (restrictPool (m:=5591061) (a:=1813) (b:=1285) (k:=7) reuseBank40 (by decide +kernel)) ball_nil)
lemma hard1943:RF1 Z1 1943 12 1943:=exactCut611 (m:=Z14) (b:=1813) (h:=10) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) b46 slice1943
lemma slice1951:RF1 Z7 1431 10 1431:=T1983_1431.rootStep (ball_cons (restrictPool (m:=Z10) (a:=1431) (b:=407) (k:=7) b47 (by decide +kernel)) ball_nil)
lemma hard1951:RF1 Z1 1951 12 1951:=exactCut611 (m:=Z7) (b:=1431) (h:=10) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) b65 slice1951
def roots:Cr:=[1935,1943,1947,1949,1950,1951]
private def splitPlan:SupportProof.Plan:=(.split Z21 1823 128 (.dead 6 7) (.split Z9 1695 384 (.dead 0 2) (.split Z4 1439 896 (.dead 12 15) (.split Z2 927 1920 (.dead 0 4) (.split 63 1950 1921 (.split 4032 1948 1922 (.dead 1 7) (.split 258048 1946 1926 (.dead 0 12) (.split Z6 1942 1934 (.dead 0 18) (.split Z3 1934 1950 (.dead 0 24) .known)))) (.split 4032 1949 1923 (.split 258048 1945 1925 (.dead 6 12) (.split Z6 1941 1933 (.dead 6 18) (.split Z3 1933 1949 (.dead 6 24) .known))) (.split 258048 1947 1927 (.split Z6 1939 1931 (.dead 14 20) (.split Z3 1931 1947 (.dead 13 25) .known)) (.split Z6 1943 1935 (.split Z3 1927 1943 (.dead 19 25) .known) (.split Z3 1935 1951 .known .known)))))))))
set_option maxRecDepth 100000 in
private lemma covered:SupportProof.check Z1 roots 1951 0 splitPlan=true:=verify
lemma allRoots:SupportProof.Banks Z1 12 roots:=
 ⟨hard1935,hard1943,sub5r1947,sub5r1949,sub5r1950,hard1951,True.intro⟩
lemma global5:BankLB1 Z1 1951 12:=
 subRefute1From_of_rootFree1 (SupportProof.sound (SupportProof.available allRoots) splitPlan covered)
end PEqualNP.Outside.V_meta_124611__k14_aux.Minor1983
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma top1983:RF1 Z0 1983 13 1983:=
 cutBank (n:=Z1) (b:=1951) (q:=12) Minor1983.global5 (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma restBank2:BankLB1 40802347430 391 7:=moveBank [(35,24),(5,28),(11,27),(17,26),(31,18),(1,22),(7,21),(13,20),(32,12),(2,16),(8,15)] (by decide +kernel) Minor1983.b40
lemma restBank3:BankLB1 40802347430 407 7:=moveBank [] (by decide +kernel) restBank2
lemma restBank4:BankLB1 41439725990 403 7:=moveBank [(11,5),(29,17),(32,31),(8,1),(2,7),(26,13),(25,14)] (by decide +kernel) restBank2
lemma restBank5:BankLB1 41439725990 407 7:=moveBank [] (by decide +kernel) restBank4
lemma restBank6:BankLB1 637692326 407 7:=moveBank [(5,0),(11,6),(29,24),(17,12)] (by decide +kernel) Minor1983.b47
lemma restBank8:BankLB1 40802191782 407 5:=moveBank [(35,33),(5,3),(11,9)] (by decide +kernel) Minor4063.t9
set_option maxRecDepth 100000 in
lemma restBank9:BankLB1 41439879206 2453 5:=
 bankCert 0xffffffff 0 0 [] (by decide +kernel) ball_nil
lemma restBank10:BankLB1 41439879206 407 5:=
 restrictPool restBank9 (by decide +kernel)
lemma restBank11:BankLB1 41439881600 2454 5:=moveBank [(11,5),(29,17),(31,32),(7,2),(25,14),(13,26),(8,1)] (by decide +kernel) restBank9
lemma restBank12:BankLB1 41439881600 407 5:=
 restrictPool restBank11 (by decide +kernel)
lemma restBank13:BankLB1 158118 391 5:=moveBank [(17,12),(11,6),(5,0)] (by decide +kernel) Minor1983.b55
lemma restBank14:BankLB1 158118 407 5:=moveBank [] (by decide +kernel) restBank13
lemma restBank15:BankLB1 637536678 403 5:=moveBank [(29,24),(5,0),(11,6)] (by decide +kernel) Minor1983.b56
lemma restBank16:BankLB1 637536678 407 5:=moveBank [] (by decide +kernel) restBank15
lemma restBank17:BankLB1 637689894 405 5:=moveBank [(29,24),(5,0),(17,12)] (by decide +kernel) Minor1983.b57
lemma restBank18:BankLB1 637689894 407 5:=moveBank [] (by decide +kernel) restBank17
lemma restBank19:BankLB1 637692288 406 5:=moveBank [(17,12),(11,6),(29,24)] (by decide +kernel) Minor1983.b58
lemma restBank20:BankLB1 637692288 407 5:=moveBank [] (by decide +kernel) restBank19
set_option maxRecDepth 100000 in
lemma restBank21:BankLB1 37077649570 147 4:=
 bankCert 65535 0 0 [] (by decide +kernel) ball_nil
lemma restBank22:BankLB1 37077649570 407 4:=moveBank [] (by decide +kernel) restBank21
lemma restBank23:BankLB1 38654855460 263 4:=moveBank [(11,5),(17,29),(32,31),(8,1),(2,7),(14,25)] (by decide +kernel) restBank21
lemma restBank24:BankLB1 38654855460 407 4:=moveBank [] (by decide +kernel) restBank23
set_option maxRecDepth 100000 in
lemma restBank25:BankLB1 149796 263 4:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
lemma restBank26:BankLB1 149796 407 4:=moveBank [] (by decide +kernel) restBank25
lemma restBank27:BankLB1 570427554 147 4:=moveBank [(5,11),(29,17),(1,8),(7,2),(25,14)] (by decide +kernel) restBank25
lemma restBank28:BankLB1 570427554 407 4:=moveBank [] (by decide +kernel) restBank27
set_option maxRecDepth 100000 in
lemma restBank29:BankLB1 37077649536 146 3:=
 bankCert 255 0 0 [] (by decide +kernel) ball_nil
lemma restBank30:BankLB1 37077649536 407 3:=moveBank [] (by decide +kernel) restBank29
lemma restBank31:BankLB1 38654853156 261 3:=moveBank [(5,11),(17,29),(32,31),(2,7),(14,25)] (by decide +kernel) restBank29
lemma restBank32:BankLB1 38654853156 407 3:=moveBank [] (by decide +kernel) restBank31
lemma restBank33:BankLB1 147492 407 3:=moveBank [(5,1),(2,7),(17,4),(14,10)] (by decide +kernel) reuseBank36
lemma restBank34:BankLB1 570427520 407 3:=moveBank [(11,8),(29,26)] (by decide +kernel) reuseBank14
set_option maxRecDepth 100000 in
lemma restBank35:BankLB1 Z36 407 9:=
 subRefute1From_of_rootFree1 (certifyRoots (m:=Z36) (a:=407) (k:=9) (r:=0) mask7 mask8 0x9659659249248e38e38e38e1861 [(40802347430,8),(41439725990,8),(637692326,8),(40802191782,6),(41439879206,6),(41439881600,6),(158118,6),(637536678,6),(637689894,6),(637692288,6),(37077649570,5),(38654855460,5),(149796,5),(570427554,5),(37077649536,4),(38654853156,4),(147492,4),(570427520,4)] PrestBank35.l0 (checkNodeA_mk (by decide +kernel)) rfl PrestBank35.h18 (ball_cons restBank3 (ball_cons restBank5 (ball_cons restBank6 (ball_cons restBank8 (ball_cons restBank10 (ball_cons restBank12 (ball_cons restBank14 (ball_cons restBank16 (ball_cons restBank18 (ball_cons restBank20 (ball_cons restBank22 (ball_cons restBank24 (ball_cons restBank26 (ball_cons restBank28 (ball_cons restBank30 (ball_cons restBank32 (ball_cons restBank33 (ball_cons restBank34 ball_nil)))))))))))))))))))
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma a1951b1:BankLB1 Z13 1431 8:=moveBank [] (by decide +kernel) Minor4063.t19
lemma a1951b36:BankLB1 7633662407 1431 9:=
 moveBank [(0,5),(6,11),(24,29),(12,17),(30,35)] (by decide +kernel) restBank35
lemma a1951b37:BankLB1 Z18 391 7:=moveBank [(30,35),(0,5),(6,11),(12,17)] (by decide +kernel) restBank2
lemma a1951b38:BankLB1 Z18 1431 7:=moveBank [] (by decide +kernel) a1951b37
set_option maxRecDepth 100000 in
lemma a1951b39:BankLB1 22900985877 1301 6:=
 bankCert 0x7ffffff 0 0 [] (by decide +kernel) ball_nil
lemma a1951b40:BankLB1 22900985877 1431 6:=moveBank [] (by decide +kernel) a1951b39
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Moving1951
open MovingBank
set_option maxRecDepth 100000 in
def c1:{b:Bank // Good b}:=⟨⟨318768339,7,[1216,33554562,268436496,318767104]⟩,fromBank reuseBank43 [1216,33554562,268436496,318767104] (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c2:{b:Bank // Good b}:=⟨⟨20719862995,8,[19,1216,318767104,2181038210,17448305680]⟩,fromBank Minor4063.t19 [19,1216,318767104,2181038210,17448305680] (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c3:{b:Bank // Good b}:=⟨⟨22900985877,6,[21,86016,352321536,4362092548,17448370192]⟩,fromBank a1951b39 [21,86016,352321536,4362092548,17448370192] (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c4:{b:Bank // Good b}:=⟨⟨50332103,5,[7,448,33554562,50331908]⟩,fromPattern ⟨50332103,5,[7,448,33554562,50331908]⟩ [(0,4),(1,6),(2,5),(1,8),(7,10),(1,9),(24,1),(25,3)] (care:=1914) (val:=856) FourBank.c1914_856_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c5:{b:Bank // Good b}:=⟨⟨2181038535,5,[7,448,33554692,2181038210]⟩,fromPattern ⟨2181038535,5,[7,448,33554692,2181038210]⟩ [(0,8),(1,9),(2,10),(6,4),(7,5),(0,6),(25,3),(31,1)] (care:=1914) (val:=856) FourBank.c1914_856_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c6:{b:Bank // Good b}:=⟨⟨20935,5,[7,448,16644,20610]⟩,fromPattern ⟨20935,5,[7,448,16644,20610]⟩ [(0,8),(1,9),(2,10),(6,4),(7,5),(0,6),(12,1),(14,3)] (care:=1914) (val:=856) FourBank.c1914_856_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c7:{b:Bank // Good b}:=⟨⟨1073743059,5,[19,130,1040,1216]⟩,fromPattern ⟨1073743059,5,[19,130,1040,1216]⟩ [(0,1),(0,9),(4,5),(6,2),(7,10),(7,6),(30,0)] (care:=1639) (val:=582) FourBank.c1639_582_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c8:{b:Bank // Good b}:=⟨⟨1124073665,6,[192,33554560,50331649,50331840]⟩,fromPattern ⟨1124073665,6,[192,33554560,50331649,50331840]⟩ [(0,4),(6,9),(7,11),(24,5),(25,7),(30,0)] (care:=2737) (val:=656) FourBank.c2737_656_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c9:{b:Bank // Good b}:=⟨⟨1073742279,6,[7,130,260,450]⟩,fromPattern ⟨1073742279,6,[7,130,260,450]⟩ [(0,2),(1,7),(0,10),(6,1),(6,5),(8,9),(30,0)] (care:=1703) (val:=646) FourBank.c1703_646_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c10:{b:Bank // Good b}:=⟨⟨1073743059,6,[19,130,1040,1218]⟩,fromPattern ⟨1073743059,6,[19,130,1040,1218]⟩ [(0,2),(1,7),(4,10),(6,1),(6,5),(4,9),(30,0)] (care:=1703) (val:=646) FourBank.c1703_646_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c11:{b:Bank // Good b}:=⟨⟨1073742279,6,[130,260,263,448]⟩,fromPattern ⟨1073742279,6,[130,260,263,448]⟩ [(0,1),(0,9),(2,5),(6,2),(7,10),(8,7),(30,0)] (care:=1703) (val:=646) FourBank.c1703_646_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c12:{b:Bank // Good b}:=⟨⟨1073742995,6,[19,130,1152,1170]⟩,fromPattern ⟨1073742995,6,[19,130,1152,1170]⟩ [(0,4),(1,7),(0,5),(1,11),(10,9),(30,0)] (care:=2737) (val:=656) FourBank.c2737_656_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c13:{b:Bank // Good b}:=⟨⟨1107296453,6,[5,33554436,33554565,33554624]⟩,fromPattern ⟨1107296453,6,[5,33554436,33554565,33554624]⟩ [(0,9),(2,11),(6,4),(7,5),(25,7),(30,0)] (care:=2737) (val:=656) FourBank.c2737_656_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c14:{b:Bank // Good b}:=⟨⟨1073766407,6,[7,8194,24576,24582]⟩,fromPattern ⟨1073766407,6,[7,8194,24576,24582]⟩ [(0,4),(1,7),(2,5),(13,11),(14,9),(30,0)] (care:=2737) (val:=656) FourBank.c2737_656_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c15:{b:Bank // Good b}:=⟨⟨1342197781,5,[21,16388,268435456,268455952]⟩,fromPattern ⟨1342197781,5,[21,16388,268435456,268455952]⟩ [(0,2),(0,6),(4,3),(12,1),(14,5),(28,9),(30,0)] (care:=623) (val:=548) FourBank.c623_548_5 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c16:{b:Bank // Good b}:=⟨⟨1073742995,6,[19,130,1154,1170]⟩,fromPattern ⟨1073742995,6,[19,130,1154,1170]⟩ [(0,8),(1,15),(4,9),(10,3),(30,0)] (care:=33673) (val:=33032) FourBank.c33673_33032_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c17:{b:Bank // Good b}:=⟨⟨1073766407,6,[7,8194,24578,24582]⟩,fromPattern ⟨1073766407,6,[7,8194,24578,24582]⟩ [(0,8),(1,15),(2,9),(13,7),(14,3),(30,0)] (care:=33673) (val:=33032) FourBank.c33673_33032_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c18:{b:Bank // Good b}:=⟨⟨4294988231,7,[7,130,455,20480,4294983940]⟩,fromFive ⟨4294988231,7,[7,130,455,20480,4294983940]⟩ [(0,6),(1,14),(2,7),(0,2),(0,10),(8,3),(12,16),(1,17),(32,1)] (care:=214222) (val:=147532) FiveBank.c214222_147532_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c19:{b:Bank // Good b}:=⟨⟨17532211221,7,[21,20501,67125252,352321536,17448304656]⟩,fromFive ⟨17532211221,7,[21,20501,67125252,352321536,17448304656]⟩ [(0,12),(2,13),(4,14),(0,4),(0,5),(24,16),(26,17),(28,18),(34,2)] (care:=487476) (val:=266272) FiveBank.c487476_266272_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c20:{b:Bank // Good b}:=⟨⟨21827178517,7,[21,20480,352321557,4362092548,17448304656]⟩,fromFive ⟨21827178517,7,[21,20480,352321557,4362092548,17448304656]⟩ [(0,6),(2,7),(4,14),(12,16),(4,17),(24,2),(26,3),(28,10),(32,1),(34,8)] (care:=214478) (val:=132160) FiveBank.c214478_132160_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c21:{b:Bank // Good b}:=⟨⟨5368730837,7,[21,128,1216,21520,4294983684]⟩,fromFive ⟨5368730837,7,[21,128,1216,21520,4294983684]⟩ [(0,8),(2,12),(4,10),(6,1),(7,17),(4,3),(14,6),(30,0),(32,4)] (care:=136543) (val:=330) FiveBank.c136543_330_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c22:{b:Bank // Good b}:=⟨⟨5368730055,7,[7,130,448,20610,4294983940]⟩,fromFive ⟨5368730055,7,[7,130,448,20610,4294983940]⟩ [(0,4),(1,13),(2,20),(6,2),(7,11),(8,18),(12,1),(14,17),(30,0),(32,16)] (care:=1517591) (val:=401428) FiveBank.c1517591_401428_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c23:{b:Bank // Good b}:=⟨⟨18572379345,7,[17,1216,33554560,318767104,17448305680]⟩,fromFive ⟨18572379345,7,[17,1216,33554560,318767104,17448305680]⟩ [(0,16),(4,17),(6,8),(7,10),(7,9),(24,4),(25,6),(28,5),(30,0),(34,1)] (care:=198515) (val:=66400) FiveBank.c198515_66400_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c24:{b:Bank // Good b}:=⟨⟨4294987989,7,[21,128,192,20496,4294983876]⟩,fromFive ⟨4294987989,7,[21,128,192,20496,4294983876]⟩ [(0,16),(2,17),(4,18),(6,5),(7,13),(12,2),(14,3),(32,1)] (care:=466990) (val:=65576) FiveBank.c466990_65576_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c25:{b:Bank // Good b}:=⟨⟨5368730053,6,[5,128,448,20608,4294983940]⟩,fromFive ⟨5368730053,6,[5,128,448,20608,4294983940]⟩ [(0,16),(2,17),(6,2),(7,14),(8,3),(12,4),(7,5),(30,0),(32,1)] (care:=213055) (val:=65580) FiveBank.c213055_65580_6 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c26:{b:Bank // Good b}:=⟨⟨17465083029,7,[21,128,1152,285212676,17448305808]⟩,fromFive ⟨17465083029,7,[21,128,1152,285212676,17448305808]⟩ [(0,16),(2,18),(4,17),(7,13),(10,5),(24,2),(28,3),(34,1)] (care:=466990) (val:=65576) FiveBank.c466990_65576_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c27:{b:Bank // Good b}:=⟨⟨1073758663,7,[7,130,450,16514,16644]⟩,fromFive ⟨1073758663,7,[7,130,450,16514,16644]⟩ [(0,4),(1,15),(2,20),(6,1),(7,11),(8,17),(14,18),(30,0)] (care:=1476627) (val:=426002) FiveBank.c1476627_426002_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c28:{b:Bank // Good b}:=⟨⟨5368730055,7,[7,130,448,20480,4294983940]⟩,fromFive ⟨5368730055,7,[7,130,448,20480,4294983940]⟩ [(0,4),(1,6),(2,5),(1,8),(7,10),(1,9),(12,16),(14,17),(30,0),(32,1)] (care:=198515) (val:=131920) FiveBank.c198515_131920_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c29:{b:Bank // Good b}:=⟨⟨7549747655,7,[7,448,2181038210,4328521988]⟩,fromFive ⟨7549747655,7,[7,448,2181038210,4328521988]⟩ [(0,16),(1,19),(2,20),(6,8),(7,11),(6,12),(25,7),(30,0),(31,3),(32,4)] (care:=1644953) (val:=594304) FiveBank.c1644953_594304_7 (by decide +kernel)⟩
set_option maxRecDepth 100000 in
def c30:{b:Bank // Good b}:=⟨⟨18538824917,7,[21,128,1216,285212676,17448305680]⟩,fromFive ⟨18538824917,7,[21,128,1216,285212676,17448305680]⟩ [(0,8),(2,12),(4,10),(6,1),(7,17),(4,3),(24,4),(28,6),(30,0),(34,2)] (care:=136543) (val:=330) FiveBank.c136543_330_7 (by decide +kernel)⟩
def pick:Nat → Option {b:Bank // Good b}
 | 1 => some c1
 | 2 => some c2
 | 3 => some c3
 | 4 => some c4
 | 5 => some c5
 | 6 => some c6
 | 7 => some c7
 | 8 => some c8
 | 9 => some c9
 | 10 => some c10
 | 11 => some c11
 | 12 => some c12
 | 13 => some c13
 | 14 => some c14
 | 15 => some c15
 | 16 => some c16
 | 17 => some c17
 | 18 => some c18
 | 19 => some c19
 | 20 => some c20
 | 21 => some c21
 | 22 => some c22
 | 23 => some c23
 | 24 => some c24
 | 25 => some c25
 | 26 => some c26
 | 27 => some c27
 | 28 => some c28
 | 29 => some c29
 | 30 => some c30
 | _ => none
def dataBits (i:Nat):Nat:=(if i < 4096 then (if i < 2048 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then 0x17000000000000000c800004c00000000000001c0004c00000140000000000000000000001c00000020680700000003a08000000017000000000000000000c00000000000 else 0x800007503a000000000190001e0308000000044000000000000000000000ac0000000000000000000000000280098000000000000000000000009800000000000000000000000) else (if i < 384 then 0x70000000000000000000c00000000090000064800001c00000000017000000000000000002000000000000000000000000000b00000001601c004800000000200000000000000a0000 else 0x380000000000010000500000000000000700000000000000000000000001c00000000000000000000000240060000000000000005c000000048000000000000006ac000000000000000000000)) else (if i < 768 then (if i < 640 then 0x8000000000000000009000000000000000f5c000019b01c00010000000000000000000010005c0000000000000000000000b9c00000006000006c00000000000c00000e0000031a0000000000000000 else 0x12000000000000000000017000000001600000000000000000000000000780038000000000000000000b80000001700000000000000e0000000000000000000000000) else (if i < 896 then 0xe000120000000000000000b800000000000000000002800000000724000000d8017000006000000000000000000000000000000000000000000000012090000000004800000000 else 0x1c0000000000000000000000000e0000000581700000001e0000000000000000000000000000000000000000000000000000000000180001d7e000000000024000000002000000000000000000))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then 0xc0000000001500000024170000a03000000000000000000000000038000000000000000000140000000000000000b8000052e03800000000000000000005c070000001c0000000000000001448007 else 0x120480000000000380000000000000000000000000000009000000400000000000020000000000000000000000180002e000000000000000000000600100000000000d800000000) else (if i < 1408 then 0x1d00360a00000000005c0000000000e0000000000a00140000000001d0000000200000000000000000000000000005800000000000000000000000000000000000000000003800058000000000000 else 0x80000017d82e00000000000000000240000017000070000004000000090000000000001c0000090000000000028000000000000000003810000000000000000000000000000015a00000000000001c)) else (if i < 1792 then (if i < 1664 then 0x48c00001600000000000002b6000000000003000000000000001c00000000000000000002c00000000000880000000000016000000000000000480000000000000000000000000000000000000000000 else 0x3a0000004f0000000000000002000000000100e0000000000000038000000000292a000000000a00000d80000000080000000000012000000000000000000000000006000000200480000000000009) else (if i < 1920 then 0xb000000000480000000005c1c000000240000000000000000000000002e000000000000000000000000e00000000080000000038000000b0000000000000000000000000000000120000000001c else 0x120480000580050000000004801000000b800006c000000000000000000000000000074000000000000028000000a02800900000018000000000000000000000000000000000000500000000000010)))) else (if i < 3072 then (if i < 2560 then (if i < 2304 then (if i < 2176 then 0x78000001e00000000000000000000003c0000120000000000002e000000a801700017000170000000020070000000005c0000000000000001d0000000000000000000000000 else 0x4c0000000002c0600e04800100000000a0000000000000000000000000000000000000000000000000e0000000000000000000000000200000000000000000000) else (if i < 2432 then 0x20000000000000000002000000000000000000000000000000016002e00000000000000007ec00000000000000000002c000000000000000000000 else 0x7ba80005c00000000000000000000000000007000000000000000000000000034002800000000000000000481e00000005d2000000f000000000000000000000007000000000004b20c8000)) else (if i < 2816 then (if i < 2688 then 0x1b000000000000000039e0d80004de00003c000000000093800000000000000000a00009000020000a002c00001700000000000000000000e80000000c00000000000000000000 else 0x300000000000000060000000003800001c00003200000000000000000000000000000000000910000000000000050000000e000000000000000000000000000000000000000000000000000) else (if i < 2944 then 0x2ea028090000000000000000000000006000000000000000e800c0004000000000f60000000000000000000000000b0000000100000000360000008000083120 else 0x1800000001c000000060000000000001d05bc0000100000000000000000000000000e801700000003000000000000003000000000000000000400000227000000000000000))) else (if i < 3584 then (if i < 3328 then (if i < 3200 then 0x1a0000007000000000000000000000000000000000000006000000000000000000000000003a000000000000000000000000000000000000b8000 else 0x120000000001700000000000000001c0000000000000001c002c00000d000070000000000000000640000000000000000000000000000000003800000000000000000000000000000000) else (if i < 3456 then 0x380000000000000000000000000000000e0000000001d0000000000480000014000000000000000000000058000000000000000000012000000002c000000000000000000006000000000000000 else 0x5c000000000380000000000000000e8000000000000001c00000000000000000000000000000000000000000700000000000000000000002e00000000000000000000001c09003a0)) else (if i < 3840 then (if i < 3712 then 0x240000000e000000000000000000000000001e000009000000000000000500070000000000068000000000000000000001a0000000000b0000c00000000000000000000000000000e80001000000000 else 0x38c0000000000000000000000000000000592000000380000000005800000000000000000000000001c028fc001804800000019b03a000017000000000000000000005000000000000000294002800) else (if i < 3968 then 0x382e0000000000000000000000000003000000000000000000000000000002400602e00000000000000000000006800000000001c000000000000000003a000000002e000000 else 0x3816048000000001c0700000000000012000000000000000002400000000000000000e8000000000000c00000601c000000b80000000001c0001c000038000000000000000000000000000000000000))))) else (if i < 6144 then (if i < 5120 then (if i < 4608 then (if i < 4352 then (if i < 4224 then 0x1c0000000000000000000000000000000000000000000000007400003200004060000000000000000000000000000000010000e0000000000000000000000000000000000000000004000 else 0x700000001c0000000000000000000020000000000000000000001c0007000003c0f00000000000000000000000000000000000000000000000000000005f200000005c00) else (if i < 4480 then 0x780900180c0000000070000e000000000000000000003c000e0000600000701a0000000007000170001000000024000000000000024e00000000380000000000000000e000000000000000000000000 else 0xb8000000000000000000000000000000000000e0000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) else (if i < 4864 then (if i < 4736 then 0x500e00001900180030000768000000024000000000000000e0000000026000127481200000000000000e0000e0000000000000c0038013003800700c0026000000000146000000000000070000000009 else 0x1001e000000000000000000000000000000000000000400000074000000000000b0000000000000000000000000000000000000007000007000000000000002800000000000000000000000000000000) else (if i < 4992 then 0x9000000000700000600000000000000f0000000000000a000006000000000000000016005c1d000000000901c0000000038000000001c0000000900000240001d400300000000 else 0x1c0000000002e0380000000000000000003800000000b02c04a80000000000000000002400380130380e0000c00000000000012000000001200000000000070000000000000))) else (if i < 5632 then (if i < 5376 then (if i < 5248 then 0x28000000038000002c0b8000380000000007000000004800000000002c0003800000000800000000000000000070000000000000380000000000000024000000000000000070000001ef401c00 else 0x2400000000000000000000160000000000b000002400b58004801d00000000000000005ac00000000000000000000000000000000000000000070000000006c09000000000000000003c0c8000000e0) else (if i < 5504 then 0xe80000000000000068000000000000000000000700000000000000038000b5ce06000004000000004800000000000000000000000d800002800b801b00000000000000000000b80400000000009 else 0xbcc0001c0000380003800000003000000004800000000000000000000000000400012000000000170000000000000000000040017002e0001000000001c07000000000000009000e000000)) else (if i < 5888 then (if i < 5760 then 0x3a0000000000000000000000028000000482e0000000000000000028000000000000000000000000000000000000000000000000024049c000001300009000000001b00000000000000001c0000000 else 0x1c000000000000013e5c000000000000000000000000000000000000000000000000000005f97000170280900000000000000090000000000000000000000000581b00000000000001700000) else (if i < 6016 then 0xe0000000000700000000000000000000000000000012948000000000000000000000000000000000000000000000000000000000000000000007000000000000000001405800000000000000160 else 0x4816000000036000000001200028000000b800006c1e002c0038000000048c0000000000000000005380b000000000b80000000000000a000000000000000300000000000000000049c000000050000)))) else (if i < 7168 then (if i < 6656 then (if i < 6400 then (if i < 6272 then 0x13000004000000000000000000000000000000000000000000000000000000000000000000280000120000400000000e0000000000000000000000000005c0005800 else 0x160000000000000000200000000000000000000000b80000000000000000001800ee80000000001c000000000000000f40000000000000000000000000) else (if i < 6528 then 0x1800005c0000000000009000000000000000000000000000070000000000000000000000000000000000000000044000000000000000000000000000000000001600000000000012005c170013c00000 else 0x30000000000000000000000000000000000000000000000000000000002e00000000000003a000000000000000000000000000000001c1e000120000005c0400010000000000000000)) else (if i < 6912 then (if i < 6784 then 0x3a41605c17601806000000000000000000000000001200000038000580000000000000002e0b800000000000000000000000e0000000000000006400000001f00000000000000000e00000 else 0x1a0000000000000019000000000000000bd8000000000000000000000060000000000000000000000005000016137b800003000000000000003000000000000700000000000000001c00) else (if i < 7040 then 0xb00000000005c0001c00003a0e8000e800000017000007000000000000000000000017600000000000000ba400002c000000024180000900000000070000000000000008001002400000006000000000 else 0xe06000000000001207000000000000170000000000000000000000000000000000007800000000000200000000000000007407b801c00000002e0000000000000000b800000000))) else (if i < 7680 then (if i < 7424 then (if i < 7296 then 0x2000000001c0000280000000000000000180000000000000000000038000000000000000003000000170000000000000000000000000000000000000000000000000000000 else 0x3800000000000000000000000000000000000140000000000000000001800000000000000000000000000000000000000000000000000000000) else (if i < 7552 then 0x6000002e000000000b80007000000040000000001c0000000000a00090001c850000001c0000000000000000030000000e000005c0004c000000000000000170000000000 else 0x1802400074e000000000000000000000002e03800000000000160000000000002c000000001800000000000074000000005c0000000000000000000000)) else (if i < 7936 then (if i < 7808 then 0x5800a000004800040000003a0b834000000001c04838000000000000000004c0000000980000001100000000000000000000000000000000000003800024000000000000038000000 else 0xb0000000000000000000e00090000000000b9c00000000000000000000000240000000000000000000000000000000000000000000032900000001200000000000000000000000000003200001d0001c) else (if i < 8064 then 0x700000000000000000000000000000b0000050000000000000000000000004800002000005e000000000000000000080000000000000080380c05c17000000000000000000000001c00017 else 0x2c0000000000000009000000000000000000000000000320d800000000000e0000009000000000048000038000000000000000000000000000000000000070000000004400000000000000000))))))
def index (k nu:Nat) (ws:Cu):Nat:=match ws with
 | [] => 0
 | w::_ => stT (ws.foldl (fun t v => t+v.tt) (997*w.tt+199*k+97*nu)) fun x =>
   stT ((x ^^^ (x >>> 12) ^^^ (x >>> 24)) &&& 8191) fun i =>
   ((dataBits i) >>> (5*(i &&& 127))) &&& 31
def context:=selectCut 25082033623 pick index
end PEqualNP.Outside.V_meta_124611__k14_aux.Moving1951
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Pa1951b41
local instance active611:StateCut:=Moving1951.context
abbrev f:=reject1C Z17 mask5 8521760
abbrev b:=kidsLB Z17 mask5 8521760
abbrev u:=kidsLU Z17 mask5 8521760
def l0:Cv:=roots1C Z17 1431 11 0 mask5 8521760 9582690 [(Z13,9),(7633662407,10),(Z18,8),(22900985877,7)]
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 10 s1
def l3:Cv:=u 10 s1
def l4:Cv:=l2.take 12
def l5:Cv:=l2.drop 12
def l6:Cv:=l4.take 5
def l7:Cv:=l4.drop 5
def l8:Cv:=l6.take 3
def l9:Cv:=l6.drop 3
def l10:Cv:=l8.take 2
def l11:Cv:=l8.drop 2
def l12:Cv:=l10.take 1
def l13:Cv:=l10.drop 1
def s14:St:=l12.headD ⟨0,0,[]⟩
def l15:Cv:=b 9 s14
def l16:Cv:=u 9 s14
set_option maxRecDepth 100000 in
lemma h21:l15.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h22:l16.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h23:l12.all (f 10 1)=true:=oneHeadGroup l12 (by decide +kernel) (fromKids (k:=7) (nu:=1) s14 l15 l16 (by decide +kernel) rfl rfl h21 h22)
def s24:St:=l13.headD ⟨0,0,[]⟩
def l25:Cv:=b 9 s24
def l26:Cv:=u 9 s24
set_option maxRecDepth 100000 in
lemma h31:l25.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h32:l26.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h33:l13.all (f 10 1)=true:=oneHeadGroup l13 (by decide +kernel) (fromKids (k:=7) (nu:=1) s24 l25 l26 (by decide +kernel) rfl rfl h31 h32)
lemma h34:l10.all (f 10 1)=true:=splitGroup l10 1 h23 h33
def s35:St:=l11.headD ⟨0,0,[]⟩
def l36:Cv:=b 9 s35
def l37:Cv:=u 9 s35
def l38:Cv:=l36.take 12
def l39:Cv:=l36.drop 12
set_option maxRecDepth 100000 in
lemma h44:l38.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h49:l39.all (f 9 1)=true:=verify
lemma h50:l36.all (f 9 1)=true:=splitGroup l36 12 h44 h49
set_option maxRecDepth 100000 in
lemma h51:l37.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h52:l11.all (f 10 1)=true:=oneHeadGroup l11 (by decide +kernel) (fromKids (k:=7) (nu:=1) s35 l36 l37 (by decide +kernel) rfl rfl h50 h51)
lemma h53:l8.all (f 10 1)=true:=splitGroup l8 2 h34 h52
def l54:Cv:=l9.take 1
def l55:Cv:=l9.drop 1
def s56:St:=l54.headD ⟨0,0,[]⟩
def l57:Cv:=b 9 s56
def l58:Cv:=u 9 s56
set_option maxRecDepth 100000 in
lemma h63:l57.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h64:l58.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h65:l54.all (f 10 1)=true:=oneHeadGroup l54 (by decide +kernel) (fromKids (k:=7) (nu:=1) s56 l57 l58 (by decide +kernel) rfl rfl h63 h64)
def s66:St:=l55.headD ⟨0,0,[]⟩
def l67:Cv:=b 9 s66
def l68:Cv:=u 9 s66
set_option maxRecDepth 100000 in
lemma h73:l67.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h74:l68.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h75:l55.all (f 10 1)=true:=oneHeadGroup l55 (by decide +kernel) (fromKids (k:=7) (nu:=1) s66 l67 l68 (by decide +kernel) rfl rfl h73 h74)
lemma h76:l9.all (f 10 1)=true:=splitGroup l9 1 h65 h75
lemma h77:l6.all (f 10 1)=true:=splitGroup l6 3 h53 h76
def l78:Cv:=l7.take 5
def l79:Cv:=l7.drop 5
def l80:Cv:=l78.take 1
def l81:Cv:=l78.drop 1
def s82:St:=l80.headD ⟨0,0,[]⟩
def l83:Cv:=b 9 s82
def l84:Cv:=u 9 s82
def l85:Cv:=l83.take 10
def l86:Cv:=l83.drop 10
set_option maxRecDepth 100000 in
lemma h91:l85.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h96:l86.all (f 9 1)=true:=verify
lemma h97:l83.all (f 9 1)=true:=splitGroup l83 10 h91 h96
set_option maxRecDepth 100000 in
lemma h98:l84.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h99:l80.all (f 10 1)=true:=oneHeadGroup l80 (by decide +kernel) (fromKids (k:=7) (nu:=1) s82 l83 l84 (by decide +kernel) rfl rfl h97 h98)
def l100:Cv:=l81.take 2
def l101:Cv:=l81.drop 2
set_option maxRecDepth 100000 in
lemma h106:l100.all (f 10 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h111:l101.all (f 10 1)=true:=verify
lemma h112:l81.all (f 10 1)=true:=splitGroup l81 2 h106 h111
lemma h113:l78.all (f 10 1)=true:=splitGroup l78 1 h99 h112
def l114:Cv:=l79.take 1
def l115:Cv:=l79.drop 1
def s116:St:=l114.headD ⟨0,0,[]⟩
def l117:Cv:=b 9 s116
def l118:Cv:=u 9 s116
def l119:Cv:=l117.take 16
def l120:Cv:=l117.drop 16
set_option maxRecDepth 100000 in
lemma h125:l119.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h130:l120.all (f 9 1)=true:=verify
lemma h131:l117.all (f 9 1)=true:=splitGroup l117 16 h125 h130
set_option maxRecDepth 100000 in
lemma h132:l118.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h133:l114.all (f 10 1)=true:=oneHeadGroup l114 (by decide +kernel) (fromKids (k:=7) (nu:=1) s116 l117 l118 (by decide +kernel) rfl rfl h131 h132)
def s134:St:=l115.headD ⟨0,0,[]⟩
def l135:Cv:=b 9 s134
def l136:Cv:=u 9 s134
set_option maxRecDepth 100000 in
lemma h141:l135.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h142:l136.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h143:l115.all (f 10 1)=true:=oneHeadGroup l115 (by decide +kernel) (fromKids (k:=7) (nu:=1) s134 l135 l136 (by decide +kernel) rfl rfl h141 h142)
lemma h144:l79.all (f 10 1)=true:=splitGroup l79 1 h133 h143
lemma h145:l7.all (f 10 1)=true:=splitGroup l7 5 h113 h144
lemma h146:l4.all (f 10 1)=true:=splitGroup l4 5 h77 h145
def l147:Cv:=l5.take 9
def l148:Cv:=l5.drop 9
def l149:Cv:=l147.take 5
def l150:Cv:=l147.drop 5
def l151:Cv:=l149.take 3
def l152:Cv:=l149.drop 3
def l153:Cv:=l151.take 1
def l154:Cv:=l151.drop 1
set_option maxRecDepth 100000 in
lemma h155:l153.all (f 10 1)=true:=verify
def l156:Cv:=l154.take 1
def l157:Cv:=l154.drop 1
def s158:St:=l156.headD ⟨0,0,[]⟩
def l159:Cv:=b 9 s158
def l160:Cv:=u 9 s158
def l161:Cv:=l159.take 15
def l162:Cv:=l159.drop 15
set_option maxRecDepth 100000 in
lemma h163:l161.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h164:l162.all (f 9 1)=true:=verify
lemma h165:l159.all (f 9 1)=true:=splitGroup l159 15 h163 h164
set_option maxRecDepth 100000 in
lemma h166:l160.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h167:l156.all (f 10 1)=true:=oneHeadGroup l156 (by decide +kernel) (fromKids (k:=7) (nu:=1) s158 l159 l160 (by decide +kernel) rfl rfl h165 h166)
set_option maxRecDepth 100000 in
lemma h168:l157.all (f 10 1)=true:=verify
lemma h169:l154.all (f 10 1)=true:=splitGroup l154 1 h167 h168
lemma h170:l151.all (f 10 1)=true:=splitGroup l151 1 h155 h169
def l171:Cv:=l152.take 1
def l172:Cv:=l152.drop 1
def s173:St:=l171.headD ⟨0,0,[]⟩
def l174:Cv:=b 9 s173
def l175:Cv:=u 9 s173
set_option maxRecDepth 100000 in
lemma h180:l174.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h181:l175.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h182:l171.all (f 10 1)=true:=oneHeadGroup l171 (by decide +kernel) (fromKids (k:=7) (nu:=1) s173 l174 l175 (by decide +kernel) rfl rfl h180 h181)
set_option maxRecDepth 100000 in
lemma h183:l172.all (f 10 1)=true:=verify
lemma h184:l152.all (f 10 1)=true:=splitGroup l152 1 h182 h183
lemma h185:l149.all (f 10 1)=true:=splitGroup l149 3 h170 h184
def l186:Cv:=l150.take 3
def l187:Cv:=l150.drop 3
def l188:Cv:=l186.take 1
def l189:Cv:=l186.drop 1
def s190:St:=l188.headD ⟨0,0,[]⟩
def l191:Cv:=b 9 s190
def l192:Cv:=u 9 s190
set_option maxRecDepth 100000 in
lemma h197:l191.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h198:l192.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h199:l188.all (f 10 1)=true:=oneHeadGroup l188 (by decide +kernel) (fromKids (k:=7) (nu:=1) s190 l191 l192 (by decide +kernel) rfl rfl h197 h198)
set_option maxRecDepth 100000 in
lemma h200:l189.all (f 10 1)=true:=verify
lemma h201:l186.all (f 10 1)=true:=splitGroup l186 1 h199 h200
def s202:St:=l187.headD ⟨0,0,[]⟩
def l203:Cv:=b 9 s202
def l204:Cv:=u 9 s202
def l205:Cv:=l203.take 8
def l206:Cv:=l203.drop 8
set_option maxRecDepth 100000 in
lemma h211:l205.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h216:l206.all (f 9 1)=true:=verify
lemma h217:l203.all (f 9 1)=true:=splitGroup l203 8 h211 h216
set_option maxRecDepth 100000 in
lemma h218:l204.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h219:l187.all (f 10 1)=true:=oneHeadGroup l187 (by decide +kernel) (fromKids (k:=7) (nu:=1) s202 l203 l204 (by decide +kernel) rfl rfl h217 h218)
lemma h220:l150.all (f 10 1)=true:=splitGroup l150 3 h201 h219
lemma h221:l147.all (f 10 1)=true:=splitGroup l147 5 h185 h220
def l222:Cv:=l148.take 3
def l223:Cv:=l148.drop 3
def l224:Cv:=l222.take 1
def l225:Cv:=l222.drop 1
def s226:St:=l224.headD ⟨0,0,[]⟩
def l227:Cv:=b 9 s226
def l228:Cv:=u 9 s226
def l229:Cv:=l227.take 15
def l230:Cv:=l227.drop 15
set_option maxRecDepth 100000 in
lemma h231:l229.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h232:l230.all (f 9 1)=true:=verify
lemma h233:l227.all (f 9 1)=true:=splitGroup l227 15 h231 h232
set_option maxRecDepth 100000 in
lemma h234:l228.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h235:l224.all (f 10 1)=true:=oneHeadGroup l224 (by decide +kernel) (fromKids (k:=7) (nu:=1) s226 l227 l228 (by decide +kernel) rfl rfl h233 h234)
def l236:Cv:=l225.take 1
def l237:Cv:=l225.drop 1
def s238:St:=l236.headD ⟨0,0,[]⟩
def l239:Cv:=b 9 s238
def l240:Cv:=u 9 s238
set_option maxRecDepth 100000 in
lemma h245:l239.all (f 9 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h246:l240.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h247:l236.all (f 10 1)=true:=oneHeadGroup l236 (by decide +kernel) (fromKids (k:=7) (nu:=1) s238 l239 l240 (by decide +kernel) rfl rfl h245 h246)
set_option maxRecDepth 100000 in
lemma h248:l237.all (f 10 1)=true:=verify
lemma h249:l225.all (f 10 1)=true:=splitGroup l225 1 h247 h248
lemma h250:l222.all (f 10 1)=true:=splitGroup l222 1 h235 h249
def l251:Cv:=l223.take 1
def l252:Cv:=l223.drop 1
def s253:St:=l251.headD ⟨0,0,[]⟩
def l254:Cv:=b 9 s253
def l255:Cv:=u 9 s253
def l256:Cv:=l254.take 6
def l257:Cv:=l254.drop 6
set_option maxRecDepth 100000 in
lemma h262:l256.all (f 9 1)=true:=verify
def l263:Cv:=l257.take 3
def l264:Cv:=l257.drop 3
set_option maxRecDepth 100000 in
lemma h265:l263.all (f 9 1)=true:=verify
def l266:Cv:=l264.take 1
def l267:Cv:=l264.drop 1
def s268:St:=l266.headD ⟨0,0,[]⟩
def l269:Cv:=b 8 s268
def l270:Cv:=u 8 s268
set_option maxRecDepth 100000 in
lemma h271:l269.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h272:l270.all (f 8 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h273:l266.all (f 9 1)=true:=oneHeadGroup l266 (by decide +kernel) (fromKids (k:=6) (nu:=1) s268 l269 l270 (by decide +kernel) rfl rfl h271 h272)
set_option maxRecDepth 100000 in
lemma h274:l267.all (f 9 1)=true:=verify
lemma h275:l264.all (f 9 1)=true:=splitGroup l264 1 h273 h274
lemma h276:l257.all (f 9 1)=true:=splitGroup l257 3 h265 h275
lemma h277:l254.all (f 9 1)=true:=splitGroup l254 6 h262 h276
set_option maxRecDepth 100000 in
lemma h278:l255.all (f 9 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h279:l251.all (f 10 1)=true:=oneHeadGroup l251 (by decide +kernel) (fromKids (k:=7) (nu:=1) s253 l254 l255 (by decide +kernel) rfl rfl h277 h278)
set_option maxRecDepth 100000 in
lemma h284:l252.all (f 10 1)=true:=verify
lemma h285:l223.all (f 10 1)=true:=splitGroup l223 1 h279 h284
lemma h286:l148.all (f 10 1)=true:=splitGroup l148 3 h250 h285
lemma h287:l5.all (f 10 1)=true:=splitGroup l5 9 h221 h286
lemma h288:l2.all (f 10 1)=true:=splitGroup l2 12 h146 h287
set_option maxRecDepth 100000 in
lemma h289:l3.all (f 10 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h290:l0.all (f 11 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=8) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h288 h289)
end PEqualNP.Outside.V_meta_124611__k14_aux.Pa1951b41
namespace PEqualNP.Outside.V_meta_124611__k14_aux
set_option maxRecDepth 100000 in
lemma a1951b41:BankLB1 Z17 1431 11:=by
 letI:StateCut:=Moving1951.context
 exact subRefute1From_of_rootFree1 (certifyRoots (m:=Z17) (a:=1431) (k:=11) (r:=0) mask5 8521760 9582690 [(Z13,9),(7633662407,10),(Z18,8),(22900985877,7)] Pa1951b41.l0 (checkNodeA_mk (by decide +kernel)) rfl Pa1951b41.h290 (ball_cons a1951b1 (ball_cons a1951b36 (ball_cons a1951b38 (ball_cons a1951b40 ball_nil)))))
lemma top1951:RF1 Z0 1951 13 1951:=
 cutBank a1951b41 (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PgridCheap2015
abbrev f:=reject1C Z7 mask2 0
def l0:Cv:=roots1C Z7 1495 8 0 mask2 0 0 []
set_option maxRecDepth 100000 in
lemma h5:l0.all (f 8 1)=true:=verify
end PEqualNP.Outside.V_meta_124611__k14_aux.PgridCheap2015
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact2015
abbrev f:=reject1C Z7 mask2 0
abbrev b:=kidsLB Z7 mask2 0
abbrev u:=kidsLU Z7 mask2 0
def l0:Cv:=roots1C Z7 1495 9 1495 mask2 0 0 []
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 8 s1
def l3:Cv:=u 8 s1
def l4:Cv:=l2.take 42
def l5:Cv:=l2.drop 42
set_option maxRecDepth 100000 in
lemma h14:l4.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h27:l5.all (f 8 1)=true:=verify
lemma h28:l2.all (f 8 1)=true:=splitGroup l2 42 h14 h27
set_option maxRecDepth 100000 in
lemma h29:l3.all (f 8 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h30:l0.all (f 9 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=6) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h28 h29)
end PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact2015
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact1503
abbrev f:=reject1C Z14 mask1 0
abbrev b:=kidsLB Z14 mask1 0
abbrev u:=kidsLU Z14 mask1 0
def l0:Cv:=roots1C Z14 1373 9 1373 mask1 0 0 []
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 8 s1
def l3:Cv:=u 8 s1
def l4:Cv:=l2.take 26
def l5:Cv:=l2.drop 26
set_option maxRecDepth 100000 in
lemma h6:l4.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h7:l5.all (f 8 1)=true:=verify
lemma h8:l2.all (f 8 1)=true:=splitGroup l2 26 h6 h7
set_option maxRecDepth 100000 in
lemma h9:l3.all (f 8 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h10:l0.all (f 9 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=6) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h8 h9)
end PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact1503
namespace PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact1501
abbrev f:=reject1C Z23 mask1 0
abbrev b:=kidsLB Z23 mask1 0
abbrev u:=kidsLU Z23 mask1 0
def l0:Cv:=roots1C Z23 1433 9 1433 mask1 0 0 []
def s1:St:=l0.headD ⟨0,0,[]⟩
def l2:Cv:=b 8 s1
def l3:Cv:=u 8 s1
def l4:Cv:=l2.take 18
def l5:Cv:=l2.drop 18
set_option maxRecDepth 100000 in
lemma h6:l4.all (f 8 1)=true:=verify
set_option maxRecDepth 100000 in
lemma h7:l5.all (f 8 1)=true:=verify
lemma h8:l2.all (f 8 1)=true:=splitGroup l2 18 h6 h7
set_option maxRecDepth 100000 in
lemma h9:l3.all (f 8 0)=true:=verify
set_option maxRecDepth 100000 in
lemma h10:l0.all (f 9 1)=true:=oneHeadGroup l0 (by decide +kernel) (fromKids (k:=6) (nu:=1) s1 l2 l3 (by decide +kernel) rfl rfl h8 h9)
end PEqualNP.Outside.V_meta_124611__k14_aux.PgridExact1501
namespace PEqualNP.Outside.V_meta_124611__k14_aux
namespace Wide528
lemma gridR975:RF1 Z1 975 11 975:=
 cutBank reuseBank6 (by decide +kernel)
lemma gridR983:RF1 Z1 983 11 983:=
 cutExact1 (m:=Z1) (n:=7720989) (a:=983) (b:=837) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool reuseBank16 (by decide +kernel))
lemma gridR987:RF1 Z1 987 11 987:=
 cutExact1 (m:=Z1) (n:=7720989) (a:=987) (b:=841) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool reuseBank16 (by decide +kernel))
lemma gridR989:RF1 Z1 989 11 989:=
 cutBank reuseBank10 (by decide +kernel)
lemma gridR990:RF1 Z1 990 11 990:=
 cutBank reuseBank11 (by decide +kernel)
lemma gridR991:RF1 Z1 991 11 991:=
 cutBank reuseBank16 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma gridCheap1487:RF1 486658077 1349 7 0:=
 quickCert (m:=486658077) (a:=1349) (k:=7) (rq:=0) mask0 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact1487:RF1 486658077 1349 8 1349:=
 quickCert (m:=486658077) (a:=1349) (k:=8) (rq:=1349) mask0 0 0 [] (by decide +kernel) ball_nil
lemma gridR1487:RF1 Z1 1487 11 1487:=
 exactCut611 (M:=Z1) (m:=486658077) (a:=1487) (b:=1349) (k:=11) (h:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap1487) gridExact1487
lemma gridR1495:RF1 Z1 1495 11 1495:=
 cutBank reuseBank20 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma gridR1499:RF1 Z1 1499 11 1499:=
 cutExact1 (m:=Z1) (n:=511303680) (a:=1499) (b:=1432) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=511303680) (a:=1432) (n:=6030807) (b:=1418) (k:=8) [(21,18),(20,19),(16,4),(15,0),(14,1),(13,2),(28,10),(27,6),(26,7),(25,8)] (by decide +kernel) short5_27)
set_option maxRecDepth 100000 in
lemma gridCheap1501:RF1 Z23 1433 8 0:=
 quickCert (m:=Z23) (a:=1433) (k:=8) (rq:=0) mask1 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact1501:RF1 Z23 1433 9 1433:=
 certifyRoots (m:=Z23) (a:=1433) (k:=9) (r:=1433) mask1 0 0 [] PgridExact1501.l0 (checkNodeA_mk (by decide +kernel)) rfl PgridExact1501.h10 ball_nil
lemma gridR1501:RF1 Z1 1501 11 1501:=
 exactCut611 (M:=Z1) (m:=Z23) (a:=1501) (b:=1433) (k:=11) (h:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap1501) gridExact1501
set_option maxRecDepth 100000 in
lemma gridR1502:RF1 Z1 1502 11 1502:=
 cutExact1 (m:=Z1) (n:=7866270) (a:=1502) (b:=1418) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=7866270) (a:=1418) (n:=6030807) (b:=1418) (k:=8) [(21,18),(3,0),(9,6)] (by decide +kernel) short5_27)
set_option maxRecDepth 100000 in
lemma gridCheap1503:RF1 Z14 1373 8 0:=
 quickCert (m:=Z14) (a:=1373) (k:=8) (rq:=0) mask1 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact1503:RF1 Z14 1373 9 1373:=
 certifyRoots (m:=Z14) (a:=1373) (k:=9) (r:=1373) mask1 0 0 [] PgridExact1503.l0 (checkNodeA_mk (by decide +kernel)) rfl PgridExact1503.h10 ball_nil
lemma gridR1503:RF1 Z1 1503 11 1503:=
 exactCut611 (M:=Z1) (m:=Z14) (a:=1503) (b:=1373) (k:=11) (h:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap1503) gridExact1503
lemma gridR1743:RF1 Z1 1743 11 1743:=
 cutBank reuseBank21 (by decide +kernel)
lemma gridR1751:RF1 Z1 1751 11 1751:=
 cutBank reuseBank22 (by decide +kernel)
lemma gridR1755:RF1 Z1 1755 11 1755:=
 cutExact1 (m:=Z1) (n:=Z20) (a:=1755) (b:=1233) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool reuseBank24 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma gridR1757:RF1 Z1 1757 11 1757:=
 cutExact1 (m:=Z1) (n:=374957440) (a:=1757) (b:=1180) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=374957440) (a:=1180) (n:=6030807) (b:=1418) (k:=8) [(25,22),(7,18),(13,19),(13,20),(26,4),(8,0),(14,1),(13,2),(28,10),(28,6),(16,7),(25,8)] (by decide +kernel) short5_27)
lemma gridR1758:RF1 Z1 1758 11 1758:=
 cutBank reuseBank23 (by decide +kernel)
lemma gridR1759:RF1 Z1 1759 11 1759:=
 cutBank reuseBank24 (by decide +kernel)
lemma gridR1871:RF1 Z1 1871 11 1871:=
 cutBank reuseBank30 (by decide +kernel)
lemma gridR1879:RF1 Z1 1879 11 1879:=
 cutBank reuseBank31 (by decide +kernel)
lemma gridR1883:RF1 Z1 1883 11 1883:=
 cutBank reuseBank32 (by decide +kernel)
lemma gridR1885:RF1 Z1 1885 11 1885:=
 cutBank reuseBank33 (by decide +kernel)
lemma gridR1886:RF1 Z1 1886 11 1886:=
 cutBank reuseBank3 (by decide +kernel)
lemma gridR1887:RF1 Z1 1887 11 1887:=
 cutBank reuseBank38 (by decide +kernel)
lemma gridR1935:RF1 Z1 1935 11 1935:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
lemma gridR1943:RF1 Z1 1943 11 1943:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
lemma gridR1947:RF1 Z1 1947 11 1947:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
lemma gridR1949:RF1 Z1 1949 11 1949:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
lemma gridR1950:RF1 Z1 1950 11 1950:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
lemma gridR1951:RF1 Z1 1951 11 1951:=
 by
 apply rootFree1_of_subRefute1From
 intro hb
 exact (restrictPool Minor1983.global5 (by decide +kernel)) (build_mono hb (by decide))
set_option maxRecDepth 100000 in
lemma gridCheap1999:RF1 369190272 1414 6 0:=
 quickCert (m:=369190272) (a:=1414) (k:=6) (rq:=0) mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact1999:RF1 369190272 1414 7 1414:=
 quickCert (m:=369190272) (a:=1414) (k:=7) (rq:=1414) mask3 0 0 [] (by decide +kernel) ball_nil
lemma gridR1999:RF1 Z1 1999 11 1999:=
 exactCut611 (M:=Z1) (m:=369190272) (a:=1999) (b:=1414) (k:=11) (h:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap1999) gridExact1999
set_option maxRecDepth 100000 in
lemma gridCheap2007:RF1 7987230 1925 7 0:=
 quickCert (m:=7987230) (a:=1925) (k:=7) (rq:=0) mask4 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact2007:RF1 7987230 1925 8 1925:=
 quickCert (m:=7987230) (a:=1925) (k:=8) (rq:=1925) mask4 0 0 [] (by decide +kernel) ball_nil
lemma gridR2007:RF1 Z1 2007 11 2007:=
 exactCut611 (M:=Z1) (m:=7987230) (a:=2007) (b:=1925) (k:=11) (h:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap2007) gridExact2007
lemma gridR2011:RF1 Z1 2011 11 2011:=
 cutBank reuseBank44 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma gridCheap2013:RF1 369100182 1425 6 0:=
 quickCert (m:=369100182) (a:=1425) (k:=6) (rq:=0) mask3 0 0 [] (by decide +kernel) ball_nil
set_option maxRecDepth 100000 in
lemma gridExact2013:RF1 369100182 1425 7 1425:=
 quickCert (m:=369100182) (a:=1425) (k:=7) (rq:=1425) mask3 0 0 [] (by decide +kernel) ball_nil
lemma gridR2013:RF1 Z1 2013 11 2013:=
 exactCut611 (M:=Z1) (m:=369100182) (a:=2013) (b:=1425) (k:=11) (h:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap2013) gridExact2013
lemma gridR2014:RF1 Z1 2014 11 2014:=
 cutBank reuseBank37 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma gridCheap2015:RF1 Z7 1495 8 0:=
 certifyRoots (m:=Z7) (a:=1495) (k:=8) (r:=0) mask2 0 0 [] PgridCheap2015.l0 (checkNodeA_mk (by decide +kernel)) rfl PgridCheap2015.h5 ball_nil
set_option maxRecDepth 100000 in
lemma gridExact2015:RF1 Z7 1495 9 1495:=
 certifyRoots (m:=Z7) (a:=1495) (k:=9) (r:=1495) mask2 0 0 [] PgridExact2015.l0 (checkNodeA_mk (by decide +kernel)) rfl PgridExact2015.h30 ball_nil
lemma gridR2015:RF1 Z1 2015 11 2015:=
 exactCut611 (M:=Z1) (m:=Z7) (a:=2015) (b:=1495) (k:=11) (h:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (subRefute1From_of_rootFree1 gridCheap2015) gridExact2015
private def ids:Cr:=[975,983,987,989,990,991,1487,1495,1499,1501,1502,1503,1743,1751,1755,1757,1758,1759,1871,1879,1883,1885,1886,1887,1935,1943,1947,1949,1950,1951,1999,2007,2011,2013,2014,2015]
def planWide:SupportProof.Plan:=(.split 63 2014 1 (.split 4032 2012 2 (.dead 1 7) (.split 258048 2010 6 (.dead 0 12) (.split Z6 2006 14 (.dead 0 18) (.split Z3 1998 30 (.dead 0 24) (.split Z15 1950 94 (.split Z21 1822 158 (.dead 6 7) (.split Z9 1694 414 (.dead 0 2) (.split Z4 1438 926 (.dead 12 15) (.split Z2 926 1950 (.dead 0 4) .known)))) (.split Z21 1886 222 (.split Z9 1630 350 (.dead 1 2) (.split Z4 1374 862 (.dead 7 9) (.split Z2 862 1886 (.dead 1 4) .known))) (.split Z9 1758 478 (.split Z4 1246 734 (.dead 2 3) (.split Z2 734 1758 (.dead 14 16) .known)) (.split Z4 1502 990 (.split Z2 478 1502 (.dead 3 4) .known) (.split Z2 990 2014 .known .known))))))))) (.split Z15 1951 65 (.split Z21 1823 129 (.dead 6 7) (.split Z9 1695 385 (.dead 0 2) (.split Z4 1439 897 (.dead 12 15) (.split Z2 927 1921 (.dead 0 4) (.split 4032 1949 1923 (.split 258048 1945 1925 (.dead 6 12) (.split Z6 1941 1933 (.dead 6 18) (.split Z3 1933 1949 (.dead 6 24) .known))) (.split 258048 1947 1927 (.split Z6 1939 1931 (.dead 14 20) (.split Z3 1931 1947 (.dead 13 25) .known)) (.split Z6 1943 1935 (.split Z3 1927 1943 (.dead 19 25) .known) (.split Z3 1935 1951 .known .known)))))))) (.split 4032 2013 67 (.split 258048 2009 69 (.dead 6 12) (.split Z6 2005 77 (.dead 6 18) (.split Z3 1997 93 (.dead 6 24) (.split Z21 1885 221 (.split Z9 1629 349 (.dead 1 2) (.split Z4 1373 861 (.dead 7 9) (.split Z2 861 1885 (.dead 1 4) .known))) (.split Z9 1757 477 (.split Z4 1245 733 (.dead 2 3) (.split Z2 733 1757 (.dead 14 16) .known)) (.split Z4 1501 989 (.split Z2 477 1501 (.dead 3 4) .known) (.split Z2 989 2013 .known .known))))))) (.split Z21 1887 195 (.split Z9 1631 323 (.dead 1 2) (.split Z4 1375 835 (.dead 7 9) (.split Z2 863 1859 (.dead 1 4) (.split 258048 1883 1863 (.split Z6 1875 1867 (.dead 14 20) (.split Z3 1867 1883 (.dead 13 25) .known)) (.split Z6 1879 1871 (.split Z3 1863 1879 (.dead 19 25) .known) (.split Z3 1871 1887 .known .known)))))) (.split 258048 2011 199 (.split Z6 2003 203 (.dead 14 20) (.split Z3 1995 219 (.dead 13 25) (.split Z9 1755 475 (.split Z4 1243 731 (.dead 2 3) (.split Z2 731 1755 (.dead 14 16) .known)) (.split Z4 1499 987 (.split Z2 475 1499 (.dead 3 4) .known) (.split Z2 987 2011 .known .known))))) (.split Z9 1759 455 (.split Z4 1247 711 (.dead 2 3) (.split Z2 735 1735 (.dead 14 16) (.split Z6 1751 1743 (.split Z3 1735 1751 (.dead 19 25) .known) (.split Z3 1743 1759 .known .known)))) (.split Z6 2007 463 (.split Z3 1991 471 (.dead 19 25) (.split Z4 1495 983 (.split Z2 471 1495 (.dead 3 4) .known) (.split Z2 983 2007 .known .known))) (.split Z4 1503 975 (.split Z2 479 1487 (.dead 3 4) (.split Z3 1487 1503 .known .known)) (.split Z3 1999 991 (.split Z2 975 1999 .known .known) (.split Z2 991 2015 .known .known))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma covered:SupportProof.check Z1 ids 2015 0 planWide=true:=verify
lemma global:BankLB1 Z1 2015 11:=by
 have rows:SupportProof.Banks Z1 11 ids:=⟨gridR975,gridR983,gridR987,gridR989,gridR990,gridR991,gridR1487,gridR1495,gridR1499,gridR1501,gridR1502,gridR1503,gridR1743,gridR1751,gridR1755,gridR1757,gridR1758,gridR1759,gridR1871,gridR1879,gridR1883,gridR1885,gridR1886,gridR1887,gridR1935,gridR1943,gridR1947,gridR1949,gridR1950,gridR1951,gridR1999,gridR2007,gridR2011,gridR2013,gridR2014,gridR2015,True.intro⟩
 exact subRefute1From_of_rootFree1 (SupportProof.sound (SupportProof.available rows) planWide covered)
end Wide528
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
lemma top1967:RF1 Z0 1967 13 1967:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=1967) (b:=1935) (q:=12) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Minor1983.global5 (by decide +kernel))
lemma top1975:RF1 Z0 1975 13 1975:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=1975) (b:=1943) (q:=12) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Minor1983.global5 (by decide +kernel))
lemma top1979:RF1 Z0 1979 13 1979:=
 cutBank short5_20 (by decide +kernel)
lemma top1981:RF1 Z0 1981 13 1981:=
 cutBank short5_24 (by decide +kernel)
lemma top1982:RF1 Z0 1982 13 1982:=
 cutBank short5_30 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma top2015:RF1 Z0 2015 13 2015:=
 cutExact1 (m:=Z0) (n:=54525955250) (a:=2015) (b:=1171) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=54525955250) (a:=1171) (n:=Z13) (b:=1171) (k:=8) [(5,0),(11,6),(29,24),(35,30)] (by decide +kernel) Minor4063.t19)
set_option maxRecDepth 100000 in
lemma top2047:RF1 Z0 2047 13 2047:=
 cutExact1 (m:=Z0) (n:=1056698302) (a:=2047) (b:=1951) (q:=12) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=1056698302) (a:=1951) (n:=Z1) (b:=1951) (k:=12) [(23,18),(17,12),(29,24),(11,6),(5,0)] (by decide +kernel) Minor1983.global5)
lemma top3039:RF1 Z0 3039 13 3039:=
 cutBank Minor4063.t1 (by decide +kernel)
lemma top3551:RF1 Z0 3551 13 3551:=
 cutBank Minor4063.t10 (by decide +kernel)
lemma top3567:RF1 Z0 3567 13 3567:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=3567) (b:=1487) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
set_option maxRecDepth 100000 in
lemma top3579:RF1 Z0 3579 13 3579:=
 cutExact1 (m:=Z0) (n:=511303680) (a:=3579) (b:=1432) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=511303680) (a:=1432) (n:=6030807) (b:=1418) (k:=8) [(21,18),(20,19),(16,4),(15,0),(14,1),(13,2),(28,10),(27,6),(26,7),(25,8)] (by decide +kernel) short5_27)
lemma top3581:RF1 Z0 3581 13 3581:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=3581) (b:=1501) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
set_option maxRecDepth 100000 in
lemma top3582:RF1 Z0 3582 13 3582:=
 cutExact1 (m:=Z0) (n:=7866270) (a:=3582) (b:=1418) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=7866270) (a:=1418) (n:=6030807) (b:=1418) (k:=8) [(21,18),(3,0),(9,6)] (by decide +kernel) short5_27)
lemma top3583:RF1 Z0 3583 13 3583:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=3583) (b:=1503) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
lemma top3807:RF1 Z0 3807 13 3807:=
 cutBank Minor4063.t15 (by decide +kernel)
set_option maxRecDepth 100000 in
lemma top3837:RF1 Z0 3837 13 3837:=
 cutExact1 (m:=Z0) (n:=374957440) (a:=3837) (b:=1180) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (moveBank (m:=374957440) (a:=1180) (n:=6030807) (b:=1418) (k:=8) [(25,22),(7,18),(13,19),(13,20),(26,4),(8,0),(14,1),(13,2),(28,10),(28,6),(16,7),(25,8)] (by decide +kernel) short5_27)
lemma top3999:RF1 Z0 3999 13 3999:=
 cutBank Minor4063.t19 (by decide +kernel)
lemma top4031:RF1 Z0 4031 13 4031:=
 cutBank Minor1983.global5 (by decide +kernel)
lemma top4079:RF1 Z0 4079 13 4079:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=4079) (b:=1999) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
lemma top4087:RF1 Z0 4087 13 4087:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=4087) (b:=2007) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
lemma top4093:RF1 Z0 4093 13 4093:=
 cutExact1 (m:=Z0) (n:=Z1) (a:=4093) (b:=2013) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (restrictPool Wide528.global (by decide +kernel))
lemma top4095:RF1 Z0 4095 13 4095:=
 cutBank Wide528.global (by decide +kernel)
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma refute_core {steps:Nat} (bound:SubRefute CELL_FULL steps 1) (C:Circuit) (hF:∀ g ∈ C.gates,okGateN g) (hs:C.size ≤ steps) (hnot:uCount C.gates ≤ 1)
   (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (440455019:ℕ).testBit (6 * u.val+v.val)) C):False:=by
 have Al:∀ i,inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i):=by
   intro i; by_cases h:i < 12
   · have hm:=Bp.mp hINP_cov i (List.mem_range.mpr h)
     simp only [AJ,BQ,Bt] at hm
     rcases hm with (h0 | h1) | Ax
     · exact Or.inl h0
     · exact Or.inr (Or.inl h1)
     · by_cases hx0:beh X_FULL i=0
       · exact Or.inl hx0
       · by_cases hx1:beh X_FULL i = CELL_FULL
         · exact Or.inr (Or.inl hx1)
         · obtain ⟨u,hu,heq⟩:=BH.mp Ax
           exact Or.inr (Or.inr (Ba.mpr ⟨BJ.mpr (BH.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
   · exact Or.inl (beh_beyond hX_wlen (BU h))
 have hfin:beh (stepAll C.gates X_FULL) C.output = TARGET_FULL:=by
   rw [← hGOAL_eq,beh,stepAll_eq,BB]
   congr 1; unfold X_FULL; rw [BB]
   apply List.map_congr_left; intro p _; exact hrep p.1 p.2
 have hb:=build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len Al C.output hfin) hs) hnot
 rw [← hTARGET_proper.2.2] at hb
 exact bound hb
lemma circuitLower {steps:Nat} (bound:SubRefute CELL_FULL steps 1) (C:Circuit) (hf:FanInTwo C) (_:NestedCover.ReadsBack 12 C)
   (hn:PEqualNP.NotBracket.notCount C ≤ 1)
   (hr:PEqualNP.Represents.Represents (fun (i j:Fin 6) => (440455019:Nat).testBit (6*i.val+j.val)) C):steps+1 ≤ C.size:=by
 have huc:uCount C.gates ≤ 1:=by
   refine le_trans (le_of_eq ?_) hn
   unfold uCount PEqualNP.NotBracket.notCount; congr 1
   apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
 by_contra h
 exact refute_core bound C (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) huc hr
end PEqualNP.Outside.V_meta_124611__k14_aux
namespace PEqualNP.Outside.V_meta_124611__k14_aux.Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=
 ⟨[⟨.or,[0,10]⟩,⟨.or,[1,2]⟩,⟨.or,[6,11]⟩,⟨.or,[1,9]⟩,⟨.or,[4,14]⟩,⟨.or,[12,16]⟩,⟨.or,[3,16]⟩,⟨.or,[8,9]⟩,⟨.or,[7,15]⟩,⟨.and,[17,20]⟩,⟨.and,[13,19]⟩,⟨.and,[12,18]⟩,⟨.or,[22,23]⟩,⟨.or,[21,24]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp [PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
lemma oneNot:PEqualNP.NotBracket.notCount wit ≤ 1:=by decide
end PEqualNP.Outside.V_meta_124611__k14_aux.Wit
namespace PEqualNP.Outside.V_meta_124611__k14_aux
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 PEqualNP.NotBracket.notCount C ≤ 1 ∧
 C.size ≤ 14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 440455019 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,oneNot,by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_124611__k14_aux

open PEqualNP.Outside.V_meta_124611__k14_aux in
theorem PEqualNP.Outside.V_meta_124611__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 440455019 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 440455019 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨upper14, ?_⟩
  intro C hf hr hn hp
  exact circuitLower (InputCases.full (⟨top1951, top1967, top1975, top1979, top1981, top1982, top1983, top2015, top2031, top2039, top2043, top2045, top2046, top2047, top3039, top3055, top3063, top3067, top3069, top3070, top3071, top3551, top3567, top3575, top3579, top3581, top3582, top3583, top3807, top3823, top3831, top3835, top3837, top3838, top3839, top3935, top3951, top3959, top3963, top3965, top3966, top3967, top3999, top4015, top4023, top4027, top4029, top4030, top4031, top4063, top4079, top4087, top4091, top4093, top4094, top4095⟩ : InputCases 13)) C hf hr hn hp
