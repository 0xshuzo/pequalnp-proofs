import PEqualNP.Defs
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace PEqualNP.Outside.L_meta_10025_branch
open scoped BigOperators
section
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem price (S C E : Finset X) (tag : J → X → Bool) (wt : J → Nat) (m : Nat)
    (inside : C ⊆ S) (outside : Disjoint E S)
    (hit : ∀ j, ∃ p∈S, tag j p=true)
    (fresh : ∀ j p, tag j p=true → p∉C)
    (load : ∀ p, p∉C → p∉E → (∑j, if tag j p=true then wt j else 0) ≤ m) :
    (∑ j,wt j) ≤ m*(S.card-C.card) := by
  classical
  let B := S \ C
  let cost (j : J) (p : X) := if tag j p = true then wt j else 0
  have one (j : J) : wt j ≤ ∑p∈B,cost j p := by
    obtain ⟨p,hp,hj⟩ := hit j
    have mem : p∈B := Finset.mem_sdiff.mpr ⟨hp,fresh j p hj⟩
    have bound := Finset.single_le_sum (f:=cost j) (fun u _ => Nat.zero_le (cost j u)) mem
    simpa [cost,hj] using bound
  have low : (∑ j,wt j) ≤ ∑j,∑p∈B,cost j p := Finset.sum_le_sum (fun j _ => one j)
  rw [Finset.sum_comm] at low
  have high : (∑p∈B,∑j,cost j p) ≤ ∑_p∈B,m := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hs,hc⟩ := Finset.mem_sdiff.mp hp
    exact load p hc (fun he => (Finset.disjoint_left.mp outside) he hs)
  have both := low.trans high
  simpa [B,Finset.card_sdiff_of_subset inside,Nat.mul_comm] using both
end


namespace Points

abbrev H := Fin 25

abbrev J := Fin 30

abbrev Slot := Fin 15

structure Test where
  primary : H
  secondary : J
  tags : Nat

def tests : Fin 75 → Test := ![⟨5,24,4400⟩,
⟨9,13,4648⟩,
⟨13,12,10756⟩,
⟨12,21,20514⟩,
⟨14,5,20545⟩,
⟨1,27,21506⟩,
⟨1,27,28674⟩,
⟨11,14,43024⟩,
⟨11,14,43072⟩,
⟨10,17,66596⟩,
⟨10,1,68610⟩,
⟨10,17,74756⟩,
⟨6,10,81985⟩,
⟨6,10,82112⟩,
⟨4,20,131601⟩,
⟨11,2,133252⟩,
⟨17,24,135440⟩,
⟨4,20,139281⟩,
⟨17,24,200720⟩,
⟨2,19,263300⟩,
⟨13,12,272896⟩,
⟨12,21,282656⟩,
⟨14,5,282688⟩,
⟨17,3,393480⟩,
⟨17,3,401416⟩,
⟨18,18,409664⟩,
⟨3,4,524824⟩,
⟨19,0,558081⟩,
⟨20,25,1048587⟩,
⟨20,25,1048602⟩,
⟨17,24,1179920⟩,
⟨17,24,1245200⟩,
⟨18,18,1327168⟩,
⟨19,0,1573889⟩,
⟨10,1,2100226⟩,
⟨9,13,2101792⟩,
⟨12,7,2150400⟩,
⟨2,19,2360324⟩,
⟨21,6,2621570⟩,
⟨19,7,2621700⟩,
⟨19,7,2638080⟩,
⟨19,7,2654212⟩,
⟨19,7,2670592⟩,
⟨21,6,3670144⟩,
⟨12,21,4198434⟩,
⟨11,14,4204560⟩,
⟨11,14,4204608⟩,
⟨14,14,4218944⟩,
⟨11,2,4327552⟩,
⟨12,21,4460576⟩,
⟨3,29,7340040⟩,
⟨0,22,8388677⟩,
⟨7,9,8388784⟩,
⟨23,26,8388832⟩,
⟨23,26,8389056⟩,
⟨23,26,8389216⟩,
⟨23,26,8389440⟩,
⟨7,9,8390816⟩,
⟨5,16,8392738⟩,
⟨5,16,8393248⟩,
⟨6,10,8405057⟩,
⟨6,10,8405184⟩,
⟨5,16,8421410⟩,
⟨5,16,8421920⟩,
⟨23,17,8454180⟩,
⟨0,22,8912961⟩,
⟨3,29,13631496⟩,
⟨10,17,16778276⟩,
⟨10,17,16786436⟩,
⟨14,5,16797697⟩,
⟨14,5,17059840⟩,
⟨3,4,17302024⟩,
⟨3,29,19922952⟩,
⟨3,29,26214408⟩,
⟨6,29,26214464⟩]

def old (t : Slot) (i : H) : Bool := ((![207104,21102616,1605896,19465216,4230148,37024,8716352,4215296,8388897,16793666,9778,1050833,3543042,10486412,811013] : Fin 15 → Nat) t).testBit i.val

def incident (i : H) (j : J) : Bool := ((![34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : Fin 25 → Nat) i).testBit j.val

def tag (t : Fin 75) (p : H) : Bool := (tests t).tags.testBit p.val

theorem checked : ∀ t : Fin 75, let w := tests t
  incident w.primary w.secondary = false ∧ tag t w.primary = true ∧
  ∀ s, old s w.primary = true → ∃ p : H, tag t p = true ∧ old s p = true ∧ incident p w.secondary = true := by decide +kernel

theorem hit_tests (S : Finset H) (bank : Slot → Finset H)
    (same : ∀ i : H, i∉S → ∀ t, old t i = true ↔ i∈bank t)
    (physical : ∀ i j, incident i j=false → ∃ t, i∈bank t ∧ ∀ p∈bank t, incident p j=false)
    (t : Fin 75) : ∃ p∈S, tag t p = true := by
  by_contra miss
  have off (p : H) (hp : tag t p=true) : p∉S := fun hs => miss ⟨p,hs,hp⟩
  obtain ⟨free,trig,obstruction⟩ := checked t
  obtain ⟨s,hm,ok⟩ := physical _ _ free
  obtain ⟨p,hp,was,on⟩ := obstruction s ((same _ (off _ trig) s).mpr hm)
  have bad := ok p ((same p (off p hp) s).mp was)
  rw [bad] at on
  contradiction

private def L2i : Fin 21 → Fin 75 := ![0,7,10,11,19,20,27,28,29,38,39,40,43,45,50,63,66,69,70,71,73]

private def L2w : Fin 21 → Nat := ![18,11,20,20,66,4,7,54,6,33,27,18,14,78,21,95,14,52,43,14,4]

private def L2t (a : Fin 21) (p : H) := tag (L2i a) p

private theorem L2checked :
    ({6,17} : Finset H).card = 2 ∧ (∑a,L2w a)=619 ∧
    (∀ a p, L2t a p=true → p∉({6,17} : Finset H)) ∧
    (∀ p : H, p∉({6,17} : Finset H) → p∉(∅ : Finset H) → (∑ a, if L2t a p=true then L2w a else 0) ≤ 113) := by decide +kernel

private theorem L2 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 7) (inc6 : (6:H)∈S) (inc17 : (17:H)∈S)  : False := by
  obtain ⟨card,total,fresh,load⟩ := L2checked
  have bound := price S ({6,17} : Finset H) (∅ : Finset H) L2t L2w 113 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by simp) (fun a => hit (L2i a)) fresh load
  rw [card,total] at bound
  omega

private def L3i : Fin 22 → Fin 75 := ![6,10,11,14,23,24,31,33,36,37,38,39,40,41,44,48,58,62,63,66,68,69]

private def L3w : Fin 22 → Nat := ![7,8,1,9,18,10,23,5,1,4,8,8,6,5,4,24,2,3,23,4,14,18]

private def L3t (a : Fin 22) (p : H) := tag (L3i a) p

private theorem L3checked :
    ({6} : Finset H).card = 1 ∧ (∑a,L3w a)=205 ∧
    (∀ a p, L3t a p=true → p∉({6} : Finset H)) ∧
    (∀ p : H, p∉({6} : Finset H) → p∉({17} : Finset H) → (∑ a, if L3t a p=true then L3w a else 0) ≤ 32) := by decide +kernel

private theorem L3 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 7) (inc6 : (6:H)∈S) (exc17 : (17:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L3checked
  have bound := price S ({6} : Finset H) ({17} : Finset H) L3t L3w 32 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L3i a)) fresh load
  rw [card,total] at bound
  omega

private def L5i : Fin 17 → Fin 75 := ![8,10,11,14,19,27,28,31,37,38,39,44,49,51,54,71,72]

private def L5w : Fin 17 → Nat := ![20,4,4,11,1,4,5,13,11,3,4,12,12,4,20,13,6]

private def L5t (a : Fin 17) (p : H) := tag (L5i a) p

private theorem L5checked :
    ({14} : Finset H).card = 1 ∧ (∑a,L5w a)=147 ∧
    (∀ a p, L5t a p=true → p∉({14} : Finset H)) ∧
    (∀ p : H, p∉({14} : Finset H) → p∉({6} : Finset H) → (∑ a, if L5t a p=true then L5w a else 0) ≤ 24) := by decide +kernel

private theorem L5 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 7) (inc14 : (14:H)∈S) (exc6 : (6:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L5checked
  have bound := price S ({14} : Finset H) ({6} : Finset H) L5t L5w 24 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L5i a)) fresh load
  rw [card,total] at bound
  omega

private def L6i : Fin 8 → Fin 75 := ![4,13,25,29,42,47,56,67]

private def L6w : Fin 8 → Nat := ![1,1,1,1,1,1,1,1]

private def L6t (a : Fin 8) (p : H) := tag (L6i a) p

private theorem L6checked :
    (∅ : Finset H).card = 0 ∧ (∑a,L6w a)=8 ∧
    (∀ a p, L6t a p=true → p∉(∅ : Finset H)) ∧
    (∀ p : H, p∉(∅ : Finset H) → p∉({6,14} : Finset H) → (∑ a, if L6t a p=true then L6w a else 0) ≤ 1) := by decide +kernel

private theorem L6 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 7)  (exc6 : (6:H)∉S) (exc14 : (14:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L6checked
  have bound := price S (∅ : Finset H) ({6,14} : Finset H) L6t L6w 1 (by exact Finset.empty_subset _) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L6i a)) fresh load
  rw [card,total] at bound
  omega

theorem necessary (S : Finset H) (bank : Slot → Finset H)
    (same : ∀ i : H, i∉S → ∀ t, old t i = true ↔ i∈bank t)
    (physical : ∀ i j, incident i j=false → ∃ t, i∈bank t ∧ ∀ p∈bank t, incident p j=false) :
    8 ≤ S.card := by
  have hit := hit_tests S bank same physical
  by_contra! small
  have small : S.card ≤ 7 := by omega
  by_cases h6 : (6:H)∈S
  · by_cases h17 : (17:H)∈S
    · exact L2 S hit small h6 h17
    · exact L3 S hit small h6 h17
  · by_cases h14 : (14:H)∈S
    · exact L5 S hit small h14 h6
    · exact L6 S hit small h6 h14

end Points

namespace Lines

abbrev H := Fin 30

abbrev J := Fin 25

abbrev Slot := Fin 15

structure Test where
  primary : H
  secondary : J
  tags : Nat

def tests : Fin 155 → Test := ![⟨12,13,4168⟩,
⟨6,21,8258⟩,
⟨13,9,8464⟩,
⟨10,6,17442⟩,
⟨0,19,32849⟩,
⟨2,11,33286⟩,
⟨2,11,36870⟩,
⟨2,11,37380⟩,
⟨0,19,41025⟩,
⟨7,19,41152⟩,
⟨14,11,49666⟩,
⟨14,11,53248⟩,
⟨7,12,65668⟩,
⟨7,12,73888⟩,
⟨16,5,74241⟩,
⟨13,9,77840⟩,
⟨17,23,132104⟩,
⟨16,5,197121⟩,
⟨17,23,198144⟩,
⟨3,17,264204⟩,
⟨3,17,264712⟩,
⟨18,18,266272⟩,
⟨10,6,279554⟩,
⟨1,10,524547⟩,
⟨1,10,526339⟩,
⟨6,21,532672⟩,
⟨17,10,655616⟩,
⟨18,18,786472⟩,
⟨6,21,1048642⟩,
⟨20,4,1049104⟩,
⟨3,17,1050636⟩,
⟨3,17,1051144⟩,
⟨12,13,1069120⟩,
⟨13,9,1122304⟩,
⟨3,17,1312776⟩,
⟨20,4,1572880⟩,
⟨6,21,1573056⟩,
⟨5,14,2097328⟩,
⟨5,14,2098208⟩,
⟨21,12,2105380⟩,
⟨14,14,2113552⟩,
⟨21,12,2162720⟩,
⟨16,5,2163201⟩,
⟨5,14,2359328⟩,
⟨14,14,2376704⟩,
⟨10,6,4195360⟩,
⟨22,0,4227073⟩,
⟨7,19,4235392⟩,
⟨17,23,4325896⟩,
⟨17,23,4391424⟩,
⟨17,23,4391936⟩,
⟨10,6,4457474⟩,
⟨19,2,4718596⟩,
⟨1,10,4718850⟩,
⟨1,10,4720642⟩,
⟨17,10,4851712⟩,
⟨19,2,4853760⟩,
⟨22,0,5243905⟩,
⟨9,7,8389124⟩,
⟨2,11,8392710⟩,
⟨4,3,8396824⟩,
⟨14,11,8438272⟩,
⟨4,3,8658960⟩,
⟨24,5,16785921⟩,
⟨24,17,17041412⟩,
⟨24,17,17041920⟩,
⟨24,17,17827840⟩,
⟨21,12,18882564⟩,
⟨24,5,18883072⟩,
⟨21,12,18939908⟩,
⟨4,3,33554712⟩,
⟨25,20,33558529⟩,
⟨25,20,33816577⟩,
⟨4,3,33816848⟩,
⟨19,2,34078724⟩,
⟨19,2,34213888⟩,
⟨22,0,37749760⟩,
⟨4,3,41943064⟩,
⟨4,3,41951248⟩,
⟨4,3,42205200⟩,
⟨20,4,51380736⟩,
⟨20,4,51904512⟩,
⟨9,7,67109444⟩,
⟨10,6,67109920⟩,
⟨26,23,67110400⟩,
⟨26,23,67175424⟩,
⟨16,5,67182592⟩,
⟨16,5,67305473⟩,
⟨10,6,67372034⟩,
⟨9,7,67633664⟩,
⟨16,5,69271552⟩,
⟨26,23,71303688⟩,
⟨26,23,71368712⟩,
⟨24,5,83886081⟩,
⟨24,5,85983744⟩,
⟨24,5,85991424⟩,
⟨5,14,134217904⟩,
⟨1,10,134217987⟩,
⟨5,14,134218800⟩,
⟨27,1,134219778⟩,
⟨12,13,134221832⟩,
⟨7,12,134226052⟩,
⟨7,12,134226080⟩,
⟨2,11,134251012⟩,
⟨2,11,134254596⟩,
⟨14,11,134267392⟩,
⟨7,12,134283424⟩,
⟨17,10,134349057⟩,
⟨17,10,134351104⟩,
⟨5,14,134479920⟩,
⟨14,14,134496272⟩,
⟨14,14,134497280⟩,
⟨1,10,134742274⟩,
⟨12,13,135286784⟩,
⟨27,1,136314944⟩,
⟨21,12,136323076⟩,
⟨14,14,136332288⟩,
⟨21,12,136380416⟩,
⟨1,10,138412290⟩,
⟨17,10,138543360⟩,
⟨17,10,138545152⟩,
⟨2,11,142610436⟩,
⟨14,11,142623232⟩,
⟨14,11,142626816⟩,
⟨27,1,169869314⟩,
⟨0,19,268435537⟩,
⟨7,19,268435648⟩,
⟨0,19,268443713⟩,
⟨18,18,268697608⟩,
⟨3,17,269484044⟩,
⟨3,17,269484552⟩,
⟨0,19,272629777⟩,
⟨0,19,272629825⟩,
⟨7,19,272629904⟩,
⟨0,19,272637953⟩,
⟨7,19,272638080⟩,
⟨7,19,272662656⟩,
⟨24,17,285475328⟩,
⟨24,17,285476864⟩,
⟨24,17,286261760⟩,
⟨29,6,536870946⟩,
⟨29,3,537141504⟩,
⟨29,6,541327362⟩,
⟨29,3,545267720⟩,
⟨29,3,545267968⟩,
⟨29,3,545529856⟩,
⟨25,20,570429504⟩,
⟨25,20,570687552⟩,
⟨29,3,570687744⟩,
⟨29,3,578813952⟩,
⟨26,23,603980808⟩,
⟨29,6,604241952⟩,
⟨26,23,608174088⟩,
⟨29,6,608174112⟩,
⟨29,6,608436224⟩]

def old (t : Slot) (i : H) : Bool := ((![577314865,205591747,138020390,103109132,85206136,575969562,177252565,315230795,411849046,286831373,813991076,270739848,79873296,421578785,629213954] : Fin 15 → Nat) t).testBit i.val

def incident (i : H) (j : J) : Bool := ((![34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : Fin 25 → Nat) j).testBit i.val

def tag (t : Fin 155) (p : H) : Bool := (tests t).tags.testBit p.val

theorem checked : ∀ t : Fin 155, let w := tests t
  incident w.primary w.secondary = false ∧ tag t w.primary = true ∧
  ∀ s, old s w.primary = true → ∃ p : H, tag t p = true ∧ old s p = true ∧ incident p w.secondary = true := by decide +kernel

theorem hit_tests (S : Finset H) (bank : Slot → Finset H)
    (same : ∀ i : H, i∉S → ∀ t, old t i = true ↔ i∈bank t)
    (physical : ∀ i j, incident i j=false → ∃ t, i∈bank t ∧ ∀ p∈bank t, incident p j=false)
    (t : Fin 155) : ∃ p∈S, tag t p = true := by
  by_contra miss
  have off (p : H) (hp : tag t p=true) : p∉S := fun hs => miss ⟨p,hs,hp⟩
  obtain ⟨free,trig,obstruction⟩ := checked t
  obtain ⟨s,hm,ok⟩ := physical _ _ free
  obtain ⟨p,hp,was,on⟩ := obstruction s ((same _ (off _ trig) s).mpr hm)
  have bad := ok p ((same p (off p hp) s).mp was)
  rw [bad] at on
  contradiction

private def L5i : Fin 23 → Fin 155 := ![1,11,16,25,27,40,41,45,46,54,55,56,63,72,77,78,79,99,106,117,122,126,137]

private def L5w : Fin 23 → Nat := ![1,11,10,1,1,1,8,3,2,5,1,2,10,1,2,1,9,7,1,4,1,11,2]

private def L5t (a : Fin 23) (p : H) := tag (L5i a) p

private theorem L5checked :
    ({8,20,26,29,2} : Finset H).card = 5 ∧ (∑a,L5w a)=95 ∧
    (∀ a p, L5t a p=true → p∉({8,20,26,29,2} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26,29,2} : Finset H) → p∉(∅ : Finset H) → (∑ a, if L5t a p=true then L5w a else 0) ≤ 13) := by decide +kernel

private theorem L5 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (inc29 : (29:H)∈S) (inc2 : (2:H)∈S)  : False := by
  obtain ⟨card,total,fresh,load⟩ := L5checked
  have bound := price S ({8,20,26,29,2} : Finset H) (∅ : Finset H) L5t L5w 13 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) (by simp) (fun a => hit (L5i a)) fresh load
  rw [card,total] at bound
  omega

private def L6i : Fin 19 → Fin 155 := ![1,11,12,16,21,39,40,45,46,58,64,67,74,99,100,109,125,128,132]

private def L6w : Fin 19 → Nat := ![2,4,6,3,1,1,2,3,2,6,2,3,6,4,1,1,3,2,1]

private def L6t (a : Fin 19) (p : H) := tag (L6i a) p

private theorem L6checked :
    ({8,20,26,29} : Finset H).card = 4 ∧ (∑a,L6w a)=53 ∧
    (∀ a p, L6t a p=true → p∉({8,20,26,29} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26,29} : Finset H) → p∉({2} : Finset H) → (∑ a, if L6t a p=true then L6w a else 0) ≤ 6) := by decide +kernel

private theorem L6 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (inc29 : (29:H)∈S) (exc2 : (2:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L6checked
  have bound := price S ({8,20,26,29} : Finset H) ({2} : Finset H) L6t L6w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L6i a)) fresh load
  rw [card,total] at bound
  omega

private def L9i : Fin 22 → Fin 155 := ![11,12,18,24,38,40,46,52,56,63,75,98,99,101,104,117,133,137,138,140,145,149]

private def L9w : Fin 22 → Nat := ![3,2,4,2,2,4,3,1,1,2,2,1,1,3,1,1,2,1,4,4,2,5]

private def L9t (a : Fin 22) (p : H) := tag (L9i a) p

private theorem L9checked :
    ({8,20,26,6,3} : Finset H).card = 5 ∧ (∑a,L9w a)=51 ∧
    (∀ a p, L9t a p=true → p∉({8,20,26,6,3} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26,6,3} : Finset H) → p∉({29} : Finset H) → (∑ a, if L9t a p=true then L9w a else 0) ≤ 7) := by decide +kernel

private theorem L9 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (inc6 : (6:H)∈S) (inc3 : (3:H)∈S) (exc29 : (29:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L9checked
  have bound := price S ({8,20,26,6,3} : Finset H) ({29} : Finset H) L9t L9w 7 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L9i a)) fresh load
  rw [card,total] at bound
  omega

private def L10i : Fin 13 → Fin 155 := ![12,14,16,40,46,65,74,100,136,138,140,143,149]

private def L10w : Fin 13 → Nat := ![1,1,2,2,1,1,1,2,1,1,2,1,1]

private def L10t (a : Fin 13) (p : H) := tag (L10i a) p

private theorem L10checked :
    ({8,20,26,6} : Finset H).card = 4 ∧ (∑a,L10w a)=17 ∧
    (∀ a p, L10t a p=true → p∉({8,20,26,6} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26,6} : Finset H) → p∉({29,3} : Finset H) → (∑ a, if L10t a p=true then L10w a else 0) ≤ 2) := by decide +kernel

private theorem L10 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (inc6 : (6:H)∈S) (exc29 : (29:H)∉S) (exc3 : (3:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L10checked
  have bound := price S ({8,20,26,6} : Finset H) ({29,3} : Finset H) L10t L10w 2 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L10i a)) fresh load
  rw [card,total] at bound
  omega

private def L12i : Fin 17 → Fin 155 := ![0,1,11,12,16,18,25,41,61,64,65,74,105,114,125,140,149]

private def L12w : Fin 17 → Nat := ![2,1,4,1,4,2,5,1,1,4,2,1,1,5,6,5,5]

private def L12t (a : Fin 17) (p : H) := tag (L12i a) p

private theorem L12checked :
    ({8,20,26,22} : Finset H).card = 4 ∧ (∑a,L12w a)=50 ∧
    (∀ a p, L12t a p=true → p∉({8,20,26,22} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26,22} : Finset H) → p∉({29,6} : Finset H) → (∑ a, if L12t a p=true then L12w a else 0) ≤ 6) := by decide +kernel

private theorem L12 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (inc22 : (22:H)∈S) (exc29 : (29:H)∉S) (exc6 : (6:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L12checked
  have bound := price S ({8,20,26,22} : Finset H) ({29,6} : Finset H) L12t L12w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L12i a)) fresh load
  rw [card,total] at bound
  omega

private def L13i : Fin 16 → Fin 155 := ![0,1,40,45,46,49,52,65,110,117,120,126,142,145,147,149]

private def L13w : Fin 16 → Nat := ![12,11,9,12,12,6,12,6,3,3,6,12,1,1,1,11]

private def L13t (a : Fin 16) (p : H) := tag (L13i a) p

private theorem L13checked :
    ({8,20,26} : Finset H).card = 3 ∧ (∑a,L13w a)=118 ∧
    (∀ a p, L13t a p=true → p∉({8,20,26} : Finset H)) ∧
    (∀ p : H, p∉({8,20,26} : Finset H) → p∉({29,6,22} : Finset H) → (∑ a, if L13t a p=true then L13w a else 0) ≤ 12) := by decide +kernel

private theorem L13 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc26 : (26:H)∈S) (exc29 : (29:H)∉S) (exc6 : (6:H)∉S) (exc22 : (22:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L13checked
  have bound := price S ({8,20,26} : Finset H) ({29,6,22} : Finset H) L13t L13w 12 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L13i a)) fresh load
  rw [card,total] at bound
  omega

private def L16i : Fin 19 → Fin 155 := ![1,6,11,12,16,19,40,43,77,83,86,93,99,104,120,126,128,149,154]

private def L16w : Fin 19 → Nat := ![2,5,3,2,3,1,6,3,3,6,7,9,2,1,6,7,2,6,3]

private def L16t (a : Fin 19) (p : H) := tag (L16i a) p

private theorem L16checked :
    ({8,20,9,19} : Finset H).card = 4 ∧ (∑a,L16w a)=77 ∧
    (∀ a p, L16t a p=true → p∉({8,20,9,19} : Finset H)) ∧
    (∀ p : H, p∉({8,20,9,19} : Finset H) → p∉({26} : Finset H) → (∑ a, if L16t a p=true then L16w a else 0) ≤ 9) := by decide +kernel

private theorem L16 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc9 : (9:H)∈S) (inc19 : (19:H)∈S) (exc26 : (26:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L16checked
  have bound := price S ({8,20,9,19} : Finset H) ({26} : Finset H) L16t L16w 9 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L16i a)) fresh load
  rw [card,total] at bound
  omega

private def L17i : Fin 21 → Fin 155 := ![11,16,25,40,52,55,56,62,74,83,86,90,93,96,99,114,126,128,140,149,151]

private def L17w : Fin 21 → Nat := ![6,4,2,1,4,2,1,3,3,3,2,5,7,1,5,1,4,3,2,4,1]

private def L17t (a : Fin 21) (p : H) := tag (L17i a) p

private theorem L17checked :
    ({8,20,9} : Finset H).card = 3 ∧ (∑a,L17w a)=64 ∧
    (∀ a p, L17t a p=true → p∉({8,20,9} : Finset H)) ∧
    (∀ p : H, p∉({8,20,9} : Finset H) → p∉({26,19} : Finset H) → (∑ a, if L17t a p=true then L17w a else 0) ≤ 7) := by decide +kernel

private theorem L17 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (inc9 : (9:H)∈S) (exc26 : (26:H)∉S) (exc19 : (19:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L17checked
  have bound := price S ({8,20,9} : Finset H) ({26,19} : Finset H) L17t L17w 7 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L17i a)) fresh load
  rw [card,total] at bound
  omega

private def L18i : Fin 20 → Fin 155 := ![11,20,37,58,72,82,84,86,89,91,93,94,96,99,125,126,133,140,149,151]

private def L18w : Fin 20 → Nat := ![4,1,1,2,2,2,4,4,4,3,1,3,1,3,1,1,1,1,2,1]

private def L18t (a : Fin 20) (p : H) := tag (L18i a) p

private theorem L18checked :
    ({8,20} : Finset H).card = 2 ∧ (∑a,L18w a)=42 ∧
    (∀ a p, L18t a p=true → p∉({8,20} : Finset H)) ∧
    (∀ p : H, p∉({8,20} : Finset H) → p∉({26,9} : Finset H) → (∑ a, if L18t a p=true then L18w a else 0) ≤ 4) := by decide +kernel

private theorem L18 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc20 : (20:H)∈S) (exc26 : (26:H)∉S) (exc9 : (9:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L18checked
  have bound := price S ({8,20} : Finset H) ({26,9} : Finset H) L18t L18w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L18i a)) fresh load
  rw [card,total] at bound
  omega

private def L22i : Fin 21 → Fin 155 := ![11,24,33,38,43,46,52,66,74,87,88,93,99,111,113,117,121,126,140,145,149]

private def L22w : Fin 21 → Nat := ![16,1,20,13,9,8,16,11,6,2,9,13,12,2,6,2,2,24,2,4,18]

private def L22t (a : Fin 21) (p : H) := tag (L22i a) p

private theorem L22checked :
    ({8,3,9,4} : Finset H).card = 4 ∧ (∑a,L22w a)=196 ∧
    (∀ a p, L22t a p=true → p∉({8,3,9,4} : Finset H)) ∧
    (∀ p : H, p∉({8,3,9,4} : Finset H) → p∉({20} : Finset H) → (∑ a, if L22t a p=true then L22w a else 0) ≤ 24) := by decide +kernel

private theorem L22 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc3 : (3:H)∈S) (inc9 : (9:H)∈S) (inc4 : (4:H)∈S) (exc20 : (20:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L22checked
  have bound := price S ({8,3,9,4} : Finset H) ({20} : Finset H) L22t L22w 24 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L22i a)) fresh load
  rw [card,total] at bound
  omega

private def L23i : Fin 22 → Fin 155 := ![12,21,28,33,35,40,46,57,62,66,72,83,85,87,104,109,125,126,133,140,149,151]

private def L23w : Fin 22 → Nat := ![1,1,22,19,33,33,1,10,14,33,14,17,6,7,32,1,1,10,22,11,19,3]

private def L23t (a : Fin 22) (p : H) := tag (L23i a) p

private theorem L23checked :
    ({8,3,9} : Finset H).card = 3 ∧ (∑a,L23w a)=310 ∧
    (∀ a p, L23t a p=true → p∉({8,3,9} : Finset H)) ∧
    (∀ p : H, p∉({8,3,9} : Finset H) → p∉({20,4} : Finset H) → (∑ a, if L23t a p=true then L23w a else 0) ≤ 33) := by decide +kernel

private theorem L23 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc3 : (3:H)∈S) (inc9 : (9:H)∈S) (exc20 : (20:H)∉S) (exc4 : (4:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L23checked
  have bound := price S ({8,3,9} : Finset H) ({20,4} : Finset H) L23t L23w 33 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L23i a)) fresh load
  rw [card,total] at bound
  omega

private def L25i : Fin 18 → Fin 155 := ![11,17,28,29,33,36,38,43,58,66,72,84,89,99,101,126,139,149]

private def L25w : Fin 18 → Nat := ![3,1,1,3,2,1,2,1,2,1,2,1,2,2,1,1,2,1]

private def L25t (a : Fin 18) (p : H) := tag (L25i a) p

private theorem L25checked :
    ({8,3,22} : Finset H).card = 3 ∧ (∑a,L25w a)=29 ∧
    (∀ a p, L25t a p=true → p∉({8,3,22} : Finset H)) ∧
    (∀ p : H, p∉({8,3,22} : Finset H) → p∉({20,9} : Finset H) → (∑ a, if L25t a p=true then L25w a else 0) ≤ 3) := by decide +kernel

private theorem L25 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc3 : (3:H)∈S) (inc22 : (22:H)∈S) (exc20 : (20:H)∉S) (exc9 : (9:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L25checked
  have bound := price S ({8,3,22} : Finset H) ({20,9} : Finset H) L25t L25w 3 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L25i a)) fresh load
  rw [card,total] at bound
  omega

private def L26i : Fin 18 → Fin 155 := ![11,28,29,43,46,49,52,57,58,66,76,89,113,114,135,140,149,154]

private def L26w : Fin 18 → Nat := ![1,2,3,2,2,3,1,1,2,3,2,2,2,1,3,1,1,1]

private def L26t (a : Fin 18) (p : H) := tag (L26i a) p

private theorem L26checked :
    ({8,3} : Finset H).card = 2 ∧ (∑a,L26w a)=33 ∧
    (∀ a p, L26t a p=true → p∉({8,3} : Finset H)) ∧
    (∀ p : H, p∉({8,3} : Finset H) → p∉({20,9,22} : Finset H) → (∑ a, if L26t a p=true then L26w a else 0) ≤ 3) := by decide +kernel

private theorem L26 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc3 : (3:H)∈S) (exc20 : (20:H)∉S) (exc9 : (9:H)∉S) (exc22 : (22:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L26checked
  have bound := price S ({8,3} : Finset H) ({20,9,22} : Finset H) L26t L26w 3 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L26i a)) fresh load
  rw [card,total] at bound
  omega

private def L28i : Fin 21 → Fin 155 := ![11,12,16,27,28,30,35,40,41,43,46,66,89,91,93,100,106,128,129,130,149]

private def L28w : Fin 21 → Nat := ![2,3,6,2,6,2,2,4,1,1,4,4,2,2,2,4,2,3,1,2,6]

private def L28t (a : Fin 21) (p : H) := tag (L28i a) p

private theorem L28checked :
    ({8,13} : Finset H).card = 2 ∧ (∑a,L28w a)=61 ∧
    (∀ a p, L28t a p=true → p∉({8,13} : Finset H)) ∧
    (∀ p : H, p∉({8,13} : Finset H) → p∉({20,3} : Finset H) → (∑ a, if L28t a p=true then L28w a else 0) ≤ 6) := by decide +kernel

private theorem L28 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (inc13 : (13:H)∈S) (exc20 : (20:H)∉S) (exc3 : (3:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L28checked
  have bound := price S ({8,13} : Finset H) ({20,3} : Finset H) L28t L28w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L28i a)) fresh load
  rw [card,total] at bound
  omega

private def L29i : Fin 20 → Fin 155 := ![1,11,16,30,33,35,40,43,46,66,72,81,91,95,100,102,129,130,135,143]

private def L29w : Fin 20 → Nat := ![4,3,4,3,4,3,1,1,1,1,3,1,2,2,1,3,1,2,1,4]

private def L29t (a : Fin 20) (p : H) := tag (L29i a) p

private theorem L29checked :
    ({8} : Finset H).card = 1 ∧ (∑a,L29w a)=45 ∧
    (∀ a p, L29t a p=true → p∉({8} : Finset H)) ∧
    (∀ p : H, p∉({8} : Finset H) → p∉({20,3,13} : Finset H) → (∑ a, if L29t a p=true then L29w a else 0) ≤ 4) := by decide +kernel

private theorem L29 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc8 : (8:H)∈S) (exc20 : (20:H)∉S) (exc3 : (3:H)∉S) (exc13 : (13:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L29checked
  have bound := price S ({8} : Finset H) ({20,3,13} : Finset H) L29t L29w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L29i a)) fresh load
  rw [card,total] at bound
  omega

private def L35i : Fin 21 → Fin 155 := ![5,10,16,19,26,28,30,43,61,66,74,83,93,97,103,116,126,128,148,149,150]

private def L35w : Fin 21 → Nat := ![1,5,3,1,11,1,6,10,5,7,3,4,7,7,3,4,13,1,2,9,3]

private def L35t (a : Fin 21) (p : H) := tag (L35i a) p

private theorem L35checked :
    ({12,16,22,4,13} : Finset H).card = 5 ∧ (∑a,L35w a)=106 ∧
    (∀ a p, L35t a p=true → p∉({12,16,22,4,13} : Finset H)) ∧
    (∀ p : H, p∉({12,16,22,4,13} : Finset H) → p∉({8} : Finset H) → (∑ a, if L35t a p=true then L35w a else 0) ≤ 14) := by decide +kernel

private theorem L35 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc16 : (16:H)∈S) (inc22 : (22:H)∈S) (inc4 : (4:H)∈S) (inc13 : (13:H)∈S) (exc8 : (8:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L35checked
  have bound := price S ({12,16,22,4,13} : Finset H) ({8} : Finset H) L35t L35w 14 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> contradiction) (fun a => hit (L35i a)) fresh load
  rw [card,total] at bound
  omega

private def L36i : Fin 20 → Fin 155 := ![1,10,16,26,30,38,66,72,74,83,93,95,99,101,102,105,126,128,129,144]

private def L36w : Fin 20 → Nat := ![2,3,1,5,3,3,2,5,1,2,1,3,1,1,1,3,4,1,1,6]

private def L36t (a : Fin 20) (p : H) := tag (L36i a) p

private theorem L36checked :
    ({12,16,22,4} : Finset H).card = 4 ∧ (∑a,L36w a)=49 ∧
    (∀ a p, L36t a p=true → p∉({12,16,22,4} : Finset H)) ∧
    (∀ p : H, p∉({12,16,22,4} : Finset H) → p∉({8,13} : Finset H) → (∑ a, if L36t a p=true then L36w a else 0) ≤ 6) := by decide +kernel

private theorem L36 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc16 : (16:H)∈S) (inc22 : (22:H)∈S) (inc4 : (4:H)∈S) (exc8 : (8:H)∉S) (exc13 : (13:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L36checked
  have bound := price S ({12,16,22,4} : Finset H) ({8,13} : Finset H) L36t L36w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L36i a)) fresh load
  rw [card,total] at bound
  omega

private def L37i : Fin 21 → Fin 155 := ![2,4,5,16,19,26,35,40,58,66,73,84,93,96,98,99,108,126,128,140,149]

private def L37w : Fin 21 → Nat := ![4,1,1,2,1,1,3,4,2,1,2,1,3,1,1,1,1,3,1,2,2]

private def L37t (a : Fin 21) (p : H) := tag (L37i a) p

private theorem L37checked :
    ({12,16,22} : Finset H).card = 3 ∧ (∑a,L37w a)=38 ∧
    (∀ a p, L37t a p=true → p∉({12,16,22} : Finset H)) ∧
    (∀ p : H, p∉({12,16,22} : Finset H) → p∉({8,4} : Finset H) → (∑ a, if L37t a p=true then L37w a else 0) ≤ 4) := by decide +kernel

private theorem L37 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc16 : (16:H)∈S) (inc22 : (22:H)∈S) (exc8 : (8:H)∉S) (exc4 : (4:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L37checked
  have bound := price S ({12,16,22} : Finset H) ({8,4} : Finset H) L37t L37w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L37i a)) fresh load
  rw [card,total] at bound
  omega

private def L39i : Fin 24 → Fin 155 := ![1,2,19,26,28,40,43,45,46,47,48,53,58,66,76,91,93,126,128,135,136,142,149,153]

private def L39w : Fin 24 → Nat := ![3,2,4,9,4,9,2,4,7,3,2,2,7,7,7,2,4,4,3,3,1,2,4,5]

private def L39t (a : Fin 24) (p : H) := tag (L39i a) p

private theorem L39checked :
    ({12,16,27} : Finset H).card = 3 ∧ (∑a,L39w a)=100 ∧
    (∀ a p, L39t a p=true → p∉({12,16,27} : Finset H)) ∧
    (∀ p : H, p∉({12,16,27} : Finset H) → p∉({8,22} : Finset H) → (∑ a, if L39t a p=true then L39w a else 0) ≤ 11) := by decide +kernel

private theorem L39 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc16 : (16:H)∈S) (inc27 : (27:H)∈S) (exc8 : (8:H)∉S) (exc22 : (22:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L39checked
  have bound := price S ({12,16,27} : Finset H) ({8,22} : Finset H) L39t L39w 11 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L39i a)) fresh load
  rw [card,total] at bound
  omega

private def L40i : Fin 16 → Fin 155 := ![2,46,52,66,76,96,102,114,118,119,122,128,135,152,153,154]

private def L40w : Fin 16 → Nat := ![3,6,6,6,6,3,1,6,6,6,6,4,2,2,2,2]

private def L40t (a : Fin 16) (p : H) := tag (L40i a) p

private theorem L40checked :
    ({12,16} : Finset H).card = 2 ∧ (∑a,L40w a)=67 ∧
    (∀ a p, L40t a p=true → p∉({12,16} : Finset H)) ∧
    (∀ p : H, p∉({12,16} : Finset H) → p∉({8,22,27} : Finset H) → (∑ a, if L40t a p=true then L40w a else 0) ≤ 6) := by decide +kernel

private theorem L40 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc16 : (16:H)∈S) (exc8 : (8:H)∉S) (exc22 : (22:H)∉S) (exc27 : (27:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L40checked
  have bound := price S ({12,16} : Finset H) ({8,22,27} : Finset H) L40t L40w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L40i a)) fresh load
  rw [card,total] at bound
  omega

private def L44i : Fin 18 → Fin 155 := ![2,4,12,26,41,46,52,66,86,92,106,110,114,117,119,126,128,149]

private def L44w : Fin 18 → Nat := ![1,9,7,7,8,2,4,11,10,1,3,1,1,2,4,1,10,11]

private def L44t (a : Fin 18) (p : H) := tag (L44i a) p

private theorem L44checked :
    ({12,10,1,9} : Finset H).card = 4 ∧ (∑a,L44w a)=93 ∧
    (∀ a p, L44t a p=true → p∉({12,10,1,9} : Finset H)) ∧
    (∀ p : H, p∉({12,10,1,9} : Finset H) → p∉({8,16} : Finset H) → (∑ a, if L44t a p=true then L44w a else 0) ≤ 11) := by decide +kernel

private theorem L44 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc10 : (10:H)∈S) (inc1 : (1:H)∈S) (inc9 : (9:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L44checked
  have bound := price S ({12,10,1,9} : Finset H) ({8,16} : Finset H) L44t L44w 11 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L44i a)) fresh load
  rw [card,total] at bound
  omega

private def L45i : Fin 15 → Fin 155 := ![12,14,29,31,41,49,58,65,70,80,89,105,126,128,149]

private def L45w : Fin 15 → Nat := ![1,4,2,1,4,4,3,3,2,1,4,4,3,1,1]

private def L45t (a : Fin 15) (p : H) := tag (L45i a) p

private theorem L45checked :
    ({12,10,1} : Finset H).card = 3 ∧ (∑a,L45w a)=38 ∧
    (∀ a p, L45t a p=true → p∉({12,10,1} : Finset H)) ∧
    (∀ p : H, p∉({12,10,1} : Finset H) → p∉({8,16,9} : Finset H) → (∑ a, if L45t a p=true then L45w a else 0) ≤ 4) := by decide +kernel

private theorem L45 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc10 : (10:H)∈S) (inc1 : (1:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc9 : (9:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L45checked
  have bound := price S ({12,10,1} : Finset H) ({8,16,9} : Finset H) L45t L45w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L45i a)) fresh load
  rw [card,total] at bound
  omega

private def L46i : Fin 16 → Fin 155 := ![2,10,12,26,28,41,46,49,53,92,93,99,118,128,138,149]

private def L46w : Fin 16 → Nat := ![5,4,5,4,5,5,1,1,1,1,4,4,1,4,1,5]

private def L46t (a : Fin 16) (p : H) := tag (L46i a) p

private theorem L46checked :
    ({12,10} : Finset H).card = 2 ∧ (∑a,L46w a)=51 ∧
    (∀ a p, L46t a p=true → p∉({12,10} : Finset H)) ∧
    (∀ p : H, p∉({12,10} : Finset H) → p∉({8,16,1} : Finset H) → (∑ a, if L46t a p=true then L46w a else 0) ≤ 5) := by decide +kernel

private theorem L46 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc10 : (10:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc1 : (1:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L46checked
  have bound := price S ({12,10} : Finset H) ({8,16,1} : Finset H) L46t L46w 5 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L46i a)) fresh load
  rw [card,total] at bound
  omega

private def L50i : Fin 16 → Fin 155 := ![12,16,26,28,40,45,52,66,85,98,99,111,114,126,128,149]

private def L50w : Fin 16 → Nat := ![5,1,5,3,5,5,1,3,6,1,3,1,1,1,5,6]

private def L50t (a : Fin 16) (p : H) := tag (L50i a) p

private theorem L50checked :
    ({12,13,0,9} : Finset H).card = 4 ∧ (∑a,L50w a)=52 ∧
    (∀ a p, L50t a p=true → p∉({12,13,0,9} : Finset H)) ∧
    (∀ p : H, p∉({12,13,0,9} : Finset H) → p∉({8,16,10} : Finset H) → (∑ a, if L50t a p=true then L50w a else 0) ≤ 6) := by decide +kernel

private theorem L50 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc13 : (13:H)∈S) (inc0 : (0:H)∈S) (inc9 : (9:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc10 : (10:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L50checked
  have bound := price S ({12,13,0,9} : Finset H) ({8,16,10} : Finset H) L50t L50w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L50i a)) fresh load
  rw [card,total] at bound
  omega

private def L51i : Fin 19 → Fin 155 := ![18,20,27,29,31,45,58,61,65,69,70,74,76,84,105,112,117,126,140]

private def L51w : Fin 19 → Nat := ![12,6,2,10,2,5,1,11,4,8,2,3,7,12,1,7,4,12,5]

private def L51t (a : Fin 19) (p : H) := tag (L51i a) p

private theorem L51checked :
    ({12,13,0} : Finset H).card = 3 ∧ (∑a,L51w a)=114 ∧
    (∀ a p, L51t a p=true → p∉({12,13,0} : Finset H)) ∧
    (∀ p : H, p∉({12,13,0} : Finset H) → p∉({8,16,10,9} : Finset H) → (∑ a, if L51t a p=true then L51w a else 0) ≤ 12) := by decide +kernel

private theorem L51 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc13 : (13:H)∈S) (inc0 : (0:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc10 : (10:H)∉S) (exc9 : (9:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L51checked
  have bound := price S ({12,13,0} : Finset H) ({8,16,10,9} : Finset H) L51t L51w 12 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L51i a)) fresh load
  rw [card,total] at bound
  omega

private def L52i : Fin 16 → Fin 155 := ![4,12,16,17,23,38,42,45,46,66,85,105,111,125,128,149]

private def L52w : Fin 16 → Nat := ![1,4,3,1,4,2,2,2,2,4,4,1,3,3,1,4]

private def L52t (a : Fin 16) (p : H) := tag (L52i a) p

private theorem L52checked :
    ({12,13} : Finset H).card = 2 ∧ (∑a,L52w a)=41 ∧
    (∀ a p, L52t a p=true → p∉({12,13} : Finset H)) ∧
    (∀ p : H, p∉({12,13} : Finset H) → p∉({8,16,10,0} : Finset H) → (∑ a, if L52t a p=true then L52w a else 0) ≤ 4) := by decide +kernel

private theorem L52 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (inc13 : (13:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc10 : (10:H)∉S) (exc0 : (0:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L52checked
  have bound := price S ({12,13} : Finset H) ({8,16,10,0} : Finset H) L52t L52w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L52i a)) fresh load
  rw [card,total] at bound
  omega

private def L53i : Fin 21 → Fin 155 := ![1,2,3,8,12,13,14,16,26,33,45,68,74,76,85,99,105,116,128,138,144]

private def L53w : Fin 21 → Nat := ![1,6,2,5,4,2,1,2,4,6,2,4,2,4,6,3,1,2,4,2,6]

private def L53t (a : Fin 21) (p : H) := tag (L53i a) p

private theorem L53checked :
    ({12} : Finset H).card = 1 ∧ (∑a,L53w a)=69 ∧
    (∀ a p, L53t a p=true → p∉({12} : Finset H)) ∧
    (∀ p : H, p∉({12} : Finset H) → p∉({8,16,10,13} : Finset H) → (∑ a, if L53t a p=true then L53w a else 0) ≤ 6) := by decide +kernel

private theorem L53 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc12 : (12:H)∈S) (exc8 : (8:H)∉S) (exc16 : (16:H)∉S) (exc10 : (10:H)∉S) (exc13 : (13:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L53checked
  have bound := price S ({12} : Finset H) ({8,16,10,13} : Finset H) L53t L53w 6 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L53i a)) fresh load
  rw [card,total] at bound
  omega

private def L58i : Fin 19 → Fin 155 := ![0,2,11,12,21,23,35,38,42,51,53,58,66,126,128,131,133,138,144]

private def L58w : Fin 19 → Nat := ![6,4,8,4,4,3,1,4,4,1,4,4,7,2,2,1,2,1,4]

private def L58t (a : Fin 19) (p : H) := tag (L58i a) p

private theorem L58checked :
    ({26,27,25,17} : Finset H).card = 4 ∧ (∑a,L58w a)=66 ∧
    (∀ a p, L58t a p=true → p∉({26,27,25,17} : Finset H)) ∧
    (∀ p : H, p∉({26,27,25,17} : Finset H) → p∉({8,12} : Finset H) → (∑ a, if L58t a p=true then L58w a else 0) ≤ 8) := by decide +kernel

private theorem L58 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc26 : (26:H)∈S) (inc27 : (27:H)∈S) (inc25 : (25:H)∈S) (inc17 : (17:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L58checked
  have bound := price S ({26,27,25,17} : Finset H) ({8,12} : Finset H) L58t L58w 8 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> contradiction) (fun a => hit (L58i a)) fresh load
  rw [card,total] at bound
  omega

private def L59i : Fin 16 → Fin 155 := ![2,11,16,17,21,26,40,41,46,49,58,59,66,126,140,141]

private def L59w : Fin 16 → Nat := ![1,1,3,1,1,3,2,1,2,1,1,2,3,3,1,2]

private def L59t (a : Fin 16) (p : H) := tag (L59i a) p

private theorem L59checked :
    ({26,27,25} : Finset H).card = 3 ∧ (∑a,L59w a)=28 ∧
    (∀ a p, L59t a p=true → p∉({26,27,25} : Finset H)) ∧
    (∀ p : H, p∉({26,27,25} : Finset H) → p∉({8,12,17} : Finset H) → (∑ a, if L59t a p=true then L59w a else 0) ≤ 3) := by decide +kernel

private theorem L59 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc26 : (26:H)∈S) (inc27 : (27:H)∈S) (inc25 : (25:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc17 : (17:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L59checked
  have bound := price S ({26,27,25} : Finset H) ({8,12,17} : Finset H) L59t L59w 3 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L59i a)) fresh load
  rw [card,total] at bound
  omega

private def L60i : Fin 21 → Fin 155 := ![0,2,11,12,20,26,31,41,59,66,68,70,71,76,80,126,128,138,140,148,149]

private def L60w : Fin 21 → Nat := ![2,8,10,2,2,10,3,8,8,4,2,2,10,10,3,8,1,1,2,6,2]

private def L60t (a : Fin 21) (p : H) := tag (L60i a) p

private theorem L60checked :
    ({26,27} : Finset H).card = 2 ∧ (∑a,L60w a)=104 ∧
    (∀ a p, L60t a p=true → p∉({26,27} : Finset H)) ∧
    (∀ p : H, p∉({26,27} : Finset H) → p∉({8,12,25} : Finset H) → (∑ a, if L60t a p=true then L60w a else 0) ≤ 10) := by decide +kernel

private theorem L60 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc26 : (26:H)∈S) (inc27 : (27:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc25 : (25:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L60checked
  have bound := price S ({26,27} : Finset H) ({8,12,25} : Finset H) L60t L60w 10 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L60i a)) fresh load
  rw [card,total] at bound
  omega

private def L62i : Fin 17 → Fin 155 := ![21,29,45,65,66,71,98,100,104,107,111,112,117,119,123,126,149]

private def L62w : Fin 17 → Nat := ![1,2,1,2,2,3,2,4,4,1,1,4,4,3,3,4,1]

private def L62t (a : Fin 17) (p : H) := tag (L62i a) p

private theorem L62checked :
    ({26,13} : Finset H).card = 2 ∧ (∑a,L62w a)=42 ∧
    (∀ a p, L62t a p=true → p∉({26,13} : Finset H)) ∧
    (∀ p : H, p∉({26,13} : Finset H) → p∉({8,12,27} : Finset H) → (∑ a, if L62t a p=true then L62w a else 0) ≤ 4) := by decide +kernel

private theorem L62 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc26 : (26:H)∈S) (inc13 : (13:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc27 : (27:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L62checked
  have bound := price S ({26,13} : Finset H) ({8,12,27} : Finset H) L62t L62w 4 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L62i a)) fresh load
  rw [card,total] at bound
  omega

private def L63i : Fin 12 → Fin 155 := ![2,11,33,45,71,100,101,108,112,114,137,144]

private def L63w : Fin 12 → Nat := ![1,1,1,1,1,1,1,1,1,1,1,1]

private def L63t (a : Fin 12) (p : H) := tag (L63i a) p

private theorem L63checked :
    ({26} : Finset H).card = 1 ∧ (∑a,L63w a)=12 ∧
    (∀ a p, L63t a p=true → p∉({26} : Finset H)) ∧
    (∀ p : H, p∉({26} : Finset H) → p∉({8,12,27,13} : Finset H) → (∑ a, if L63t a p=true then L63w a else 0) ≤ 1) := by decide +kernel

private theorem L63 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc26 : (26:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc27 : (27:H)∉S) (exc13 : (13:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L63checked
  have bound := price S ({26} : Finset H) ({8,12,27,13} : Finset H) L63t L63w 1 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L63i a)) fresh load
  rw [card,total] at bound
  omega

private def L67i : Fin 23 → Fin 155 := ![0,6,11,12,26,29,40,66,71,73,84,85,90,93,99,100,118,126,129,133,146,148,154]

private def L67w : Fin 23 → Nat := ![3,5,6,3,11,2,5,6,6,2,9,2,6,5,5,5,1,6,3,2,2,1,8]

private def L67t (a : Fin 23) (p : H) := tag (L67i a) p

private theorem L67checked :
    ({13,5,23} : Finset H).card = 3 ∧ (∑a,L67w a)=104 ∧
    (∀ a p, L67t a p=true → p∉({13,5,23} : Finset H)) ∧
    (∀ p : H, p∉({13,5,23} : Finset H) → p∉({8,12,26} : Finset H) → (∑ a, if L67t a p=true then L67w a else 0) ≤ 11) := by decide +kernel

private theorem L67 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc13 : (13:H)∈S) (inc5 : (5:H)∈S) (inc23 : (23:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc26 : (26:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L67checked
  have bound := price S ({13,5,23} : Finset H) ({8,12,26} : Finset H) L67t L67w 11 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> contradiction) (fun a => hit (L67i a)) fresh load
  rw [card,total] at bound
  omega

private def L68i : Fin 18 → Fin 155 := ![0,11,26,34,35,59,66,71,73,84,90,93,100,108,126,133,149,154]

private def L68w : Fin 18 → Nat := ![3,9,5,1,4,9,4,4,2,9,9,5,5,4,6,3,3,6]

private def L68t (a : Fin 18) (p : H) := tag (L68i a) p

private theorem L68checked :
    ({13,5} : Finset H).card = 2 ∧ (∑a,L68w a)=91 ∧
    (∀ a p, L68t a p=true → p∉({13,5} : Finset H)) ∧
    (∀ p : H, p∉({13,5} : Finset H) → p∉({8,12,26,23} : Finset H) → (∑ a, if L68t a p=true then L68w a else 0) ≤ 9) := by decide +kernel

private theorem L68 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc13 : (13:H)∈S) (inc5 : (5:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc26 : (26:H)∉S) (exc23 : (23:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L68checked
  have bound := price S ({13,5} : Finset H) ({8,12,26,23} : Finset H) L68t L68w 9 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L68i a)) fresh load
  rw [card,total] at bound
  omega

private def L69i : Fin 16 → Fin 155 := ![11,21,26,29,41,59,66,70,71,83,89,93,100,108,126,153]

private def L69w : Fin 16 → Nat := ![2,2,1,1,2,2,1,1,1,2,1,1,1,1,2,2]

private def L69t (a : Fin 16) (p : H) := tag (L69i a) p

private theorem L69checked :
    ({13} : Finset H).card = 1 ∧ (∑a,L69w a)=23 ∧
    (∀ a p, L69t a p=true → p∉({13} : Finset H)) ∧
    (∀ p : H, p∉({13} : Finset H) → p∉({8,12,26,5} : Finset H) → (∑ a, if L69t a p=true then L69w a else 0) ≤ 2) := by decide +kernel

private theorem L69 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12) (inc13 : (13:H)∈S) (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc26 : (26:H)∉S) (exc5 : (5:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L69checked
  have bound := price S ({13} : Finset H) ({8,12,26,5} : Finset H) L69t L69w 2 (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl <;> assumption) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L69i a)) fresh load
  rw [card,total] at bound
  omega

private def L70i : Fin 15 → Fin 155 := ![1,2,11,21,26,30,66,71,84,86,95,100,115,135,144]

private def L70w : Fin 15 → Nat := ![2,2,2,2,2,1,1,2,2,2,1,1,1,2,2]

private def L70t (a : Fin 15) (p : H) := tag (L70i a) p

private theorem L70checked :
    (∅ : Finset H).card = 0 ∧ (∑a,L70w a)=25 ∧
    (∀ a p, L70t a p=true → p∉(∅ : Finset H)) ∧
    (∀ p : H, p∉(∅ : Finset H) → p∉({8,12,26,13} : Finset H) → (∑ a, if L70t a p=true then L70w a else 0) ≤ 2) := by decide +kernel

private theorem L70 (S : Finset H) (hit : ∀ t,∃ p∈S,tag t p=true) (small : S.card ≤ 12)  (exc8 : (8:H)∉S) (exc12 : (12:H)∉S) (exc26 : (26:H)∉S) (exc13 : (13:H)∉S) : False := by
  obtain ⟨card,total,fresh,load⟩ := L70checked
  have bound := price S (∅ : Finset H) ({8,12,26,13} : Finset H) L70t L70w 2 (by exact Finset.empty_subset _) (by apply Finset.disjoint_left.mpr; intro p hp hs; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> contradiction) (fun a => hit (L70i a)) fresh load
  rw [card,total] at bound
  omega

theorem necessary (S : Finset H) (bank : Slot → Finset H)
    (same : ∀ i : H, i∉S → ∀ t, old t i = true ↔ i∈bank t)
    (physical : ∀ i j, incident i j=false → ∃ t, i∈bank t ∧ ∀ p∈bank t, incident p j=false) :
    13 ≤ S.card := by
  have hit := hit_tests S bank same physical
  by_contra! small
  have small : S.card ≤ 12 := by omega
  by_cases h8 : (8:H)∈S
  · by_cases h20 : (20:H)∈S
    · by_cases h26 : (26:H)∈S
      · by_cases h29 : (29:H)∈S
        · by_cases h2 : (2:H)∈S
          · exact L5 S hit small h8 h20 h26 h29 h2
          · exact L6 S hit small h8 h20 h26 h29 h2
        · by_cases h6 : (6:H)∈S
          · by_cases h3 : (3:H)∈S
            · exact L9 S hit small h8 h20 h26 h6 h3 h29
            · exact L10 S hit small h8 h20 h26 h6 h29 h3
          · by_cases h22 : (22:H)∈S
            · exact L12 S hit small h8 h20 h26 h22 h29 h6
            · exact L13 S hit small h8 h20 h26 h29 h6 h22
      · by_cases h9 : (9:H)∈S
        · by_cases h19 : (19:H)∈S
          · exact L16 S hit small h8 h20 h9 h19 h26
          · exact L17 S hit small h8 h20 h9 h26 h19
        · exact L18 S hit small h8 h20 h26 h9
    · by_cases h3 : (3:H)∈S
      · by_cases h9 : (9:H)∈S
        · by_cases h4 : (4:H)∈S
          · exact L22 S hit small h8 h3 h9 h4 h20
          · exact L23 S hit small h8 h3 h9 h20 h4
        · by_cases h22 : (22:H)∈S
          · exact L25 S hit small h8 h3 h22 h20 h9
          · exact L26 S hit small h8 h3 h20 h9 h22
      · by_cases h13 : (13:H)∈S
        · exact L28 S hit small h8 h13 h20 h3
        · exact L29 S hit small h8 h20 h3 h13
  · by_cases h12 : (12:H)∈S
    · by_cases h16 : (16:H)∈S
      · by_cases h22 : (22:H)∈S
        · by_cases h4 : (4:H)∈S
          · by_cases h13 : (13:H)∈S
            · exact L35 S hit small h12 h16 h22 h4 h13 h8
            · exact L36 S hit small h12 h16 h22 h4 h8 h13
          · exact L37 S hit small h12 h16 h22 h8 h4
        · by_cases h27 : (27:H)∈S
          · exact L39 S hit small h12 h16 h27 h8 h22
          · exact L40 S hit small h12 h16 h8 h22 h27
      · by_cases h10 : (10:H)∈S
        · by_cases h1 : (1:H)∈S
          · by_cases h9 : (9:H)∈S
            · exact L44 S hit small h12 h10 h1 h9 h8 h16
            · exact L45 S hit small h12 h10 h1 h8 h16 h9
          · exact L46 S hit small h12 h10 h8 h16 h1
        · by_cases h13 : (13:H)∈S
          · by_cases h0 : (0:H)∈S
            · by_cases h9 : (9:H)∈S
              · exact L50 S hit small h12 h13 h0 h9 h8 h16 h10
              · exact L51 S hit small h12 h13 h0 h8 h16 h10 h9
            · exact L52 S hit small h12 h13 h8 h16 h10 h0
          · exact L53 S hit small h12 h8 h16 h10 h13
    · by_cases h26 : (26:H)∈S
      · by_cases h27 : (27:H)∈S
        · by_cases h25 : (25:H)∈S
          · by_cases h17 : (17:H)∈S
            · exact L58 S hit small h26 h27 h25 h17 h8 h12
            · exact L59 S hit small h26 h27 h25 h8 h12 h17
          · exact L60 S hit small h26 h27 h8 h12 h25
        · by_cases h13 : (13:H)∈S
          · exact L62 S hit small h26 h13 h8 h12 h27
          · exact L63 S hit small h26 h8 h12 h27 h13
      · by_cases h13 : (13:H)∈S
        · by_cases h5 : (5:H)∈S
          · by_cases h23 : (23:H)∈S
            · exact L67 S hit small h13 h5 h23 h8 h12 h26
            · exact L68 S hit small h13 h5 h8 h12 h26 h23
          · exact L69 S hit small h13 h8 h12 h26 h5
        · exact L70 S hit small h8 h12 h26 h13

end Lines

end PEqualNP.Outside.L_meta_10025_branch
