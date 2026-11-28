import PEqualNP.Defs

namespace Crossed6
abbrev V := Fin 63
def words : List Nat := [7378697629483820646, 6148914691236517205, 3689348814741910323, 9187483429707480960, 1866207571659332070, 3086420214667356885, 5526845500683406515, 8680820740569200760, 2170205185142300190, 3255307777713450285, 5425512962855750475, 574217714356717560, 7034167000869790110, 5957508786450944685, 3804192357613253835, 9223372034707292160, 1844674408659445350, 3074457346334086485, 5534023221683368755, 35888609278066560, 7357164463916980710, 6136951821477161685, 3696526536597523635, 542551298180413560, 7053166850575572510, 5968064258509712685, 3797859074377993035, 8649154320617965560, 2189205037113041310, 3265863251030528685, 5419179678865503435, 9223231301513871360, 1844758848575497830, 3074504257398560085, 5533995075044684595, 36028247271538560, 7357080681120897510, 6136905275479337685, 3696554464196218035, 542675474527549560, 7053092344767290910, 5968022866394000685, 3797883909647420235, 8649031110623725560, 2189278963109585310, 3265904321028608685, 5419155036866655435, 140737488322560, 7378613186990827110, 6148867778740409685, 3689376962239574835, 9187343787452530560, 1866291357012302310, 3086466762085673685, 5526817572232416435, 8680696560432445560, 2170279693224353310, 3255349171092368685, 5425488126828399435, 574340928111085560, 7034093072617169310, 5957467715199488685, 3804217000364127435]
def word (p : V) : Nat := words.getD p.val 0
def B (p q : V) := (word p).testBit q.val
def support (w : Nat) : Finset V := Finset.univ.filter (fun i => w.testBit i.val)
def combine (p q : V) : V := ⟨min 62 (((p.val+1) ^^^ (q.val+1))-1), by omega⟩
def swap (q : Nat) := (q &&& 21)*2 + (q &&& 42)/2
def bits (q : Nat) := (Finset.univ : Finset (Fin 6)).filter (fun i => q.testBit i.val)
def correct (p : V) : Prop := ∀ q : V, B p q =
  (((bits (p.val+1) ∩ bits (swap (q.val+1))).card % 2) == 1)
def linear (p : V) : Prop := ∀ q : V, p ≠ q → word p ^^^ word q = word (combine p q)
instance (p : V) : Decidable (correct p) := by unfold correct; infer_instance
instance (p : V) : Decidable (linear p) := by unfold linear; infer_instance
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem row0 : correct 0 ∧ linear 0 ∧ (support (word 0)).card = 32 := by decide +kernel
theorem row1 : correct 1 ∧ linear 1 ∧ (support (word 1)).card = 32 := by decide +kernel
theorem row2 : correct 2 ∧ linear 2 ∧ (support (word 2)).card = 32 := by decide +kernel
theorem row3 : correct 3 ∧ linear 3 ∧ (support (word 3)).card = 32 := by decide +kernel
theorem row4 : correct 4 ∧ linear 4 ∧ (support (word 4)).card = 32 := by decide +kernel
theorem row5 : correct 5 ∧ linear 5 ∧ (support (word 5)).card = 32 := by decide +kernel
theorem row6 : correct 6 ∧ linear 6 ∧ (support (word 6)).card = 32 := by decide +kernel
theorem row7 : correct 7 ∧ linear 7 ∧ (support (word 7)).card = 32 := by decide +kernel
theorem row8 : correct 8 ∧ linear 8 ∧ (support (word 8)).card = 32 := by decide +kernel
theorem row9 : correct 9 ∧ linear 9 ∧ (support (word 9)).card = 32 := by decide +kernel
theorem row10 : correct 10 ∧ linear 10 ∧ (support (word 10)).card = 32 := by decide +kernel
theorem row11 : correct 11 ∧ linear 11 ∧ (support (word 11)).card = 32 := by decide +kernel
theorem row12 : correct 12 ∧ linear 12 ∧ (support (word 12)).card = 32 := by decide +kernel
theorem row13 : correct 13 ∧ linear 13 ∧ (support (word 13)).card = 32 := by decide +kernel
theorem row14 : correct 14 ∧ linear 14 ∧ (support (word 14)).card = 32 := by decide +kernel
theorem row15 : correct 15 ∧ linear 15 ∧ (support (word 15)).card = 32 := by decide +kernel
theorem row16 : correct 16 ∧ linear 16 ∧ (support (word 16)).card = 32 := by decide +kernel
theorem row17 : correct 17 ∧ linear 17 ∧ (support (word 17)).card = 32 := by decide +kernel
theorem row18 : correct 18 ∧ linear 18 ∧ (support (word 18)).card = 32 := by decide +kernel
theorem row19 : correct 19 ∧ linear 19 ∧ (support (word 19)).card = 32 := by decide +kernel
theorem row20 : correct 20 ∧ linear 20 ∧ (support (word 20)).card = 32 := by decide +kernel
theorem row21 : correct 21 ∧ linear 21 ∧ (support (word 21)).card = 32 := by decide +kernel
theorem row22 : correct 22 ∧ linear 22 ∧ (support (word 22)).card = 32 := by decide +kernel
theorem row23 : correct 23 ∧ linear 23 ∧ (support (word 23)).card = 32 := by decide +kernel
theorem row24 : correct 24 ∧ linear 24 ∧ (support (word 24)).card = 32 := by decide +kernel
theorem row25 : correct 25 ∧ linear 25 ∧ (support (word 25)).card = 32 := by decide +kernel
theorem row26 : correct 26 ∧ linear 26 ∧ (support (word 26)).card = 32 := by decide +kernel
theorem row27 : correct 27 ∧ linear 27 ∧ (support (word 27)).card = 32 := by decide +kernel
theorem row28 : correct 28 ∧ linear 28 ∧ (support (word 28)).card = 32 := by decide +kernel
theorem row29 : correct 29 ∧ linear 29 ∧ (support (word 29)).card = 32 := by decide +kernel
theorem row30 : correct 30 ∧ linear 30 ∧ (support (word 30)).card = 32 := by decide +kernel
theorem row31 : correct 31 ∧ linear 31 ∧ (support (word 31)).card = 32 := by decide +kernel
theorem row32 : correct 32 ∧ linear 32 ∧ (support (word 32)).card = 32 := by decide +kernel
theorem row33 : correct 33 ∧ linear 33 ∧ (support (word 33)).card = 32 := by decide +kernel
theorem row34 : correct 34 ∧ linear 34 ∧ (support (word 34)).card = 32 := by decide +kernel
theorem row35 : correct 35 ∧ linear 35 ∧ (support (word 35)).card = 32 := by decide +kernel
theorem row36 : correct 36 ∧ linear 36 ∧ (support (word 36)).card = 32 := by decide +kernel
theorem row37 : correct 37 ∧ linear 37 ∧ (support (word 37)).card = 32 := by decide +kernel
theorem row38 : correct 38 ∧ linear 38 ∧ (support (word 38)).card = 32 := by decide +kernel
theorem row39 : correct 39 ∧ linear 39 ∧ (support (word 39)).card = 32 := by decide +kernel
theorem row40 : correct 40 ∧ linear 40 ∧ (support (word 40)).card = 32 := by decide +kernel
theorem row41 : correct 41 ∧ linear 41 ∧ (support (word 41)).card = 32 := by decide +kernel
theorem row42 : correct 42 ∧ linear 42 ∧ (support (word 42)).card = 32 := by decide +kernel
theorem row43 : correct 43 ∧ linear 43 ∧ (support (word 43)).card = 32 := by decide +kernel
theorem row44 : correct 44 ∧ linear 44 ∧ (support (word 44)).card = 32 := by decide +kernel
theorem row45 : correct 45 ∧ linear 45 ∧ (support (word 45)).card = 32 := by decide +kernel
theorem row46 : correct 46 ∧ linear 46 ∧ (support (word 46)).card = 32 := by decide +kernel
theorem row47 : correct 47 ∧ linear 47 ∧ (support (word 47)).card = 32 := by decide +kernel
theorem row48 : correct 48 ∧ linear 48 ∧ (support (word 48)).card = 32 := by decide +kernel
theorem row49 : correct 49 ∧ linear 49 ∧ (support (word 49)).card = 32 := by decide +kernel
theorem row50 : correct 50 ∧ linear 50 ∧ (support (word 50)).card = 32 := by decide +kernel
theorem row51 : correct 51 ∧ linear 51 ∧ (support (word 51)).card = 32 := by decide +kernel
theorem row52 : correct 52 ∧ linear 52 ∧ (support (word 52)).card = 32 := by decide +kernel
theorem row53 : correct 53 ∧ linear 53 ∧ (support (word 53)).card = 32 := by decide +kernel
theorem row54 : correct 54 ∧ linear 54 ∧ (support (word 54)).card = 32 := by decide +kernel
theorem row55 : correct 55 ∧ linear 55 ∧ (support (word 55)).card = 32 := by decide +kernel
theorem row56 : correct 56 ∧ linear 56 ∧ (support (word 56)).card = 32 := by decide +kernel
theorem row57 : correct 57 ∧ linear 57 ∧ (support (word 57)).card = 32 := by decide +kernel
theorem row58 : correct 58 ∧ linear 58 ∧ (support (word 58)).card = 32 := by decide +kernel
theorem row59 : correct 59 ∧ linear 59 ∧ (support (word 59)).card = 32 := by decide +kernel
theorem row60 : correct 60 ∧ linear 60 ∧ (support (word 60)).card = 32 := by decide +kernel
theorem row61 : correct 61 ∧ linear 61 ∧ (support (word 61)).card = 32 := by decide +kernel
theorem row62 : correct 62 ∧ linear 62 ∧ (support (word 62)).card = 32 := by decide +kernel
theorem rows (p : V) : correct p ∧ linear p ∧ (support (word p)).card = 32 := by
  fin_cases p
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62

theorem escape (T S : Finset V) (p q : V) (ht : 34 ≤ T.card) (hs : S.card = 32) :
    ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ r ∈ S := by
  classical
  by_contra! bad
  have sub : T ⊆ ({p,q} : Finset V) ∪ Sᶜ := by
    intro r hr
    by_cases hp : r = p
    · simp [hp]
    by_cases hq : r = q
    · simp [hq]
    exact Finset.mem_union_right _ (Finset.mem_compl.mpr (bad r hr hp hq))
  have hc := Finset.card_le_card sub
  have hu := Finset.card_union_le ({p,q} : Finset V) Sᶜ
  have hpair := Finset.card_insert_le p ({q} : Finset V)
  have hc' : Sᶜ.card = 31 := by simp [Finset.card_compl, hs, Fintype.card_fin]
  simp only [Finset.card_singleton] at hpair
  omega

theorem rich (T : Finset V) (p q : V) (ht : 34 ≤ T.card) :
    (∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r = true) ∧
    (p ≠ q → ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r ≠ B q r) := by
  constructor
  · obtain ⟨r,hr,hp,hq,h⟩ := escape T _ p q ht (rows p).2.2
    exact ⟨r,hr,hp,hq,(Finset.mem_filter.mp h).2⟩
  · intro hne
    obtain ⟨r,hr,hp,hq,h⟩ := escape T _ p q ht (rows (combine p q)).2.2
    have hw : (word (combine p q)).testBit r.val = true := (Finset.mem_filter.mp h).2
    rw [← (rows p).2.1 q hne, Nat.testBit_xor] at hw
    refine ⟨r,hr,hp,hq,?_⟩
    intro eq
    change (word p).testBit r.val = (word q).testBit r.val at eq
    rw [eq] at hw
    have z (a : Bool) : (a ^^ a) = false := by cases a <;> rfl
    rw [z] at hw
    contradiction
end Crossed6
