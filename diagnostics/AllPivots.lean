import PEqualNP.Defs
namespace KWFees9822
set_option maxRecDepth 20000
abbrev R := Fin 21
abbrev C := Fin 20
abbrev V := Fin 10
abbrev K := Fin 11
def fn (x : Nat) := (x.testBit 1 && x.testBit 2) || (x.testBit 3 && x.testBit 4) || (x.testBit 0 && x.testBit 4) || (x.testBit 0 && x.testBit 5) || (x.testBit 1 && x.testBit 6) || (x.testBit 2 && x.testBit 7) || (x.testBit 3 && x.testBit 8) || (x.testBit 4 && x.testBit 9) || (x.testBit 5 && x.testBit 7) || (x.testBit 7 && x.testBit 9) || (x.testBit 6 && x.testBit 9) || (x.testBit 6 && x.testBit 8) || (x.testBit 5 && x.testBit 8)
structure Data where
  p : Array Nat
  n : Array Nat
  w : Array Int
  mask : Array Nat
  cap : Nat
  demand : Nat
deriving Inhabited
def book : Array Data := #[
⟨#[6,7,17,24,33,66,67,132,133,160,264,265,288,320,321,528,576,577,640,641,6],#[50,77,108,116,138,139,200,201,208,276,387,402,523,525,554,556,770,771,772,773],#[0,0,1,0,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,1,-1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,-2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,1,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,-1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,-1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[2326,35,385,3080,32780,4624,73760,262784,13312,360448],2,35⟩,
⟨#[6,17,19,24,26,33,35,66,132,160,162,264,266,288,290,320,528,530,576,640,642],#[50,77,108,116,139,201,208,276,385,387,400,402,523,525,554,556,771,773,50,50],#[0,0,0,4,0,0,-16,6,0,20,0,0,0,0,0,0,0,10,0,0,0,0,0,12,0,2,0,0,7,0,8,0,0,0,0,-12,0,10,0,0,0,0,0,-4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,10,0,10,0,10,0,0,0,0,0,0,0,10,0,-10,0,0,0,0,0,0,0,0,0,-6,0,0,0,6,0,0,0,0,0,0,0,0,0,8,0,8,0,5,0,0,0,0,-8,0,0,0,0,12,0,8,0,0,4,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,16,0,0,0,0,0,0,0,10,0,0,-10,0,0,0,8,0,8,0,0,16,2,0,0,0,0,0,0,0,-10,0,2,0,0,0,-5,0,10,0,5,8,-2,0,0,8,0,0,0,0,10,0,-10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,-10,0,5,0,10,0,0,0,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,-4,0,0,0,4,0,0,0,0,0,0,0,0,0,-8,0,10,0,-5,-8,2,0,0,8,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,10,0,0,8,0,0,0,10,0,0,0,0,-10,0,10,0,0,0,0,0,10,0,-10,0,0,-7,0,10,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,8,0,10,0,0,0,0,-10,0,0,0,0,10,0,10,0,0,0,-2,0,-10,0,3,0,0,7,0,10,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[102,4309,257,6168,65546,8736,295040,525056,43008,851968],21,344⟩,
⟨#[6,17,21,24,28,33,37,66,132,160,264,268,288,292,320,324,528,532,576,580,640],#[50,77,104,108,112,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50],#[1,0,0,0,0,0,0,-2,0,0,0,0,0,2,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,-1,0,1,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-2,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,-1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1,1,0,0,1,0,1,0,0,0],#[38,129,261,1032,65546,4640,278656,1049344,21504,1376256],2,34⟩,
⟨#[6,14,17,24,33,41,66,74,132,140,160,168,264,288,320,528,576,584,640,648,6],#[50,69,77,108,116,139,193,201,208,276,387,402,523,525,546,548,554,556,771,773],#[0,0,0,0,1,0,0,0,-1,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,1,0,1,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,-1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,-1,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,-1,0,-1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[52,65,257,4136,32780,9232,81984,263424,28672,360448],2,35⟩,
⟨#[6,17,22,24,33,66,82,132,148,160,176,264,288,304,320,336,528,576,640,6,6],#[50,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50,50],#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,-1,2,0,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,1,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,2,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,-1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1,0,0,1,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,1,0,0,1,0,0,0,0,0,0,-1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[18,37,133,2056,65550,4624,147488,262784,22528,458752],2,34⟩,
⟨#[6,17,24,33,38,56,66,98,132,160,264,288,320,528,560,576,608,640,6,6,6],#[50,77,84,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,0,0,0,0,1,-1,0,1,0,0,0,0,0,0,4,4,0,0,0,0,2,0,0,0,2,0,2,2,0,4,0,-4,0,0,4,0,0,0,0,0,0,2,0,0,2,2,4,0,0,2,0,4,0,0,-4,-2,0,0,0,0,0,0,0,8,1,3,-2,-2,0,-4,0,0,0,0,0,4,0,0,0,0,0,0,0,3,-1,-3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,8,0,0,2,2,2,0,0,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,1,7,0,0,0,0,0,0,0,0,-4,4,0,0,0,0,0,0,0,0,1,3,2,0,0,2,0,0,0,4,0,-4,0,0,0,0,0,-2,0,0,2,2,0,0,0,2,4,0,0,0,4,2,0,0,0,0,0,0,3,0,-1,-3,0,2,0,2,0,0,0,0,0,4,0,0,0,0,3,2,0,0,-2,3,0,2,2,0,-4,0,0,0,0,4,0,0,0,0,-2,4,0,0,-2,-2,0,2,0,2,0,4,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,2,0,-2,-2,-2,4,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,0,0,2,2,0,0,2,2,0,0,0,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,81,273,1060,8198,2616,36928,131840,7168,172032],8,137⟩,
⟨#[6,17,24,33,66,81,88,97,132,160,196,224,264,288,320,528,576,640,6,6,6],#[50,52,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,0,0,0,0,0,0,0,2,0,0,2,0,2,2,0,0,0,0,0,0,0,0,0,0,2,0,0,2,2,2,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,4,0,0,2,0,0,-2,0,0,0,2,0,0,0,0,0,0,0,0,0,-2,1,1,2,0,0,2,0,0,0,0,0,0,0,4,0,0,0,-2,0,2,1,0,1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,-2,0,-2,0,0,2,0,0,0,0,2,0,0,0,2,0,0,0,0,2,0,0,2,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,1,1,0,0,0,2,0,0,0,3,0,0,0,0,-2,0,0,0,0,2,-1,-1,1,0,0,2,0,0,0,0,0,0,0,0,0,1,0,2,0,2,-1,0,-1,0,0,0,0,0,0,0,2,0,0,0,-2,0,0,0,0,2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,1,0,1,2,0,0,0,0,0,0,-2,0,0,0,2,0,0,0,0,2,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,257,4100,32774,8712,81936,131840,28672,229376],4,69⟩,
⟨#[6,17,24,33,66,132,145,152,160,194,264,288,320,392,448,528,576,640,6,6,6],#[50,77,108,116,139,201,208,274,276,387,402,523,525,554,556,771,773,50,50,50],#[2,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,2,0,0,0,0,2,-2,4,0,0,0,0,0,0,0,0,0,-2,0,2,0,0,0,0,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,1,1,2,0,0,0,0,0,0,0,0,0,4,0,0,0,2,-2,0,0,0,0,2,0,0,-2,0,0,0,-2,0,0,2,0,0,0,0,0,0,4,-2,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,1,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,1,1,2,0,4,0,0,0,0,0,-2,0,2,0,0,0,0,0,0,0,-1,-1,2,0,3,1,0,0,0,0,2,0,2,0,0,0,2,2,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,2,0,0,0,2,0,0,0,0,0,2,0,2,0,0,0,0,0,2,0,2,0,0,0,-2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,-2,0,0,0,0,0,0,2,2,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,33,1028,32774,2312,69648,131360,7168,229376],4,69⟩,
⟨#[6,17,24,33,66,132,160,262,264,273,288,320,388,528,576,640,784,896,6,6,6],#[50,77,108,116,139,146,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,1,0,0,1,0,0,-1,0,0,0,0,0,4,4,0,0,0,0,0,4,2,0,2,2,2,0,0,0,0,0,0,4,0,-6,0,0,0,0,0,0,0,0,8,2,0,2,0,0,0,0,0,-4,0,4,0,0,0,0,0,0,1,0,2,0,-2,2,0,0,0,0,2,3,0,6,0,0,0,0,0,0,1,0,0,0,4,6,1,0,0,0,0,0,4,-4,0,0,0,0,0,0,1,2,2,0,4,3,1,0,0,0,0,3,-4,0,0,0,0,0,0,0,-1,2,2,0,5,3,0,0,0,0,-2,-3,4,0,0,0,0,0,0,0,-1,0,0,0,0,-3,0,4,0,3,0,0,0,0,0,0,0,0,0,0,1,0,-8,0,0,3,0,8,0,0,0,0,4,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,4,0,0,-3,0,3,0,0,0,0,4,0,0,0,0,0,0,0,1,0,4,0,0,3,0,0,4,0,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,4,-2,4,-2,0,0,0,0,0,4,0,4,0,0,0,0,0,0,2,2,2,0,-4,2,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,-2,-4,2,4,2,0,0,0,0,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[522,145,161,260,8198,1096,18448,32864,3968,57344],8,137⟩,
⟨#[6,17,24,33,66,132,160,264,288,320,518,528,545,576,640,776,800,6,6,6,6],#[42,50,77,108,116,139,201,208,261,276,387,402,523,525,554,556,771,773,42,42],#[0,2,0,0,2,0,-2,0,0,2,0,2,0,0,0,0,0,0,0,0,-1,0,0,-1,2,0,2,0,1,0,1,2,0,0,0,0,0,0,0,0,1,0,0,1,2,0,1,0,-1,0,-1,2,0,0,0,0,0,0,0,0,1,0,2,1,2,0,0,0,2,0,0,-2,0,0,0,0,0,0,0,0,2,0,0,0,2,0,2,0,0,-2,0,2,0,0,0,0,0,0,0,0,0,-2,0,0,2,0,2,0,2,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,2,2,0,0,-2,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,-2,2,0,0,1,0,1,2,0,0,0,0,0,0,0,0,2,0,-2,0,2,-2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,-2,0,2,0,2,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,-2,0,0,0,0,2,2,0,0,0,0,0,-1,2,0,-2,0,0,0,-1,2,0,0,0,0,0,3,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,2,0,1,0,0,0,0,-2,0,0,0,0,0,2,0,0,0,0,0,0,-2,0,1,0,0,0,1,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[4106,1041,1057,32900,2054,328,8720,16480,896,64512],4,68⟩,
⟨#[6,17,24,33,66,132,160,264,288,320,528,576,640,6,6,6,6,6,6,6,6],#[50,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50,50],#[1,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,-1,0,1,0,0,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,1,1,0,0,0,0,-1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,-1,0,1,0,0,1,-1,0,0,0,0,0,0,-1,0,0,1,0,0,2,0,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,1,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,-1,-1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,0,0,0,0,0,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,33,132,1030,328,2576,4192,896,7168],2,36⟩]
def d (k : K) := book[k.val]!
def pos (k : K) (a : R) := (d k).p[a.val]!
def neg (k : K) (b : C) := (d k).n[b.val]!
def w (k : K) (a : R) (b : C) := (d k).w[a.val*20+b.val]!
def active (k : K) (i : V) : Finset R := Finset.univ.filter fun a : R => ((d k).mask[i.val]!).testBit a.val
def cold (k : K) (i : V) : Finset C := Finset.univ.filter fun b : C => !(neg k b).testBit i.val
def col (k : K) (X : Finset R) (b : C) : Int := ∑ a∈X,w k a b
def score (k : K) (X : Finset R) (Y : Finset C) : Int := ∑ b∈Y,col k X b
def limit (k : K) (i : V) (X : Finset R) := ∑ b∈cold k i,max (col k X b) 0
def bad (k : K) (i : V) := ((active k i).powerset.filter (fun X => ((d k).cap:Int) < limit k i X)).card
def transparent (k : K) (i : V) : Prop := ∀ (a : R) (b : C),
  ((pos k a).testBit i.val = true → (neg k b).testBit i.val = false → a ∉ active k i → w k a b=0) ∧
  (i.val=k.val → (pos k a).testBit i.val = false → (neg k b).testBit i.val = true → w k a b=0)
instance (k : K) (i : V) : Decidable (transparent k i) := by unfold transparent; infer_instance
def dataOK (k : K) : Prop := (∀ a, fn (pos k a)=true) ∧ (∀ b, fn (neg k b)=false) ∧
  score k Finset.univ Finset.univ = (d k).demand ∧ 16*(d k).cap < (d k).demand ∧
  (k.val=10 → 17*(d k).cap < (d k).demand)
instance (k : K) : Decidable (dataOK k) := by unfold dataOK; infer_instance
set_option maxHeartbeats 0
theorem checks0 : dataOK 0 := by decide +kernel
theorem cell0x0 : transparent 0 0 ∧ bad 0 0 = 0 := by decide +kernel
theorem cell0x1 : transparent 0 1 ∧ bad 0 1 = 0 := by decide +kernel
theorem cell0x2 : transparent 0 2 ∧ bad 0 2 = 0 := by decide +kernel
theorem cell0x3 : transparent 0 3 ∧ bad 0 3 = 0 := by decide +kernel
theorem cell0x4 : transparent 0 4 ∧ bad 0 4 = 0 := by decide +kernel
theorem cell0x5 : transparent 0 5 ∧ bad 0 5 = 0 := by decide +kernel
theorem cell0x6 : transparent 0 6 ∧ bad 0 6 = 0 := by decide +kernel
theorem cell0x7 : transparent 0 7 ∧ bad 0 7 = 0 := by decide +kernel
theorem cell0x8 : transparent 0 8 ∧ bad 0 8 = 0 := by decide +kernel
theorem cell0x9 : transparent 0 9 ∧ bad 0 9 = 0 := by decide +kernel
theorem checks1 : dataOK 1 := by decide +kernel
theorem cell1x0 : transparent 1 0 ∧ bad 1 0 = 0 := by decide +kernel
theorem cell1x1 : transparent 1 1 ∧ bad 1 1 = 0 := by decide +kernel
theorem cell1x2 : transparent 1 2 ∧ bad 1 2 = 0 := by decide +kernel
theorem cell1x3 : transparent 1 3 ∧ bad 1 3 = 0 := by decide +kernel
theorem cell1x4 : transparent 1 4 ∧ bad 1 4 = 0 := by decide +kernel
theorem cell1x5 : transparent 1 5 ∧ bad 1 5 = 0 := by decide +kernel
theorem cell1x6 : transparent 1 6 ∧ bad 1 6 = 0 := by decide +kernel
theorem cell1x7 : transparent 1 7 ∧ bad 1 7 = 0 := by decide +kernel
theorem cell1x8 : transparent 1 8 ∧ bad 1 8 = 0 := by decide +kernel
theorem cell1x9 : transparent 1 9 ∧ bad 1 9 = 0 := by decide +kernel
theorem checks2 : dataOK 2 := by decide +kernel
theorem cell2x0 : transparent 2 0 ∧ bad 2 0 = 0 := by decide +kernel
theorem cell2x1 : transparent 2 1 ∧ bad 2 1 = 0 := by decide +kernel
theorem cell2x2 : transparent 2 2 ∧ bad 2 2 = 0 := by decide +kernel
theorem cell2x3 : transparent 2 3 ∧ bad 2 3 = 0 := by decide +kernel
theorem cell2x4 : transparent 2 4 ∧ bad 2 4 = 0 := by decide +kernel
theorem cell2x5 : transparent 2 5 ∧ bad 2 5 = 0 := by decide +kernel
theorem cell2x6 : transparent 2 6 ∧ bad 2 6 = 0 := by decide +kernel
theorem cell2x7 : transparent 2 7 ∧ bad 2 7 = 0 := by decide +kernel
theorem cell2x8 : transparent 2 8 ∧ bad 2 8 = 0 := by decide +kernel
theorem cell2x9 : transparent 2 9 ∧ bad 2 9 = 0 := by decide +kernel
theorem checks3 : dataOK 3 := by decide +kernel
theorem cell3x0 : transparent 3 0 ∧ bad 3 0 = 0 := by decide +kernel
theorem cell3x1 : transparent 3 1 ∧ bad 3 1 = 0 := by decide +kernel
theorem cell3x2 : transparent 3 2 ∧ bad 3 2 = 0 := by decide +kernel
theorem cell3x3 : transparent 3 3 ∧ bad 3 3 = 0 := by decide +kernel
theorem cell3x4 : transparent 3 4 ∧ bad 3 4 = 0 := by decide +kernel
theorem cell3x5 : transparent 3 5 ∧ bad 3 5 = 0 := by decide +kernel
theorem cell3x6 : transparent 3 6 ∧ bad 3 6 = 0 := by decide +kernel
theorem cell3x7 : transparent 3 7 ∧ bad 3 7 = 0 := by decide +kernel
theorem cell3x8 : transparent 3 8 ∧ bad 3 8 = 0 := by decide +kernel
theorem cell3x9 : transparent 3 9 ∧ bad 3 9 = 0 := by decide +kernel
theorem checks4 : dataOK 4 := by decide +kernel
theorem cell4x0 : transparent 4 0 ∧ bad 4 0 = 0 := by decide +kernel
theorem cell4x1 : transparent 4 1 ∧ bad 4 1 = 0 := by decide +kernel
theorem cell4x2 : transparent 4 2 ∧ bad 4 2 = 0 := by decide +kernel
theorem cell4x3 : transparent 4 3 ∧ bad 4 3 = 0 := by decide +kernel
theorem cell4x4 : transparent 4 4 ∧ bad 4 4 = 0 := by decide +kernel
theorem cell4x5 : transparent 4 5 ∧ bad 4 5 = 0 := by decide +kernel
theorem cell4x6 : transparent 4 6 ∧ bad 4 6 = 0 := by decide +kernel
theorem cell4x7 : transparent 4 7 ∧ bad 4 7 = 0 := by decide +kernel
theorem cell4x8 : transparent 4 8 ∧ bad 4 8 = 0 := by decide +kernel
theorem cell4x9 : transparent 4 9 ∧ bad 4 9 = 0 := by decide +kernel
theorem checks5 : dataOK 5 := by decide +kernel
theorem cell5x0 : transparent 5 0 ∧ bad 5 0 = 0 := by decide +kernel
theorem cell5x1 : transparent 5 1 ∧ bad 5 1 = 0 := by decide +kernel
theorem cell5x2 : transparent 5 2 ∧ bad 5 2 = 0 := by decide +kernel
theorem cell5x3 : transparent 5 3 ∧ bad 5 3 = 0 := by decide +kernel
theorem cell5x4 : transparent 5 4 ∧ bad 5 4 = 0 := by decide +kernel
theorem cell5x5 : transparent 5 5 ∧ bad 5 5 = 0 := by decide +kernel
theorem cell5x6 : transparent 5 6 ∧ bad 5 6 = 0 := by decide +kernel
theorem cell5x7 : transparent 5 7 ∧ bad 5 7 = 0 := by decide +kernel
theorem cell5x8 : transparent 5 8 ∧ bad 5 8 = 0 := by decide +kernel
theorem cell5x9 : transparent 5 9 ∧ bad 5 9 = 0 := by decide +kernel
theorem checks6 : dataOK 6 := by decide +kernel
theorem cell6x0 : transparent 6 0 ∧ bad 6 0 = 0 := by decide +kernel
theorem cell6x1 : transparent 6 1 ∧ bad 6 1 = 0 := by decide +kernel
theorem cell6x2 : transparent 6 2 ∧ bad 6 2 = 0 := by decide +kernel
theorem cell6x3 : transparent 6 3 ∧ bad 6 3 = 0 := by decide +kernel
theorem cell6x4 : transparent 6 4 ∧ bad 6 4 = 0 := by decide +kernel
theorem cell6x5 : transparent 6 5 ∧ bad 6 5 = 0 := by decide +kernel
theorem cell6x6 : transparent 6 6 ∧ bad 6 6 = 0 := by decide +kernel
theorem cell6x7 : transparent 6 7 ∧ bad 6 7 = 0 := by decide +kernel
theorem cell6x8 : transparent 6 8 ∧ bad 6 8 = 0 := by decide +kernel
theorem cell6x9 : transparent 6 9 ∧ bad 6 9 = 0 := by decide +kernel
theorem checks7 : dataOK 7 := by decide +kernel
theorem cell7x0 : transparent 7 0 ∧ bad 7 0 = 0 := by decide +kernel
theorem cell7x1 : transparent 7 1 ∧ bad 7 1 = 0 := by decide +kernel
theorem cell7x2 : transparent 7 2 ∧ bad 7 2 = 0 := by decide +kernel
theorem cell7x3 : transparent 7 3 ∧ bad 7 3 = 0 := by decide +kernel
theorem cell7x4 : transparent 7 4 ∧ bad 7 4 = 0 := by decide +kernel
theorem cell7x5 : transparent 7 5 ∧ bad 7 5 = 0 := by decide +kernel
theorem cell7x6 : transparent 7 6 ∧ bad 7 6 = 0 := by decide +kernel
theorem cell7x7 : transparent 7 7 ∧ bad 7 7 = 0 := by decide +kernel
theorem cell7x8 : transparent 7 8 ∧ bad 7 8 = 0 := by decide +kernel
theorem cell7x9 : transparent 7 9 ∧ bad 7 9 = 0 := by decide +kernel
theorem checks8 : dataOK 8 := by decide +kernel
theorem cell8x0 : transparent 8 0 ∧ bad 8 0 = 0 := by decide +kernel
theorem cell8x1 : transparent 8 1 ∧ bad 8 1 = 0 := by decide +kernel
theorem cell8x2 : transparent 8 2 ∧ bad 8 2 = 0 := by decide +kernel
theorem cell8x3 : transparent 8 3 ∧ bad 8 3 = 0 := by decide +kernel
theorem cell8x4 : transparent 8 4 ∧ bad 8 4 = 0 := by decide +kernel
theorem cell8x5 : transparent 8 5 ∧ bad 8 5 = 0 := by decide +kernel
theorem cell8x6 : transparent 8 6 ∧ bad 8 6 = 0 := by decide +kernel
theorem cell8x7 : transparent 8 7 ∧ bad 8 7 = 0 := by decide +kernel
theorem cell8x8 : transparent 8 8 ∧ bad 8 8 = 0 := by decide +kernel
theorem cell8x9 : transparent 8 9 ∧ bad 8 9 = 0 := by decide +kernel
theorem checks9 : dataOK 9 := by decide +kernel
theorem cell9x0 : transparent 9 0 ∧ bad 9 0 = 0 := by decide +kernel
theorem cell9x1 : transparent 9 1 ∧ bad 9 1 = 0 := by decide +kernel
theorem cell9x2 : transparent 9 2 ∧ bad 9 2 = 0 := by decide +kernel
theorem cell9x3 : transparent 9 3 ∧ bad 9 3 = 0 := by decide +kernel
theorem cell9x4 : transparent 9 4 ∧ bad 9 4 = 0 := by decide +kernel
theorem cell9x5 : transparent 9 5 ∧ bad 9 5 = 0 := by decide +kernel
theorem cell9x6 : transparent 9 6 ∧ bad 9 6 = 0 := by decide +kernel
theorem cell9x7 : transparent 9 7 ∧ bad 9 7 = 0 := by decide +kernel
theorem cell9x8 : transparent 9 8 ∧ bad 9 8 = 0 := by decide +kernel
theorem cell9x9 : transparent 9 9 ∧ bad 9 9 = 0 := by decide +kernel
theorem checks10 : dataOK 10 := by decide +kernel
theorem cell10x0 : transparent 10 0 ∧ bad 10 0 = 0 := by decide +kernel
theorem cell10x1 : transparent 10 1 ∧ bad 10 1 = 0 := by decide +kernel
theorem cell10x2 : transparent 10 2 ∧ bad 10 2 = 0 := by decide +kernel
theorem cell10x3 : transparent 10 3 ∧ bad 10 3 = 0 := by decide +kernel
theorem cell10x4 : transparent 10 4 ∧ bad 10 4 = 0 := by decide +kernel
theorem cell10x5 : transparent 10 5 ∧ bad 10 5 = 0 := by decide +kernel
theorem cell10x6 : transparent 10 6 ∧ bad 10 6 = 0 := by decide +kernel
theorem cell10x7 : transparent 10 7 ∧ bad 10 7 = 0 := by decide +kernel
theorem cell10x8 : transparent 10 8 ∧ bad 10 8 = 0 := by decide +kernel
theorem cell10x9 : transparent 10 9 ∧ bad 10 9 = 0 := by decide +kernel
theorem checkAll (k : K) : dataOK k := by
  fin_cases k
  · exact checks0
  · exact checks1
  · exact checks2
  · exact checks3
  · exact checks4
  · exact checks5
  · exact checks6
  · exact checks7
  · exact checks8
  · exact checks9
  · exact checks10
theorem all0 (i : V) : transparent 0 i ∧ bad 0 i = 0 := by
  fin_cases i
  · exact cell0x0
  · exact cell0x1
  · exact cell0x2
  · exact cell0x3
  · exact cell0x4
  · exact cell0x5
  · exact cell0x6
  · exact cell0x7
  · exact cell0x8
  · exact cell0x9
theorem all1 (i : V) : transparent 1 i ∧ bad 1 i = 0 := by
  fin_cases i
  · exact cell1x0
  · exact cell1x1
  · exact cell1x2
  · exact cell1x3
  · exact cell1x4
  · exact cell1x5
  · exact cell1x6
  · exact cell1x7
  · exact cell1x8
  · exact cell1x9
theorem all2 (i : V) : transparent 2 i ∧ bad 2 i = 0 := by
  fin_cases i
  · exact cell2x0
  · exact cell2x1
  · exact cell2x2
  · exact cell2x3
  · exact cell2x4
  · exact cell2x5
  · exact cell2x6
  · exact cell2x7
  · exact cell2x8
  · exact cell2x9
theorem all3 (i : V) : transparent 3 i ∧ bad 3 i = 0 := by
  fin_cases i
  · exact cell3x0
  · exact cell3x1
  · exact cell3x2
  · exact cell3x3
  · exact cell3x4
  · exact cell3x5
  · exact cell3x6
  · exact cell3x7
  · exact cell3x8
  · exact cell3x9
theorem all4 (i : V) : transparent 4 i ∧ bad 4 i = 0 := by
  fin_cases i
  · exact cell4x0
  · exact cell4x1
  · exact cell4x2
  · exact cell4x3
  · exact cell4x4
  · exact cell4x5
  · exact cell4x6
  · exact cell4x7
  · exact cell4x8
  · exact cell4x9
theorem all5 (i : V) : transparent 5 i ∧ bad 5 i = 0 := by
  fin_cases i
  · exact cell5x0
  · exact cell5x1
  · exact cell5x2
  · exact cell5x3
  · exact cell5x4
  · exact cell5x5
  · exact cell5x6
  · exact cell5x7
  · exact cell5x8
  · exact cell5x9
theorem all6 (i : V) : transparent 6 i ∧ bad 6 i = 0 := by
  fin_cases i
  · exact cell6x0
  · exact cell6x1
  · exact cell6x2
  · exact cell6x3
  · exact cell6x4
  · exact cell6x5
  · exact cell6x6
  · exact cell6x7
  · exact cell6x8
  · exact cell6x9
theorem all7 (i : V) : transparent 7 i ∧ bad 7 i = 0 := by
  fin_cases i
  · exact cell7x0
  · exact cell7x1
  · exact cell7x2
  · exact cell7x3
  · exact cell7x4
  · exact cell7x5
  · exact cell7x6
  · exact cell7x7
  · exact cell7x8
  · exact cell7x9
theorem all8 (i : V) : transparent 8 i ∧ bad 8 i = 0 := by
  fin_cases i
  · exact cell8x0
  · exact cell8x1
  · exact cell8x2
  · exact cell8x3
  · exact cell8x4
  · exact cell8x5
  · exact cell8x6
  · exact cell8x7
  · exact cell8x8
  · exact cell8x9
theorem all9 (i : V) : transparent 9 i ∧ bad 9 i = 0 := by
  fin_cases i
  · exact cell9x0
  · exact cell9x1
  · exact cell9x2
  · exact cell9x3
  · exact cell9x4
  · exact cell9x5
  · exact cell9x6
  · exact cell9x7
  · exact cell9x8
  · exact cell9x9
theorem all10 (i : V) : transparent 10 i ∧ bad 10 i = 0 := by
  fin_cases i
  · exact cell10x0
  · exact cell10x1
  · exact cell10x2
  · exact cell10x3
  · exact cell10x4
  · exact cell10x5
  · exact cell10x6
  · exact cell10x7
  · exact cell10x8
  · exact cell10x9
theorem cellAll (k : K) (i : V) : transparent k i ∧ bad k i = 0 := by
  fin_cases k
  · exact all0 i
  · exact all1 i
  · exact all2 i
  · exact all3 i
  · exact all4 i
  · exact all5 i
  · exact all6 i
  · exact all7 i
  · exact all8 i
  · exact all9 i
  · exact all10 i
end KWFees9822
