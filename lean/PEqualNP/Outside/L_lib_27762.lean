import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27762_aux

def L : List (List ℕ) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22], [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32], [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28], [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20], [28, 40, 18], [34, 22, 6], [20, 32, 16]]

def minModels : List (List Bool) := [[true, true, true, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [true, true, false, true, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, false, false, true, false, false, true, true, true, false, false, true, true, true, false, false, false, false, true, true, true], [true, true, false, true, false, true, false, true, true, false, false, false, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true], [true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [true, false, false, true, false, false, false, true, true, false, false, true, true, true, false, false, false, false, true, true, true], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false], [true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false]]

def splitModels : List (List Bool) := [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, true, false, true, false, false, true, false, true], [true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, true, true, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true], [true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true], [true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, true, false, true, false, false, true, false, true], [true, false, false, true, false, true, true, false, true, false, true, true, true, true, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [true, false, false, true, false, false, false, true, true, false, false, true, true, true, false, false, false, false, true, true, true], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true, false, true, false, true, true], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, false, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false], [true, true, false, true, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, false, false, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, false, false, false, false, true, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, false, true, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, true, false, false, false, true, true, false, false, true, true, true, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false, true, true], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, false], [true, false, false, true, false, false, true, true, false, false, false, true, true, true, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false], [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, true, false, true, false, true, false, true, true, true, false, false, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, false, true, true, true, false, false, true, true, true, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false], [true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, false, false, true, false, true, true, false, true, false, false, true, true, true, true, false, false, false, false, false, false], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, false, false, false, false, false], [true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false], [true, false, true, false, true, true, true, false, false, true, false, true, false, false, false, false, true, true, false, true, false], [true, false, true, false, true, true, true, false, false, true, false, true, false, false, false, false, true, true, false, true, false], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false], [true, true, false, true, true, false, true, false, true, true, false, true, true, false, false, false, false, false, false, true, false], [true, true, false, true, true, false, true, false, true, true, false, true, true, false, false, false, false, false, false, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true], [true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, true, false, false], [true, true, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, true, true, true], [true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, true], [true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, true], [true, true, false, false, true, true, true, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true], [true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false], [true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, true, false, false], [true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, true, true, false, false, true, false, true, true, true, true, false, false, true, false, false], [true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false, false, true], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false, false, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, false, false], [true, false, true, true, true, false, true, true, false, true, false, true, false, false, false, false, true, true, true, true, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, false, false, true, false, false], [true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, true, true, true, false], [true, true, false, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, false, true, true, true, true, false, true, true, false, false, false, false, false, true, true, false, true, false], [true, true, false, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false], [true, true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true, false], [true, true, false, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false], [true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true, false], [true, true, false, false, true, true, true, false, false, true, true, false, false, false, false, false, true, true, false, true, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true], [true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false], [true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false], [true, false, true, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true], [true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false], [true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false], [true, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, false, true, true, false, false, false, true, true, false, false, true, true, true, false, false, false, false, true, true, true], [true, true, false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, true, true, true, false], [true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, true, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, false, false], [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false], [true, true, false, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false], [true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, true, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, false, false], [true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true, false], [true, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, true, true, true, false, true, true, false, false, false, false, true, false, true, false, false, false], [true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false], [true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, true], [true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false], [true, false, true, false, true, true, true, false, false, true, false, true, false, false, false, true, true, true, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, false, true, true, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, false], [true, false, false, true, false, false, false, true, true, false, false, true, true, true, true, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, false, false], [true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [true, false, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, false], [true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false]]

def splitSets : List (List ℕ) := [[0, 12, 21, 47, 65], [0, 12, 21, 47], [0, 12, 21, 65], [0, 12, 21], [0, 12, 47, 65], [0, 12, 47], [0, 12, 65], [0, 12], [0, 21, 47, 65], [0, 21, 47], [0, 21, 65], [0, 21], [0, 47, 65], [0, 47], [0, 65], [0], [1, 15], [1], [2, 18, 24, 59], [2, 18, 24], [2, 18, 59], [2, 18], [2, 24, 59], [2, 24], [2, 59], [2], [3, 33, 68, 77], [3, 33, 68], [3, 33, 77], [3, 33], [3, 68, 77], [3, 68], [3, 77], [3], [4, 27, 62], [4, 27], [4, 62], [4], [5, 30, 36, 39, 42, 45], [5, 30, 36, 39, 42], [5, 30, 36, 39, 45], [5, 30, 36, 39], [5, 30, 36, 42, 45], [5, 30, 36, 42], [5, 30, 36, 45], [5, 30, 36], [5, 30, 39, 42, 45], [5, 30, 39, 42], [5, 30, 39, 45], [5, 30, 39], [5, 30, 42, 45], [5, 30, 42], [5, 30, 45], [5, 30], [5, 36, 39, 42, 45], [5, 36, 39, 42], [5, 36, 39, 45], [5, 36, 39], [5, 36, 42, 45], [5, 36, 42], [5, 36, 45], [5, 36], [5, 39, 42, 45], [5, 39, 42], [5, 39, 45], [5, 39], [5, 42, 45], [5, 42], [5, 45], [5], [6, 20], [6], [7, 28, 51], [7, 28], [7, 51], [7], [8, 31, 48, 54, 80], [8, 31, 48, 54], [8, 31, 48, 80], [8, 31, 48], [8, 31, 54, 80], [8, 31, 54], [8, 31, 80], [8, 31], [8, 48, 54, 80], [8, 48, 54], [8, 48, 80], [8, 48], [8, 54, 80], [8, 54], [8, 80], [8], [9, 22, 32, 74], [9, 22, 32], [9, 22, 74], [9, 22], [9, 32, 74], [9, 32], [9, 74], [9], [10, 14, 52, 58, 71, 78], [10, 14, 52, 58, 71], [10, 14, 52, 58, 78], [10, 14, 52, 58], [10, 14, 52, 71, 78], [10, 14, 52, 71], [10, 14, 52, 78], [10, 14, 52], [10, 14, 58, 71, 78], [10, 14, 58, 71], [10, 14, 58, 78], [10, 14, 58], [10, 14, 71, 78], [10, 14, 71], [10, 14, 78], [10, 14], [10, 52, 58, 71, 78], [10, 52, 58, 71], [10, 52, 58, 78], [10, 52, 58], [10, 52, 71, 78], [10, 52, 71], [10, 52, 78], [10, 52], [10, 58, 71, 78], [10, 58, 71], [10, 58, 78], [10, 58], [10, 71, 78], [10, 71], [10, 78], [10], [11, 17, 25, 29, 40, 55, 76], [11, 17, 25, 29, 40, 55], [11, 17, 25, 29, 40, 76], [11, 17, 25, 29, 40], [11, 17, 25, 29, 55, 76], [11, 17, 25, 29, 55], [11, 17, 25, 29, 76], [11, 17, 25, 29], [11, 17, 25, 40, 55, 76], [11, 17, 25, 40, 55], [11, 17, 25, 40, 76], [11, 17, 25, 40], [11, 17, 25, 55, 76], [11, 17, 25, 55], [11, 17, 25, 76], [11, 17, 25], [11, 17, 29, 40, 55, 76], [11, 17, 29, 40, 55], [11, 17, 29, 40, 76], [11, 17, 29, 40], [11, 17, 29, 55, 76], [11, 17, 29, 55], [11, 17, 29, 76], [11, 17, 29], [11, 17, 40, 55, 76], [11, 17, 40, 55], [11, 17, 40, 76], [11, 17, 40], [11, 17, 55, 76], [11, 17, 55], [11, 17, 76], [11, 17], [11, 25, 29, 40, 55, 76], [11, 25, 29, 40, 55], [11, 25, 29, 40, 76], [11, 25, 29, 40], [11, 25, 29, 55, 76], [11, 25, 29, 55], [11, 25, 29, 76], [11, 25, 29], [11, 25, 40, 55, 76], [11, 25, 40, 55], [11, 25, 40, 76], [11, 25, 40], [11, 25, 55, 76], [11, 25, 55], [11, 25, 76], [11, 25], [11, 29, 40, 55, 76], [11, 29, 40, 55], [11, 29, 40, 76], [11, 29, 40], [11, 29, 55, 76], [11, 29, 55], [11, 29, 76], [11, 29], [11, 40, 55, 76], [11, 40, 55], [11, 40, 76], [11, 40], [11, 55, 76], [11, 55], [11, 76], [11], [13, 26, 38, 60], [13, 26, 38], [13, 26, 60], [13, 26], [13, 38, 60], [13, 38], [13, 60], [13], [16, 23, 57], [16, 23], [16, 57], [16], [19, 53, 63, 66, 72], [19, 53, 63, 66], [19, 53, 63, 72], [19, 53, 63], [19, 53, 66, 72], [19, 53, 66], [19, 53, 72], [19, 53], [19, 63, 66, 72], [19, 63, 66], [19, 63, 72], [19, 63], [19, 66, 72], [19, 66], [19, 72], [19], [34, 44, 56, 69], [34, 44, 56], [34, 44, 69], [34, 44], [34, 56, 69], [34, 56], [34, 69], [34], [35, 79], [35], [37, 49, 64, 75], [37, 49, 64], [37, 49, 75], [37, 49], [37, 64, 75], [37, 64], [37, 75], [37], [41, 50, 61, 70], [41, 50, 61], [41, 50, 70], [41, 50], [41, 61, 70], [41, 61], [41, 70], [41], [43, 67], [43], [46, 73], [46]]

def splitPrefix : List ℕ := [0, 16, 18, 26, 34, 38, 70, 72, 76, 92, 100, 132, 196, 204, 208, 224, 232, 234, 242, 250, 252, 254]

def specialSet : ℕ → Finset ℕ
  | 5 => ({5, 36, 39, 42} : Finset ℕ)
  | 14 => ({19, 53, 66} : Finset ℕ)
  | _ => ∅

def litAt (i : ℕ) : ℕ := (L.getD (i / 3) []).getD (i % 3) 0

def vOf (i : ℕ) : ℕ := litAt i / 2

def occL (v : ℕ) : List ℕ := (List.range 81).filter (fun i => vOf i == v)

def k (v : ℕ) : ℕ := (occL v).length

def occSet (v : ℕ) : Finset ℕ := (occL v).toFinset

lemma L_length : L.length = 27 := by decide

lemma L_clause_len : ∀ d : Fin 27, (L.getD d.val []).length = 3 := by decide

lemma L_nodup : ∀ d1 : Fin 27, ∀ d2 : Fin 27,
    L.getD d1.val [] = L.getD d2.val [] → d1 = d2 := by decide

lemma L_even : ∀ d : Fin 27, ∀ p : Fin 3, (L.getD d.val []).getD p.val 0 % 2 = 0 := by decide

lemma vOf_lt : ∀ i : Fin 81, vOf i.val < 21 := by decide

lemma k_pos : ∀ v : Fin 21, 0 < k v.val := by decide

lemma mem_occL {v i : ℕ} : i ∈ occL v ↔ i < 81 ∧ vOf i = v := by
  simp [occL, List.mem_filter, List.mem_range, beq_iff_eq]

lemma mem_occSet {v i : ℕ} : i ∈ occSet v ↔ i < 81 ∧ vOf i = v := by
  simp [occSet, mem_occL]

lemma occSet_subset {v : ℕ} : occSet v ⊆ Finset.range 81 := by
  intro i hi
  exact Finset.mem_range.mpr ((mem_occSet.mp hi).1)

lemma occL_nodup (v : ℕ) : (occL v).Nodup :=
  List.nodup_range.filter _

lemma occSet_card (v : ℕ) : (occSet v).card = k v := by
  simp [occSet, k, List.toFinset_card_of_nodup (occL_nodup v)]

lemma head_mem {v : ℕ} (h : 0 < k v) : (occL v).headD 0 ∈ occL v := by
  cases hocc : occL v with
  | nil => simp [k, hocc] at h
  | cons a t => simp

def subsetsWithFirst : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | a :: t => (subsetsWithFirst t).map (fun S => insert a S) ++ subsetsWithFirst t

def tableSets (v : ℕ) : List (Finset ℕ) :=
  match occL v with
  | [] => []
  | first :: rest => (subsetsWithFirst rest).map (fun S => insert first S)

def modelAt (v : ℕ) : List (List Bool) :=
  (splitModels.drop (splitPrefix.getD v 0)).take (2 ^ (k v - 1))

def setAt (v : ℕ) : List (Finset ℕ) :=
  ((splitSets.drop (splitPrefix.getD v 0)).take (2 ^ (k v - 1))).map List.toFinset

def tableFor (v : ℕ) : List (Finset ℕ × List Bool) :=
  (setAt v).zip (modelAt v)

def lookupCode : List (Finset ℕ × List Bool) → Finset ℕ → Option (List Bool)
  | [], _ => none
  | (S', M) :: rest, S => if S' == S then some M else lookupCode rest S

def lookup (v : ℕ) (S : Finset ℕ) : Option (List Bool) := lookupCode (tableFor v) S

def mval (v : ℕ) (S : Finset ℕ) (vals : List Bool) (i : ℕ) : Bool :=
  if vOf i = v then
    (if i ∈ S then vals.getD v false else !(vals.getD v false))
  else vals.getD (vOf i) false

def nae3 (a b c : Bool) : Bool := !((a == b) && (b == c))

def isValid (v : ℕ) (S : Finset ℕ) (vals : List Bool) : Bool :=
  (List.range 27).all (fun d =>
    nae3 (mval v S vals (3 * d)) (mval v S vals (3 * d + 1)) (mval v S vals (3 * d + 2)))

def entryOk (v : ℕ) (p : Finset ℕ × List Bool) : Bool :=
  decide (p.1 = specialSet v) || decide (p.1 = occSet v) || isValid v p.1 p.2

def checkAll : Bool :=
  (List.range 21).all (fun v => (tableFor v).all (entryOk v))

theorem checkAll_ok : checkAll = true := by decide

lemma length_subsetsWithFirst : ∀ (l : List ℕ), (subsetsWithFirst l).length = 2 ^ l.length
  | [] => by simp [subsetsWithFirst]
  | a :: t => by
      simp [subsetsWithFirst, length_subsetsWithFirst t, pow_succ]
      ring

lemma mem_subsetsWithFirst : ∀ (l : List ℕ) (S : Finset ℕ),
    (∀ i ∈ S, i ∈ l) → S ∈ subsetsWithFirst l
  | [], S, h => by
      have hEmpty : ∀ i, i ∉ S := fun i hi => by simpa using h i hi
      have hSet : S = ∅ := by
        ext i
        simp [hEmpty i]
      simp [subsetsWithFirst, hSet]
  | a :: t, S, h => by
      by_cases ha : a ∈ S
      · have hsub : ∀ i ∈ S.erase a, i ∈ t := by
          intro i hi
          have hiS := Finset.mem_of_mem_erase hi
          have hne := (Finset.mem_erase.mp hi).1
          have hmem := h i hiS
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | h'
          · exact absurd rfl hne
          · exact h'
        have ih := mem_subsetsWithFirst t (S.erase a) hsub
        have hins : insert a (S.erase a) = S := Finset.insert_erase ha
        simp only [subsetsWithFirst, List.mem_append, List.mem_map]
        exact Or.inl ⟨S.erase a, ih, hins⟩
      · have hsub : ∀ i ∈ S, i ∈ t := by
          intro i hi
          have hmem := h i hi
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | h'
          · exact absurd hi ha
          · exact h'
        simp only [subsetsWithFirst, List.mem_append, List.mem_map]
        exact Or.inr (mem_subsetsWithFirst t S hsub)

lemma tableSets_complete {v : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ occSet v) (hfirst : (occL v).headD 0 ∈ S) : S ∈ tableSets v := by
  cases hocc : occL v with
  | nil =>
      have h0 : (0 : ℕ) ∈ S := by simpa [hocc] using hfirst
      have hmem := hsub h0
      rw [occSet, hocc] at hmem
      simp at hmem
  | cons a t =>
      have ha : a ∈ S := by simpa [hocc] using hfirst
      have hmap : insert a (S.erase a) ∈ (subsetsWithFirst t).map (fun S => insert a S) := by
        refine List.mem_map.mpr ⟨S.erase a, ?_, rfl⟩
        apply mem_subsetsWithFirst
        intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hne := (Finset.mem_erase.mp hi).1
        have hmem := hsub hiS
        rw [occSet, hocc, List.mem_toFinset, List.mem_cons] at hmem
        rcases hmem with rfl | h'
        · exact absurd rfl hne
        · exact h'
      simp only [tableSets, hocc]
      rw [Finset.insert_erase ha] at hmap
      exact hmap

lemma setAt_eq_tableSets : ∀ v : Fin 21, setAt v.val = tableSets v.val := by decide

lemma modelAt_length : ∀ v : Fin 21, (modelAt v.val).length = 2 ^ (k v.val - 1) := by decide

lemma setAt_length : ∀ v : Fin 21, (setAt v.val).length = 2 ^ (k v.val - 1) := by decide

lemma tableFor_fst {v : ℕ} (hv : v < 21) : (tableFor v).map Prod.fst = setAt v := by
  have h1 : (setAt v).length ≤ (modelAt v).length := by
    rw [modelAt_length ⟨v, hv⟩, setAt_length ⟨v, hv⟩]
  simp only [tableFor]
  exact List.map_fst_zip h1

lemma lookupCode_some {l : List (Finset ℕ × List Bool)} {S : Finset ℕ}
    (h : S ∈ l.map Prod.fst) : ∃ M, lookupCode l S = some M := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨p.2, by simp [lookupCode]⟩
      · cases hb : (p.1 == S) with
        | true => exact ⟨p.2, by simp [lookupCode, hb]⟩
        | false =>
            have hrest : lookupCode (p :: rest) S = lookupCode rest S := by
              simp [lookupCode, hb]
            rw [hrest]
            exact ih h

lemma lookupCode_mem {l : List (Finset ℕ × List Bool)} {S : Finset ℕ} {M : List Bool}
    (h : lookupCode l S = some M) : (S, M) ∈ l := by
  induction l with
  | nil => simp [lookupCode] at h
  | cons p rest ih =>
      cases hb : (p.1 == S) with
      | true =>
          have hp : p.1 = S := by simpa using hb
          simp only [lookupCode, hb] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          rw [← hp]
          simp
      | false =>
          simp only [lookupCode, hb] at h
          exact List.mem_cons_of_mem _ (ih h)

lemma table_entry_valid {v S M} (hv : v < 21) (hM : lookup v S = some M)
    (hns : S ≠ specialSet v) (hproper : S ≠ occSet v) : isValid v S M = true := by
  have hmem : (S, M) ∈ tableFor v := lookupCode_mem hM
  have hall := List.all_eq_true.mp checkAll_ok v (List.mem_range.mpr hv)
  have he : entryOk v (S, M) = true := List.all_eq_true.mp hall (S, M) hmem
  rw [entryOk] at he
  rcases Bool.or_eq_true_iff.mp he with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd (of_decide_eq_true h) hns
    · exact absurd (of_decide_eq_true h) hproper
  · exact h

lemma mem_snd_of_mem_zip : ∀ {l₁ : List (Finset ℕ)} {l₂ : List (List Bool)} {S M : _},
    (S, M) ∈ l₁.zip l₂ → M ∈ l₂
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t, b :: u, S, M, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_snd_of_mem_zip h)

lemma table_model_length {v S M} (hv : v < 21) (hM : (S, M) ∈ tableFor v) : M.length = 21 := by
  have hlen : ∀ M ∈ modelAt v, M.length = 21 := by
    have h : ∀ v : Fin 21, ∀ M ∈ modelAt v.val, M.length = 21 := by decide
    exact h ⟨v, hv⟩
  exact hlen M (mem_snd_of_mem_zip (by simpa [tableFor] using hM))

lemma split_model {v : ℕ} {S : Finset ℕ} (hv : v < 21)
    (hsub : S ⊆ occSet v) (hfirst : (occL v).headD 0 ∈ S)
    (hns : S ≠ specialSet v) (hproper : S ≠ occSet v) :
    ∃ M, isValid v S M = true ∧ M.length = 21 := by
  have htab : S ∈ tableSets v := tableSets_complete hsub hfirst
  have hset : S ∈ setAt v := by
    rw [setAt_eq_tableSets ⟨v, hv⟩]
    exact htab
  have hfst : S ∈ (tableFor v).map Prod.fst := by
    rw [tableFor_fst hv]
    exact hset
  obtain ⟨M, hM⟩ := lookupCode_some hfst
  exact ⟨M, table_entry_valid hv hM hns hproper, table_model_length hv (lookupCode_mem hM)⟩

lemma nae3_spec {a b c : Bool} (h : nae3 a b c = true) : ¬(a = b ∧ b = c) := by
  rintro ⟨rfl, rfl⟩
  simp [nae3] at h

lemma isValid_spec {v S vals} (h : isValid v S vals = true) :
    ∀ d < 27, ¬(mval v S vals (3 * d) = mval v S vals (3 * d + 1) ∧
      mval v S vals (3 * d + 1) = mval v S vals (3 * d + 2)) := by
  intro d hd
  exact nae3_spec (List.all_eq_true.mp h d (List.mem_range.mpr hd))

def litVal (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def liftA (f : ℕ → ℕ) (A : ℕ → Bool) : ℕ → Bool :=
  fun u => A (f u / 2) != (f u % 2 == 1)

def img (f : ℕ → ℕ) (l : ℕ) : ℕ := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

lemma img_div (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  have h1 : l % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : f (l / 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h3 : (f (l / 2) % 2 + l % 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

lemma img_mod (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  unfold img
  have h3 : (f (l / 2) % 2 + l % 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

lemma val_lift (f : ℕ → ℕ) (A : ℕ → Bool) (l : ℕ) :
    litVal (liftA f A) l = litVal A (img f l) := by
  unfold litVal liftA
  rw [img_div, img_mod]
  have key : (((f (l / 2) % 2 + l % 2) % 2) == 1) =
      ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
    rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one l with h' | h' <;> simp [h, h']
  rw [key]
  exact Bool.bne_assoc _ _ _

def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

lemma nae_iff_val {F : List (List ℕ)} {A : ℕ → Bool} {c : ℕ} :
    nae F A c ↔ ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
      litVal A ((F.getD c []).getD p 0) ≠ litVal A ((F.getD c []).getD q 0) :=
  Iff.rfl

def bad (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → nae F A c

def minl (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → nae F A d

def onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []

def sq (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length →
      (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ,
      p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

def fold (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f

lemma map_getD_zero : ∀ (l : List ℕ) (f : ℕ → ℕ) (n : ℕ), n < l.length →
    (l.map f).getD n 0 = f (l.getD n 0)
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp
  | a :: t, f, n + 1, h => by
      have h' : n < t.length := by simpa using h
      simpa using map_getD_zero t f n h'

lemma nae_lift {Cp L : List (List ℕ)} {f : ℕ → ℕ} {A : ℕ → Bool} {c d : ℕ}
    (him : (Cp.getD c []).map (img f) = L.getD d [])
    (h : nae L A d) : nae Cp (liftA f A) c := by
  rw [nae_iff_val] at h ⊢
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hlen : (Cp.getD c []).length = (L.getD d []).length := by
    rw [← List.length_map, him]
  have e1 : litVal A ((L.getD d []).getD p 0) = litVal A (img f ((Cp.getD c []).getD p 0)) := by
    have himp := congrArg (fun l => litVal A (l.getD p 0)) him
    rw [map_getD_zero (Cp.getD c []) (img f) p (by rw [hlen]; exact hp)] at himp
    exact himp.symm
  have e2 : litVal A ((L.getD d []).getD q 0) = litVal A (img f ((Cp.getD c []).getD q 0)) := by
    have himp := congrArg (fun l => litVal A (l.getD q 0)) him
    rw [map_getD_zero (Cp.getD c []) (img f) q (by rw [hlen]; exact hq)] at himp
    exact himp.symm
  refine ⟨p, by rw [hlen]; exact hp, q, by rw [hlen]; exact hq, ?_⟩
  rw [val_lift, val_lift, ← e1, ← e2]
  exact hpq

def nae3Lit (A : ℕ → Bool) (F : List (List ℕ)) (c : ℕ) : Bool :=
  nae3 (litVal A ((F.getD c []).getD 0 0)) (litVal A ((F.getD c []).getD 1 0))
    (litVal A ((F.getD c []).getD 2 0))

lemma nae3_cases {a b c : Bool} (h : nae3 a b c = true) : a ≠ b ∨ b ≠ c := by
  by_contra hc
  push_neg at hc
  exact nae3_spec h ⟨hc.1, hc.2⟩

lemma nae_of_nae3 {F : List (List ℕ)} {A : ℕ → Bool} {c : ℕ}
    (hcl : (F.getD c []).length = 3) (h : nae3Lit A F c = true) : nae F A c := by
  rw [nae_iff_val]
  rw [nae3Lit] at h
  rcases nae3_cases h with h01 | h12
  · exact ⟨0, by omega, 1, by omega, h01⟩
  · exact ⟨1, by omega, 2, by omega, h12⟩

def minA (d : ℕ) : ℕ → Bool := fun u => (minModels.getD d []).getD u false

def minOk (d : ℕ) : Bool :=
  (List.range 27).all (fun e => (e == d) || nae3Lit (minA d) L e)

lemma minModels_ok : ∀ d : Fin 27, minOk d.val = true := by decide

lemma minA_spec {d e : ℕ} (hd : d < 27) (he : e < 27) (hne : e ≠ d) :
    nae L (minA d) e := by
  have h := minModels_ok ⟨d, hd⟩
  have h1 := List.all_eq_true.mp h e (List.mem_range.mpr he)
  have hne' : (e == d) = false := by simpa using hne
  rw [hne', Bool.false_or] at h1
  exact nae_of_nae3 (by rw [L_clause_len ⟨e, he⟩]) h1

def g (f : ℕ → ℕ) (u : ℕ) : ℕ := f u / 2

def uOf (Cp : List (List ℕ)) (i : ℕ) : ℕ := (Cp.getD (i / 3) []).getD (i % 3) 0 / 2

def srcAt (e : Fin 27 ≃ Fin 27) (d : Fin 27) (p : ℕ) : ℕ := 3 * (e.symm d).val + p

def Mrow (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (d : Fin 27) : List ℕ :=
  [uOf Cp (srcAt e d 0), uOf Cp (srcAt e d 1), uOf Cp (srcAt e d 2)]

def naeM (M : Fin 27 → List ℕ) (A : ℕ → Bool) (c : Fin 27) : Prop :=
  ∃ p, p < (M c).length ∧ ∃ q, q < (M c).length ∧ A ((M c).getD p 0) ≠ A ((M c).getD q 0)

def badM (M : Fin 27 → List ℕ) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c : Fin 27, naeM M A c

def blkAt (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (j : ℕ) : ℕ :=
  if h : j < 81 then uOf Cp (srcAt e ⟨j / 3, by omega⟩ (j % 3)) else 0

lemma Mrow_getD (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (d : Fin 27) {p : ℕ} (hp : p < 3) :
    (Mrow Cp e d).getD p 0 = uOf Cp (srcAt e d p) := by
  match p, hp with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

lemma Mrow_length (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (d : Fin 27) :
    (Mrow Cp e d).length = 3 := rfl

lemma blkAt_three (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (d : ℕ) (hd : d < 27) (p : ℕ)
    (hp : p < 3) : blkAt Cp e (3 * d + p) = uOf Cp (srcAt e ⟨d, hd⟩ p) := by
  unfold blkAt
  have hj : 3 * d + p < 81 := by omega
  rw [dif_pos hj]
  have hfin : (⟨(3 * d + p) / 3, by omega⟩ : Fin 27) = ⟨d, hd⟩ := by
    apply Fin.ext
    show (3 * d + p) / 3 = d
    omega
  rw [hfin]
  have h2 : (3 * d + p) % 3 = p := by omega
  rw [h2]

lemma srcAt_three_mul (e : Fin 27 ≃ Fin 27) (c : Fin 27) (p : ℕ) :
    srcAt e (e c) p = 3 * c.val + p := by
  unfold srcAt
  rw [e.symm_apply_apply]

lemma letter_eq {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val [])
    {d : Fin 27} {p : ℕ} (hp : p < 3) :
    vOf (3 * d.val + p) = g f (uOf Cp (srcAt e d p)) := by
  have hc : (e.symm d).val < 27 := (e.symm d).isLt
  have hmm := hmap (e.symm d)

  have hee : e (e.symm d) = d := e.apply_symm_apply d
  rw [hee] at hmm
  have hlen : p < (Cp.getD (e.symm d).val []).length := by
    rw [hclen (e.symm d).val (e.symm d).isLt]; exact hp
  have hL : (L.getD d.val []).getD p 0 = img f ((Cp.getD (e.symm d).val []).getD p 0) := by
    have := congrArg (fun l => l.getD p 0) hmm
    rw [map_getD_zero (Cp.getD (e.symm d).val []) (img f) p hlen] at this
    exact this.symm
  have hv : vOf (3 * d.val + p) = (L.getD d.val []).getD p 0 / 2 := by
    unfold vOf litAt
    rw [show (3 * d.val + p) / 3 = d.val by omega,
        show (3 * d.val + p) % 3 = p by omega]
  rw [hv, hL, img_div]
  unfold g uOf srcAt
  rw [show (3 * (e.symm d).val + p) / 3 = (e.symm d).val by omega,
      show (3 * (e.symm d).val + p) % 3 = p by omega]

lemma img_even {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val [])
    {c : ℕ} (hc : c < 27) {p : ℕ} (hp : p < (Cp.getD c []).length) :
    img f ((Cp.getD c []).getD p 0) % 2 = 0 := by
  have hmm := hmap ⟨c, hc⟩
  have hlen : p < 3 := by rw [hclen c hc] at hp; exact hp
  have hL : (L.getD (e ⟨c, hc⟩).val []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
    have := congrArg (fun l => l.getD p 0) hmm
    rw [map_getD_zero (Cp.getD c []) (img f) p hp] at this
    exact this.symm
  rw [← hL]
  exact L_even (e ⟨c, hc⟩) ⟨p, hlen⟩

lemma litVal_flip {f : ℕ → ℕ} {A : ℕ → Bool} {l : ℕ} (h : img f l % 2 = 0) :
    litVal (fun u => A u != (f u % 2 == 1)) l = A (l / 2) := by
  unfold litVal
  have key : ((f (l / 2) % 2 == 1) != (l % 2 == 1)) = (img f l % 2 == 1) := by
    rw [img_mod]
    rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one l with h2 | h2 <;> simp [h1, h2]
  rw [Bool.bne_assoc, key, h]
  simp

theorem badM_of_bad {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hbad : bad Cp) (hn : Cp.length = 27)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val []) :
    badM (Mrow Cp e) := by
  rintro ⟨A, hA⟩
  apply hbad
  refine ⟨fun u => A u != (f u % 2 == 1), fun c hc => ?_⟩
  have hc27 : c < 27 := by rw [← hn]; exact hc
  let d : Fin 27 := e ⟨c, hc27⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hA d
  rw [nae_iff_val]
  have hlen3 : (Cp.getD c []).length = 3 := hclen c hc27
  have hp3 : p < 3 := by rw [Mrow_length] at hp; exact hp
  have hq3 : q < 3 := by rw [Mrow_length] at hq; exact hq
  refine ⟨p, by rw [hlen3]; exact hp3, q, by rw [hlen3]; exact hq3, ?_⟩
  have hsym : (e.symm d).val = c := by
    unfold d
    rw [e.symm_apply_apply]
  have e1 : litVal (fun u => A u != (f u % 2 == 1)) ((Cp.getD c []).getD p 0) =
      A ((Mrow Cp e d).getD p 0) := by
    rw [litVal_flip (img_even hclen hmap hc27 (by rw [hlen3]; exact hp3))]
    congr 1
    rw [Mrow_getD Cp e d hp3]
    unfold uOf srcAt
    rw [hsym, show (3 * c + p) / 3 = c by omega, show (3 * c + p) % 3 = p by omega]
  have e2 : litVal (fun u => A u != (f u % 2 == 1)) ((Cp.getD c []).getD q 0) =
      A ((Mrow Cp e d).getD q 0) := by
    rw [litVal_flip (img_even hclen hmap hc27 (by rw [hlen3]; exact hq3))]
    congr 1
    rw [Mrow_getD Cp e d hq3]
    unfold uOf srcAt
    rw [hsym, show (3 * c + q) / 3 = c by omega, show (3 * c + q) % 3 = q by omega]
  rw [e1, e2]
  exact hpq

def blkOf (f : ℕ → ℕ) (w : ℕ) : Finset ℕ := (Finset.range 27).filter (fun u => g f u = w)

lemma blkOf_subset (f : ℕ → ℕ) (w : ℕ) : blkOf f w ⊆ Finset.range 27 :=
  Finset.filter_subset _ _

lemma mem_blkOf {f : ℕ → ℕ} {w u : ℕ} : u ∈ blkOf f w ↔ u < 27 ∧ g f u = w := by
  simp [blkOf]

lemma blkAt_surj {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3) :
    ∀ u, u < 27 → ∃ j : Fin 81, blkAt Cp e j.val = u := by
  intro u hu
  obtain ⟨c, hc, p, hp, hvar⟩ := hsq.2 u (by omega)
  have hc27 : c < 27 := by omega
  have hlen3 : (Cp.getD c []).length = 3 := hclen c hc27
  have hp3 : p < 3 := by rw [hlen3] at hp; exact hp
  refine ⟨⟨3 * (e ⟨c, hc27⟩).val + p, by have := (e ⟨c, hc27⟩).isLt; omega⟩, ?_⟩
  rw [blkAt_three Cp e (e ⟨c, hc27⟩).val (e ⟨c, hc27⟩).isLt p hp3]
  rw [srcAt_three_mul]
  unfold uOf
  rw [show (3 * c + p) / 3 = c by omega, show (3 * c + p) % 3 = p by omega]
  exact hvar

lemma g_lt {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val []) :
    ∀ u, u < 27 → g f u < 21 := by
  intro u hu
  obtain ⟨j, hj⟩ : ∃ j : Fin 81, blkAt Cp e j.val = u := blkAt_surj (f := f) hn hsq hclen u hu
  rw [← hj]
  have hlet := letter_eq hclen hmap (d := ⟨j.val / 3, by omega⟩) (p := j.val % 3) (by omega)
  have hjj : 3 * (j.val / 3) + j.val % 3 = j.val := by omega
  rw [hjj] at hlet
  unfold blkAt
  rw [dif_pos j.isLt]
  rw [← hlet]
  exact vOf_lt j

lemma bCount_sum {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val []) :
    ∑ w ∈ Finset.range 21, (blkOf f w).card = 27 := by
  have H : Set.MapsTo (g f) ↑(Finset.range 27) ↑(Finset.range 21) := by
    intro u hu
    exact Finset.mem_range.mpr (g_lt hn hsq hclen hmap u (Finset.mem_range.mp hu))
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range 27) (t := Finset.range 21) H
  simpa [blkOf] using h.symm

lemma exists_good_letter {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val []) :
    ∃ w, 2 ≤ (blkOf f w).card ∧ (3 ≤ (blkOf f w).card ∨ (w ≠ 5 ∧ w ≠ 14)) := by
  have hsum := bCount_sum hn hsq hclen hmap
  by_contra h
  push_neg at h
  have hle : ∀ w ∈ Finset.range 21, (blkOf f w).card ≤ (if w = 5 ∨ w = 14 then 2 else 1) := by
    intro w hw
    by_cases hw' : w = 5 ∨ w = 14
    · rw [if_pos hw']
      by_contra hlt
      push_neg at hlt
      have hc := (h w (by omega)).1
      omega
    · rw [if_neg hw']
      by_contra hlt
      push_neg at hlt
      have hc := (h w (by omega)).2
      exact hw' (Or.inr (hc (by rintro rfl; exact hw' (Or.inl rfl))))
  have hb := Finset.sum_le_sum hle
  have hc : ∑ w ∈ Finset.range 21, (if w = 5 ∨ w = 14 then 2 else 1) = 23 := by decide
  rw [hc] at hb
  omega

def posSet (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (T : Finset ℕ) : Finset ℕ :=
  (Finset.range 81).filter (fun j => blkAt Cp e j ∈ T)

lemma mem_posSet {Cp : List (List ℕ)} {e : Fin 27 ≃ Fin 27} {T : Finset ℕ} {j : ℕ} :
    j ∈ posSet Cp e T ↔ j < 81 ∧ blkAt Cp e j ∈ T := by
  simp [posSet]

lemma posSet_subset_occSet {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    {w : ℕ} {T : Finset ℕ} (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val [])
    (hT : T ⊆ blkOf f w) : posSet Cp e T ⊆ occSet w := by
  intro j hj
  rw [mem_posSet] at hj
  rw [mem_occSet]
  have hletter := letter_eq hclen hmap (d := ⟨j / 3, by omega⟩) (p := j % 3) (by omega)
  have hjj : 3 * (j / 3) + j % 3 = j := by omega
  rw [hjj] at hletter
  refine ⟨hj.1, ?_⟩
  rw [hletter]
  have := hT hj.2
  have hg := (mem_blkOf.mp this).2
  unfold blkAt at hg
  rw [dif_pos hj.1] at hg
  exact hg

lemma posSet_inj {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    {w : ℕ} {T T' : Finset ℕ} (hT : T ⊆ blkOf f w) (hT' : T' ⊆ blkOf f w)
    (h : posSet Cp e T = posSet Cp e T') : T = T' := by
  ext u
  constructor
  · intro hu
    have hu27 : u < 27 := (mem_blkOf.mp (hT hu)).1
    obtain ⟨j, hj⟩ := blkAt_surj (f := f) hn hsq hclen u hu27
    have hjmem : j.val ∈ posSet Cp e T := by
      rw [mem_posSet]; exact ⟨j.isLt, by rw [hj]; exact hu⟩
    rw [h] at hjmem
    rw [mem_posSet] at hjmem
    rw [← hj]
    exact hjmem.2
  · intro hu
    have hu27 : u < 27 := (mem_blkOf.mp (hT' hu)).1
    obtain ⟨j, hj⟩ := blkAt_surj (f := f) hn hsq hclen u hu27
    have hjmem : j.val ∈ posSet Cp e T' := by
      rw [mem_posSet]; exact ⟨j.isLt, by rw [hj]; exact hu⟩
    rw [← h] at hjmem
    rw [mem_posSet] at hjmem
    rw [← hj]
    exact hjmem.2

lemma posSet_nonempty {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    {w : ℕ} {T : Finset ℕ} (hT : T ⊆ blkOf f w) (hne : T.Nonempty) :
    (posSet Cp e T).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  have hu27 : u < 27 := (mem_blkOf.mp (hT hu)).1
  obtain ⟨j, hj⟩ := blkAt_surj (f := f) hn hsq hclen u hu27
  exact ⟨j.val, by rw [mem_posSet]; exact ⟨j.isLt, by rw [hj]; exact hu⟩⟩

lemma Mrow_getD_blkAt (Cp : List (List ℕ)) (e : Fin 27 ≃ Fin 27) (d : Fin 27) {p : ℕ}
    (hp : p < 3) : (Mrow Cp e d).getD p 0 = blkAt Cp e (3 * d.val + p) := by
  rw [Mrow_getD Cp e d hp, blkAt_three Cp e d.val d.isLt p hp]

def Am (f : ℕ → ℕ) (w : ℕ) (T : Finset ℕ) (vals : List Bool) : ℕ → Bool :=
  fun u => if g f u = w then (if u ∈ T then vals.getD w false else !(vals.getD w false))
           else vals.getD (g f u) false

lemma Am_blkAt {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    {w : ℕ} {T : Finset ℕ} {vals : List Bool}
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    (hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val [])
    {j : ℕ} (hj : j < 81) :
    Am f w T vals (blkAt Cp e j) = mval w (posSet Cp e T) vals j := by
  have hmem : (j ∈ posSet Cp e T) ↔ (blkAt Cp e j ∈ T) := by
    rw [mem_posSet]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  have hlet := letter_eq hclen hmap (d := ⟨j / 3, by omega⟩) (p := j % 3) (by omega)
  have hjj : 3 * (j / 3) + j % 3 = j := by omega
  rw [hjj] at hlet
  unfold Am mval
  simp only [hmem]
  unfold blkAt
  rw [dif_pos hj]
  rw [hlet]

lemma specialSet_subset_five : specialSet 5 ⊆ occSet 5 := by decide
lemma specialSet_subset_fourteen : specialSet 14 ⊆ occSet 14 := by decide

lemma srcAt_div_three (e : Fin 27 ≃ Fin 27) (d : Fin 27) {p : ℕ} (hp : p < 3) :
    srcAt e d p / 3 = (e.symm d).val := by
  unfold srcAt
  omega

lemma srcAt_mod_three (e : Fin 27 ≃ Fin 27) (d : Fin 27) (p : ℕ) :
    srcAt e d p % 3 = p % 3 := by
  unfold srcAt
  omega

lemma blkAt_lt_27 {Cp : List (List ℕ)} {f : ℕ → ℕ} {e : Fin 27 ≃ Fin 27}
    (hn : Cp.length = 27) (hsq : sq Cp)
    (hclen : ∀ c, c < 27 → (Cp.getD c []).length = 3)
    {j : ℕ} (hj : j < 81) : blkAt Cp e j < 27 := by
  have hc : (e.symm ⟨j / 3, by omega⟩).val < Cp.length := by
    have h := (e.symm ⟨j / 3, by omega⟩).isLt
    omega
  have hp : j % 3 < (Cp.getD (e.symm ⟨j / 3, by omega⟩).val []).length := by
    rw [hclen _ (by omega)]; omega
  have hlt := hsq.1 _ hc _ hp
  rw [hn] at hlt
  unfold blkAt
  rw [dif_pos hj]
  unfold uOf
  rw [srcAt_div_three e _ (Nat.mod_lt _ (by norm_num)), srcAt_mod_three]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))]
  exact hlt

theorem core (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hfold : fold Cp L f) (hle : Cp.length ≤ 27) : False := by
  obtain ⟨hsq, hbad, hmin, honto⟩ := hfold
  have hclen : ∀ c, c < Cp.length → (Cp.getD c []).length = 3 := by
    intro c hc
    obtain ⟨d, hd, him⟩ := honto c hc
    have hd27 : d < 27 := by rw [← L_length]; exact hd
    have hlen := congrArg List.length him
    rw [List.length_map, L_clause_len ⟨d, hd27⟩] at hlen
    exact hlen
  have honto' : ∀ c, c < Cp.length → ∃ d, d < 27 ∧ (Cp.getD c []).map (img f) = L.getD d [] := by
    intro c hc
    obtain ⟨d, hd, him⟩ := honto c hc
    exact ⟨d, by rw [← L_length]; exact hd, him⟩
  let phi : (c : ℕ) → c < Cp.length → ℕ := fun c hc => Classical.choose (honto' c hc)
  have phi_spec : ∀ c hc, (Cp.getD c []).map (img f) = L.getD (phi c hc) [] :=
    fun c hc => (Classical.choose_spec (honto' c hc)).2
  have phi_lt : ∀ c hc, phi c hc < 27 := fun c hc => (Classical.choose_spec (honto' c hc)).1
  let Phi : Fin Cp.length → Fin 27 := fun c => ⟨phi c.val c.isLt, phi_lt c.val c.isLt⟩
  have Phi_spec : ∀ c : Fin Cp.length, (Cp.getD c.val []).map (img f) = L.getD (Phi c).val [] :=
    fun c => phi_spec c.val c.isLt
  have hsurj : Function.Surjective Phi := by
    intro d
    by_contra hmiss
    have hmiss' : ∀ c : Fin Cp.length, Phi c ≠ d := fun c hc => hmiss ⟨c, hc⟩
    apply hbad
    refine ⟨liftA f (minA d.val), fun c hc => ?_⟩
    have hc' : c < Cp.length := hc
    have hne : (Phi ⟨c, hc'⟩).val ≠ d.val := by
      intro h
      exact hmiss' ⟨c, hc'⟩ (Fin.ext h)
    exact nae_lift (Phi_spec ⟨c, hc'⟩) (minA_spec d.isLt (Phi ⟨c, hc'⟩).isLt hne)
  have hn : Cp.length = 27 := by
    have h1 : 27 ≤ Cp.length := by
      have := Fintype.card_le_of_surjective Phi hsurj
      simpa using this
    omega
  have hclen' : ∀ c, c < 27 → (Cp.getD c []).length = 3 := fun c hc => hclen c (by omega)
  let Phi27 : Fin 27 → Fin 27 := fun c => Phi (Fin.cast hn.symm c)
  have hsurj27 : Function.Surjective Phi27 := by
    intro d
    obtain ⟨c, hc⟩ := hsurj d
    refine ⟨Fin.cast hn c, ?_⟩
    have hcast : Fin.cast hn.symm (Fin.cast hn c) = c := by simp
    simp only [Phi27, hcast]
    exact hc
  have hinj27 : Function.Injective Phi27 :=
    (Finite.injective_iff_surjective (f := Phi27)).mpr hsurj27
  let e : Fin 27 ≃ Fin 27 := Equiv.ofBijective Phi27 ⟨hinj27, hsurj27⟩
  have hmap : ∀ c : Fin 27, (Cp.getD c.val []).map (img f) = L.getD (e c).val [] := by
    intro c
    have hc : c.val < Cp.length := by omega
    have hec : (e c).val = phi c.val hc := by
      have h1 : e c = Phi27 c := rfl
      rw [h1]
    rw [hec]
    exact phi_spec c.val hc
  have hbadM : badM (Mrow Cp e) := badM_of_bad hbad hn hclen' hmap
  obtain ⟨w, hb2, hbgood⟩ := exists_good_letter (Cp := Cp) (f := f) (e := e) hn hsq hclen' hmap
  have hw21 : w < 21 := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (blkOf f w).card)
    have h1 := g_lt hn hsq hclen' hmap u (mem_blkOf.mp hu).1
    have h2 := (mem_blkOf.mp hu).2
    omega
  set firstBlk := blkAt Cp e ((occL w).headD 0) with hfirstBlk
  have hmem_head : (occL w).headD 0 ∈ occL w := head_mem (k_pos ⟨w, hw21⟩)
  have hhead_lt : (occL w).headD 0 < 81 := (mem_occL.mp hmem_head).1
  have hhead_vof : vOf ((occL w).headD 0) = w := (mem_occL.mp hmem_head).2
  have hfirst_eq : firstBlk = uOf Cp (srcAt e ⟨(occL w).headD 0 / 3, by omega⟩ ((occL w).headD 0 % 3)) := by
    rw [hfirstBlk]
    unfold blkAt
    rw [dif_pos hhead_lt]
  have hfirst_mem : firstBlk ∈ blkOf f w := by
    rw [mem_blkOf]
    constructor
    · have hlt := blkAt_lt_27 (f := f) (e := e) hn hsq hclen' hhead_lt
      rw [hfirstBlk]
      exact hlt
    · rw [hfirst_eq]
      have hlet := letter_eq hclen' hmap (d := ⟨(occL w).headD 0 / 3, by omega⟩) (p := (occL w).headD 0 % 3) (by omega)
      have hjj : 3 * ((occL w).headD 0 / 3) + (occL w).headD 0 % 3 = (occL w).headD 0 := by omega
      rw [hjj] at hlet
      rw [← hlet, hhead_vof]

  have hT1sub : ({firstBlk} : Finset ℕ) ⊆ blkOf f w := by
    intro u hu; rw [Finset.mem_singleton] at hu; rw [hu]; exact hfirst_mem
  have hT1proper : ({firstBlk} : Finset ℕ) ≠ blkOf f w := by
    intro heq
    have hc : (blkOf f w).card = 1 := by rw [← heq]; simp
    omega
  have hns_other : ∀ w' : ℕ, w' ≠ w → specialSet w' ⊆ occSet w' →
      posSet Cp e {firstBlk} ≠ specialSet w' := by
    intro w' hne hsub heq
    have hne' : (posSet Cp e {firstBlk}).Nonempty :=
      posSet_nonempty hn hsq hclen' hT1sub ⟨firstBlk, by simp⟩
    obtain ⟨j, hj⟩ := hne'
    have h1 := posSet_subset_occSet hclen' hmap hT1sub hj
    have h2 : vOf j = w := (mem_occSet.mp h1).2
    rw [heq] at hj
    have h3 : vOf j = w' := (mem_occSet.mp (hsub hj)).2
    rw [h2] at h3
    exact hne h3.symm

  obtain ⟨T, hTsub, hfirstT, hTne, hns5, hns14⟩ : ∃ T : Finset ℕ, T ⊆ blkOf f w ∧ firstBlk ∈ T ∧ T ≠ blkOf f w ∧
      posSet Cp e T ≠ specialSet 5 ∧ posSet Cp e T ≠ specialSet 14 := by
    by_cases hw5 : w = 5 ∨ w = 14
    · have h3 : 3 ≤ (blkOf f w).card := by
        rcases hbgood with h | ⟨h5, h14⟩
        · exact h
        · rcases hw5 with h | h
          · exact absurd h h5
          · exact absurd h h14
      have hErase : 2 ≤ ((blkOf f w).erase firstBlk).card := by
        rw [Finset.card_erase_of_mem hfirst_mem]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((blkOf f w).erase firstBlk).card)
      have haB : a ∈ blkOf f w := Finset.mem_of_mem_erase ha
      have hbB : b ∈ blkOf f w := Finset.mem_of_mem_erase hb
      have haF : a ≠ firstBlk := (Finset.mem_erase.mp ha).1
      have hbF : b ≠ firstBlk := (Finset.mem_erase.mp hb).1
      have hT2sub : ({firstBlk, a} : Finset ℕ) ⊆ blkOf f w := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hfirst_mem
        · exact haB
      have hT3sub : ({firstBlk, b} : Finset ℕ) ⊆ blkOf f w := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hfirst_mem
        · exact hbB
      have hT2proper : ({firstBlk, a} : Finset ℕ) ≠ blkOf f w := by
        intro heq
        have hc : (blkOf f w).card = 2 := by
          rw [← heq]
          simp [show firstBlk ≠ a from fun h => haF h.symm]
        omega
      have hT3proper : ({firstBlk, b} : Finset ℕ) ≠ blkOf f w := by
        intro heq
        have hc : (blkOf f w).card = 2 := by
          rw [← heq]
          simp [show firstBlk ≠ b from fun h => hbF h.symm]
        omega
      have hT1ne2 : ({firstBlk} : Finset ℕ) ≠ {firstBlk, a} := by
        intro heq
        have : a ∈ ({firstBlk} : Finset ℕ) := by rw [heq]; simp
        rw [Finset.mem_singleton] at this
        exact haF this
      have hT1ne3 : ({firstBlk} : Finset ℕ) ≠ {firstBlk, b} := by
        intro heq
        have : b ∈ ({firstBlk} : Finset ℕ) := by rw [heq]; simp
        rw [Finset.mem_singleton] at this
        exact hbF this
      have hT2ne3 : ({firstBlk, a} : Finset ℕ) ≠ {firstBlk, b} := by
        intro heq
        have : a ∈ ({firstBlk, b} : Finset ℕ) := by rw [← heq]; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact haF h
        · exact hab h
      have hP12 : posSet Cp e {firstBlk} ≠ posSet Cp e ({firstBlk, a} : Finset ℕ) :=
        fun h => hT1ne2 (posSet_inj hn hsq hclen' hT1sub hT2sub h)
      by_cases h1 : posSet Cp e {firstBlk} = specialSet 5 ∨ posSet Cp e {firstBlk} = specialSet 14
      · by_cases h2 : posSet Cp e ({firstBlk, a} : Finset ℕ) = specialSet 5 ∨
            posSet Cp e ({firstBlk, a} : Finset ℕ) = specialSet 14
        · refine ⟨{firstBlk, b}, hT3sub, by simp, hT3proper, ?_, ?_⟩
          · intro heq5
            rcases h1 with h1 | h1
            · exact hT1ne3 (posSet_inj hn hsq hclen' hT1sub hT3sub (by rw [h1, heq5]))
            · rcases h2 with h2 | h2
              · exact hT2ne3 (posSet_inj hn hsq hclen' hT2sub hT3sub (by rw [h2, heq5]))
              · exact hP12 (by rw [h1, h2])
          · intro heq14
            rcases h1 with h1 | h1
            · rcases h2 with h2 | h2
              · exact hP12 (by rw [h1, h2])
              · exact hT2ne3 (posSet_inj hn hsq hclen' hT2sub hT3sub (by rw [h2, heq14]))
            · exact hT1ne3 (posSet_inj hn hsq hclen' hT1sub hT3sub (by rw [h1, heq14]))
        · exact ⟨{firstBlk, a}, hT2sub, by simp, hT2proper, (fun h => h2 (Or.inl h)), (fun h => h2 (Or.inr h))⟩
      · exact ⟨{firstBlk}, hT1sub, by simp, hT1proper, (fun h => h1 (Or.inl h)), (fun h => h1 (Or.inr h))⟩
    · exact ⟨{firstBlk}, hT1sub, by simp, hT1proper,
        hns_other 5 (by rintro rfl; exact hw5 (Or.inl rfl)) specialSet_subset_five,
        hns_other 14 (by rintro rfl; exact hw5 (Or.inr rfl)) specialSet_subset_fourteen⟩
  have hSsub : posSet Cp e T ⊆ occSet w := posSet_subset_occSet hclen' hmap hTsub
  have hSfirst : (occL w).headD 0 ∈ posSet Cp e T := by
    rw [mem_posSet]
    exact ⟨hhead_lt, by rw [← hfirstBlk]; exact hfirstT⟩
  have hSns : posSet Cp e T ≠ specialSet w := by
    by_cases hw : w = 5
    · subst hw; exact hns5
    · by_cases hw' : w = 14
      · subst hw'; exact hns14
      · have hne : (posSet Cp e T).Nonempty := posSet_nonempty hn hsq hclen' hTsub ⟨firstBlk, hfirstT⟩
        obtain ⟨j, hj⟩ := hne
        intro heq
        have hempty : specialSet w = ∅ := by simp [specialSet, hw, hw']
        rw [hempty] at heq
        rw [heq] at hj
        simpa using hj
  have hSproper : posSet Cp e T ≠ occSet w := by
    intro heq
    have hsub : blkOf f w ⊆ T := by
      intro u huB
      by_contra huT
      have hu27 : u < 27 := (mem_blkOf.mp huB).1
      obtain ⟨j, hj⟩ := blkAt_surj (f := f) hn hsq hclen' u hu27
      have hmem : j.val ∈ occSet w := by
        rw [mem_occSet]
        refine ⟨j.isLt, ?_⟩
        have hlet := letter_eq hclen' hmap (d := ⟨j.val / 3, by omega⟩) (p := j.val % 3) (by omega)
        have hjj : 3 * (j.val / 3) + j.val % 3 = j.val := by omega
        rw [hjj] at hlet
        rw [hlet]
        have hb : blkAt Cp e j.val = uOf Cp (srcAt e ⟨j.val / 3, by omega⟩ (j.val % 3)) := by
          unfold blkAt
          rw [dif_pos j.isLt]
        rw [← hb, hj]
        exact (mem_blkOf.mp huB).2
      have hnot : j.val ∉ posSet Cp e T := by
        rw [mem_posSet]
        intro h
        exact huT (by rw [← hj]; exact h.2)
      rw [heq] at hnot
      exact hnot hmem
    exact hTne (Finset.Subset.antisymm hTsub hsub)
  obtain ⟨vals, hvals, hlen21⟩ := split_model hw21 hSsub hSfirst hSns hSproper
  let A := Am f w T vals
  have hA : ∀ d : Fin 27, naeM (Mrow Cp e) A d := by
    intro d
    have h3 := List.all_eq_true.mp hvals d.val (List.mem_range.mpr d.isLt)
    have hmv : ∀ p, p < 3 → A ((Mrow Cp e d).getD p 0) = mval w (posSet Cp e T) vals (3 * d.val + p) := by
      intro p hp
      rw [Mrow_getD_blkAt Cp e d hp]
      exact Am_blkAt hclen' hmap (by omega)
    rcases nae3_cases h3 with h01 | h12
    · refine ⟨0, by rw [Mrow_length]; norm_num, 1, by rw [Mrow_length]; norm_num, ?_⟩
      rw [hmv 0 (by norm_num), hmv 1 (by norm_num)]
      exact h01
    · refine ⟨1, by rw [Mrow_length]; norm_num, 2, by rw [Mrow_length]; norm_num, ?_⟩
      rw [hmv 1 (by norm_num), hmv 2 (by norm_num)]
      exact h12
  exact hbadM ⟨A, hA⟩

end PEqualNP.Outside.L_lib_27762_aux

open PEqualNP.Outside.L_lib_27762_aux in

theorem PEqualNP.Outside.L_lib_27762 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22], [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32], [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28], [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20], [28, 40, 18], [34, 22, 6], [20, 32, 16]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 27)) := by
  intro h
  obtain ⟨Cp, f, hfold, hle⟩ := h L rfl
  exact PEqualNP.Outside.L_lib_27762_aux.core Cp f hfold hle

