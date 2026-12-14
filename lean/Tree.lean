import Std

/-!
# Edge-count certificate for one path with two label vertices

All variables are natural numbers. The six vertex choices and seven edge
choices are bits by the hypotheses. The four e variables are unrestricted
apart from the displayed coverage bounds. Only two cycle inequalities are used.
-/
namespace LocalTree

set_option maxHeartbeats 4000000

theorem bound
    (w0 w1 w2 w3 v z t01 t12 t23 t0v t3v t1z t2z e0 e1 e2 e3 tag loss : Nat)
    (hw0 : w0 ≤ 1) (hw1 : w1 ≤ 1) (hw2 : w2 ≤ 1) (hw3 : w3 ≤ 1)
    (hv : v ≤ 1) (hz : z ≤ 1)
    (h01a : t01 ≤ w0) (h01b : t01 ≤ w1)
    (h12a : t12 ≤ w1) (h12b : t12 ≤ w2)
    (h23a : t23 ≤ w2) (h23b : t23 ≤ w3)
    (h0va : t0v ≤ w0) (h0vb : t0v ≤ v)
    (h3va : t3v ≤ w3) (h3vb : t3v ≤ v)
    (h1za : t1z ≤ w1) (h1zb : t1z ≤ z)
    (h2za : t2z ≤ w2) (h2zb : t2z ≤ z)
    (hc5 : t01 + t12 + t23 + t0v + t3v ≤ 4)
    (hc3 : t12 + t1z + t2z ≤ 2)
    (he0 : 1 ≤ w0 + w1 + v + e0)
    (he1 : 1 ≤ w1 + w0 + w2 + z + e1)
    (he2 : 1 ≤ w2 + w1 + w3 + z + e2)
    (he3 : 1 ≤ w3 + w2 + v + e3)
    (htag : tag ≤ 1) (htouch : tag ≤ w0 + w1 + w2 + w3)
    (hloss : loss ≤ 1) (habs : loss + v ≤ 1) (hend : loss ≤ w0 + w3) :
    2 + tag + loss + (t01 + t12 + t23 + t0v + t3v + t1z + t2z) ≤
    2 * (w0 + w1 + w2 + w3) + v + z + (e0 + e1 + e2 + e3) := by
  have bit : ∀ n : Nat, n ≤ 1 → n = 0 ∨ n = 1 := by omega
  rcases bit w0 hw0 with rfl | rfl <;>
    rcases bit w1 hw1 with rfl | rfl <;>
    rcases bit w2 hw2 with rfl | rfl <;>
    rcases bit w3 hw3 with rfl | rfl <;>
    rcases bit v hv with rfl | rfl <;>
    rcases bit z hz with rfl | rfl <;>
    omega

#print axioms bound
end LocalTree


/-!
# Certificate for connected domination on the 81-vertex graph

The variables s and t encode selected vertices and selected tree edges.
We prove a lower bound for a relaxation. Valid means the usual binary
selection constraints, domination, edge count, cut and forest inequalities.
Every spanning tree on a connected dominating set supplies such data.
The mathematical translation is described in lean/README.md.
-/
namespace Tree81
set_option maxHeartbeats 40000000
set_option maxRecDepth 16384
set_option linter.unusedVariables false

def edges : List (Nat × Nat) := [
  (0,1),(1,2),(1,4),(1,12),(1,22),(1,33),(1,40),(1,50),(1,61),
  (2,12),(2,40),(3,4),(3,5),(3,6),(3,7),(3,8),(3,68),(5,6),
  (5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,10),(8,11),(9,14),
  (9,17),(10,42),(10,45),(11,15),(11,16),(11,43),(11,44),(12,13),(12,40),
  (13,21),(13,32),(14,15),(14,25),(14,26),(15,16),(15,27),(15,28),(16,17),
  (16,36),(16,37),(17,38),(17,39),(18,22),(18,23),(18,24),(18,69),(19,23),
  (19,25),(19,27),(19,70),(20,21),(20,26),(20,28),(20,71),(21,24),(29,33),
  (29,34),(29,35),(29,72),(30,34),(30,36),(30,38),(30,73),(31,32),(31,37),
  (31,39),(31,74),(32,35),(40,41),(41,49),(41,60),(42,43),(42,53),(42,54),
  (43,44),(43,55),(43,56),(44,45),(44,64),(44,65),(45,66),(45,67),(46,50),
  (46,51),(46,52),(46,75),(47,51),(47,53),(47,55),(47,76),(48,49),(48,54),
  (48,56),(48,77),(49,52),(57,61),(57,62),(57,63),(57,78),(58,62),(58,64),
  (58,66),(58,79),(59,60),(59,65),(59,67),(59,80),(60,63)]

def sumN : List Nat → Nat
  | [] => 0
  | h :: rest => rest.foldl Nat.add h

def tot (f : Nat → Nat) (A : List Nat) : Nat := sumN (A.map f)
def used (t : Nat → Nat → Nat) (L : List (Nat × Nat)) : Nat :=
  sumN (L.map fun e => t e.1 e.2)
def between (A : List Nat) := edges.filter fun e => A.contains e.1 != A.contains e.2
def within (A : List Nat) := edges.filter fun e => A.contains e.1 && A.contains e.2
def near (i : Nat) :=
  (edges.filter fun e => e.1 == i || e.2 == i).map fun e => if i == e.1 then e.2 else e.1

structure Valid (s : Nat → Nat) (t : Nat → Nat → Nat) : Prop where
  bit : ∀ i, i < 81 → s i ≤ 1
  ends : ∀ a b, (a,b) ∈ edges → t a b ≤ s a ∧ t a b ≤ s b
  dom : ∀ i, i < 81 → 1 ≤ s i + tot s (near i)
  size : used t edges + 1 = tot s (List.range 81)
  cuts : ∀ A i j, i ∈ A → j ∉ A → j < 81 → (A.all (fun z => z < 81)) = true →
    s i + s j ≤ 1 + used t (between A)
  rank : ∀ A i, A.Nodup → i ∈ A → (A.all (fun z => z < 81)) = true →
    used t (within A) + s i ≤ tot s A

variable {s : Nat → Nat} {t : Nat → Nat → Nat}


theorem forced1 (h : Valid s t) : s 1 = 1 := by
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have b1 := h.bit 1 (by decide)
  have e0_1 := h.ends 0 1 (by decide +kernel)
  have d68 : 1 ≤ s 68 + (s 3) := h.dom 68 (by decide)
  have cut0_68 : s 0 + s 68 ≤ 1 + (t 0 1) := h.cuts [0] 0 68 (by decide) (by decide) (by decide) (by decide)
  have cut0_3 : s 0 + s 3 ≤ 1 + (t 0 1) := h.cuts [0] 0 3 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced3 (h : Valid s t) : s 3 = 1 := by
  have d68 : 1 ≤ s 68 + (s 3) := h.dom 68 (by decide)
  have b3 := h.bit 3 (by decide)
  have e3_68 := h.ends 3 68 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut68_0 : s 68 + s 0 ≤ 1 + (t 3 68) := h.cuts [68] 68 0 (by decide) (by decide) (by decide) (by decide)
  have cut68_1 : s 68 + s 1 ≤ 1 + (t 3 68) := h.cuts [68] 68 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced18 (h : Valid s t) : s 18 = 1 := by
  have d69 : 1 ≤ s 69 + (s 18) := h.dom 69 (by decide)
  have b18 := h.bit 18 (by decide)
  have e18_69 := h.ends 18 69 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut69_0 : s 69 + s 0 ≤ 1 + (t 18 69) := h.cuts [69] 69 0 (by decide) (by decide) (by decide) (by decide)
  have cut69_1 : s 69 + s 1 ≤ 1 + (t 18 69) := h.cuts [69] 69 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced19 (h : Valid s t) : s 19 = 1 := by
  have d70 : 1 ≤ s 70 + (s 19) := h.dom 70 (by decide)
  have b19 := h.bit 19 (by decide)
  have e19_70 := h.ends 19 70 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut70_0 : s 70 + s 0 ≤ 1 + (t 19 70) := h.cuts [70] 70 0 (by decide) (by decide) (by decide) (by decide)
  have cut70_1 : s 70 + s 1 ≤ 1 + (t 19 70) := h.cuts [70] 70 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced20 (h : Valid s t) : s 20 = 1 := by
  have d71 : 1 ≤ s 71 + (s 20) := h.dom 71 (by decide)
  have b20 := h.bit 20 (by decide)
  have e20_71 := h.ends 20 71 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut71_0 : s 71 + s 0 ≤ 1 + (t 20 71) := h.cuts [71] 71 0 (by decide) (by decide) (by decide) (by decide)
  have cut71_1 : s 71 + s 1 ≤ 1 + (t 20 71) := h.cuts [71] 71 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced29 (h : Valid s t) : s 29 = 1 := by
  have d72 : 1 ≤ s 72 + (s 29) := h.dom 72 (by decide)
  have b29 := h.bit 29 (by decide)
  have e29_72 := h.ends 29 72 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut72_0 : s 72 + s 0 ≤ 1 + (t 29 72) := h.cuts [72] 72 0 (by decide) (by decide) (by decide) (by decide)
  have cut72_1 : s 72 + s 1 ≤ 1 + (t 29 72) := h.cuts [72] 72 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced30 (h : Valid s t) : s 30 = 1 := by
  have d73 : 1 ≤ s 73 + (s 30) := h.dom 73 (by decide)
  have b30 := h.bit 30 (by decide)
  have e30_73 := h.ends 30 73 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut73_0 : s 73 + s 0 ≤ 1 + (t 30 73) := h.cuts [73] 73 0 (by decide) (by decide) (by decide) (by decide)
  have cut73_1 : s 73 + s 1 ≤ 1 + (t 30 73) := h.cuts [73] 73 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced31 (h : Valid s t) : s 31 = 1 := by
  have d74 : 1 ≤ s 74 + (s 31) := h.dom 74 (by decide)
  have b31 := h.bit 31 (by decide)
  have e31_74 := h.ends 31 74 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut74_0 : s 74 + s 0 ≤ 1 + (t 31 74) := h.cuts [74] 74 0 (by decide) (by decide) (by decide) (by decide)
  have cut74_1 : s 74 + s 1 ≤ 1 + (t 31 74) := h.cuts [74] 74 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced46 (h : Valid s t) : s 46 = 1 := by
  have d75 : 1 ≤ s 75 + (s 46) := h.dom 75 (by decide)
  have b46 := h.bit 46 (by decide)
  have e46_75 := h.ends 46 75 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut75_0 : s 75 + s 0 ≤ 1 + (t 46 75) := h.cuts [75] 75 0 (by decide) (by decide) (by decide) (by decide)
  have cut75_1 : s 75 + s 1 ≤ 1 + (t 46 75) := h.cuts [75] 75 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced47 (h : Valid s t) : s 47 = 1 := by
  have d76 : 1 ≤ s 76 + (s 47) := h.dom 76 (by decide)
  have b47 := h.bit 47 (by decide)
  have e47_76 := h.ends 47 76 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut76_0 : s 76 + s 0 ≤ 1 + (t 47 76) := h.cuts [76] 76 0 (by decide) (by decide) (by decide) (by decide)
  have cut76_1 : s 76 + s 1 ≤ 1 + (t 47 76) := h.cuts [76] 76 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced48 (h : Valid s t) : s 48 = 1 := by
  have d77 : 1 ≤ s 77 + (s 48) := h.dom 77 (by decide)
  have b48 := h.bit 48 (by decide)
  have e48_77 := h.ends 48 77 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut77_0 : s 77 + s 0 ≤ 1 + (t 48 77) := h.cuts [77] 77 0 (by decide) (by decide) (by decide) (by decide)
  have cut77_1 : s 77 + s 1 ≤ 1 + (t 48 77) := h.cuts [77] 77 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced57 (h : Valid s t) : s 57 = 1 := by
  have d78 : 1 ≤ s 78 + (s 57) := h.dom 78 (by decide)
  have b57 := h.bit 57 (by decide)
  have e57_78 := h.ends 57 78 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut78_0 : s 78 + s 0 ≤ 1 + (t 57 78) := h.cuts [78] 78 0 (by decide) (by decide) (by decide) (by decide)
  have cut78_1 : s 78 + s 1 ≤ 1 + (t 57 78) := h.cuts [78] 78 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced58 (h : Valid s t) : s 58 = 1 := by
  have d79 : 1 ≤ s 79 + (s 58) := h.dom 79 (by decide)
  have b58 := h.bit 58 (by decide)
  have e58_79 := h.ends 58 79 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut79_0 : s 79 + s 0 ≤ 1 + (t 58 79) := h.cuts [79] 79 0 (by decide) (by decide) (by decide) (by decide)
  have cut79_1 : s 79 + s 1 ≤ 1 + (t 58 79) := h.cuts [79] 79 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem forced59 (h : Valid s t) : s 59 = 1 := by
  have d80 : 1 ≤ s 80 + (s 59) := h.dom 80 (by decide)
  have b59 := h.bit 59 (by decide)
  have e59_80 := h.ends 59 80 (by decide +kernel)
  have d0 : 1 ≤ s 0 + (s 1) := h.dom 0 (by decide)
  have cut80_0 : s 80 + s 0 ≤ 1 + (t 59 80) := h.cuts [80] 80 0 (by decide) (by decide) (by decide) (by decide)
  have cut80_1 : s 80 + s 1 ≤ 1 + (t 59 80) := h.cuts [80] 80 1 (by decide) (by decide) (by decide) (by decide)
  omega

theorem path0 (h : Valid s t) : 2 + (min 1 (s 14 + s 15 + s 16 + s 17)) + (1 - (s 9 + s 6)) + (t 14 15 + t 15 16 + t 16 17 + t 9 14 + t 9 17 + t 11 15 + t 11 16) ≤ 2 * (s 14 + s 15 + s 16 + s 17) + s 9 + s 11 + (((s 25 - t 14 25) + (s 26 - t 14 26)) + ((s 27 - t 15 27) + (s 28 - t 15 28)) + ((s 36 - t 16 36) + (s 37 - t 16 37)) + ((s 38 - t 17 38) + (s 39 - t 17 39))) := by
  have b14 := h.bit 14 (by decide)
  have b15 := h.bit 15 (by decide)
  have b16 := h.bit 16 (by decide)
  have b17 := h.bit 17 (by decide)
  have b9 := h.bit 9 (by decide)
  have b11 := h.bit 11 (by decide)
  have e14_15 := h.ends 14 15 (by decide +kernel)
  have e15_16 := h.ends 15 16 (by decide +kernel)
  have e16_17 := h.ends 16 17 (by decide +kernel)
  have e9_14 := h.ends 9 14 (by decide +kernel)
  have e9_17 := h.ends 9 17 (by decide +kernel)
  have e11_15 := h.ends 11 15 (by decide +kernel)
  have e11_16 := h.ends 11 16 (by decide +kernel)
  have five : (t 9 14 + t 9 17 + t 14 15 + t 15 16 + t 16 17) + s 9 ≤ (s 14 + s 15 + s 16 + s 17 + s 9) := h.rank [14,15,16,17,9] 9 (by decide) (by decide) (by decide)
  have three : (t 11 15 + t 11 16 + t 15 16) + s 11 ≤ (s 15 + s 16 + s 11) := h.rank [15,16,11] 11 (by decide) (by decide) (by decide)
  have d14 : 1 ≤ s 14 + (s 9 + s 15 + s 25 + s 26) := h.dom 14 (by decide)
  have e14_25 := h.ends 14 25 (by decide +kernel)
  have e14_26 := h.ends 14 26 (by decide +kernel)
  have d15 : 1 ≤ s 15 + (s 11 + s 14 + s 16 + s 27 + s 28) := h.dom 15 (by decide)
  have e15_27 := h.ends 15 27 (by decide +kernel)
  have e15_28 := h.ends 15 28 (by decide +kernel)
  have d16 : 1 ≤ s 16 + (s 11 + s 15 + s 17 + s 36 + s 37) := h.dom 16 (by decide)
  have e16_36 := h.ends 16 36 (by decide +kernel)
  have e16_37 := h.ends 16 37 (by decide +kernel)
  have d17 : 1 ≤ s 17 + (s 9 + s 16 + s 38 + s 39) := h.dom 17 (by decide)
  have e17_38 := h.ends 17 38 (by decide +kernel)
  have e17_39 := h.ends 17 39 (by decide +kernel)
  have d9 : 1 ≤ s 9 + (s 6 + s 14 + s 17) := h.dom 9 (by decide)
  apply LocalTree.bound (s 14) (s 15) (s 16) (s 17) (s 9) (s 11) (t 14 15) (t 15 16) (t 16 17) (t 9 14) (t 9 17) (t 11 15) (t 11 16) ((s 25 - t 14 25) + (s 26 - t 14 26)) ((s 27 - t 15 27) + (s 28 - t 15 28)) ((s 36 - t 16 36) + (s 37 - t 16 37)) ((s 38 - t 17 38) + (s 39 - t 17 39)) (min 1 (s 14 + s 15 + s 16 + s 17)) (1 - (s 9 + s 6))
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b9
  · exact b11
  · exact e14_15.1
  · exact e14_15.2
  · exact e15_16.1
  · exact e15_16.2
  · exact e16_17.1
  · exact e16_17.2
  · exact e9_14.2
  · exact e9_14.1
  · exact e9_17.2
  · exact e9_17.1
  · exact e11_15.2
  · exact e11_15.1
  · exact e11_16.2
  · exact e11_16.1
  all_goals omega

theorem upper0 (h : Valid s t) : 2 + (t 12 13 + t 13 21 + t 13 32) ≤ (s 12 + s 21 + s 32) + 2 * s 13 + (min 1 (s 14 + s 15 + s 16 + s 17)) := by
  have b13 := h.bit 13 (by decide)
  have d13 : 1 ≤ s 13 + (s 12 + s 21 + s 32) := h.dom 13 (by decide)
  have q1 := forced1 h
  have cut13_1 : s 13 + s 1 ≤ 1 + (t 12 13 + t 13 21 + t 13 32) := h.cuts [13] 13 1 (by decide) (by decide) (by decide) (by decide)
  have e12_13 := h.ends 12 13 (by decide +kernel)
  have e13_21 := h.ends 13 21 (by decide +kernel)
  have e13_32 := h.ends 13 32 (by decide +kernel)
  have q20 := forced20 h
  have cut20_1 : s 20 + s 1 ≤ 1 + (t 14 26 + t 15 28 + t 20 21) := h.cuts [20,26,28,71] 20 1 (by decide) (by decide) (by decide) (by decide)
  have e14_26 := h.ends 14 26 (by decide +kernel)
  have e15_28 := h.ends 15 28 (by decide +kernel)
  have e20_21 := h.ends 20 21 (by decide +kernel)
  have q31 := forced31 h
  have cut31_1 : s 31 + s 1 ≤ 1 + (t 16 37 + t 17 39 + t 31 32) := h.cuts [31,37,39,74] 31 1 (by decide) (by decide) (by decide) (by decide)
  have e16_37 := h.ends 16 37 (by decide +kernel)
  have e17_39 := h.ends 17 39 (by decide +kernel)
  have e31_32 := h.ends 31 32 (by decide +kernel)
  omega

theorem path1 (h : Valid s t) : 2 + (min 1 (s 42 + s 43 + s 44 + s 45)) + (1 - (s 10 + s 7)) + (t 42 43 + t 43 44 + t 44 45 + t 10 42 + t 10 45 + t 11 43 + t 11 44) ≤ 2 * (s 42 + s 43 + s 44 + s 45) + s 10 + s 11 + (((s 53 - t 42 53) + (s 54 - t 42 54)) + ((s 55 - t 43 55) + (s 56 - t 43 56)) + ((s 64 - t 44 64) + (s 65 - t 44 65)) + ((s 66 - t 45 66) + (s 67 - t 45 67))) := by
  have b42 := h.bit 42 (by decide)
  have b43 := h.bit 43 (by decide)
  have b44 := h.bit 44 (by decide)
  have b45 := h.bit 45 (by decide)
  have b10 := h.bit 10 (by decide)
  have b11 := h.bit 11 (by decide)
  have e42_43 := h.ends 42 43 (by decide +kernel)
  have e43_44 := h.ends 43 44 (by decide +kernel)
  have e44_45 := h.ends 44 45 (by decide +kernel)
  have e10_42 := h.ends 10 42 (by decide +kernel)
  have e10_45 := h.ends 10 45 (by decide +kernel)
  have e11_43 := h.ends 11 43 (by decide +kernel)
  have e11_44 := h.ends 11 44 (by decide +kernel)
  have five : (t 10 42 + t 10 45 + t 42 43 + t 43 44 + t 44 45) + s 10 ≤ (s 42 + s 43 + s 44 + s 45 + s 10) := h.rank [42,43,44,45,10] 10 (by decide) (by decide) (by decide)
  have three : (t 11 43 + t 11 44 + t 43 44) + s 11 ≤ (s 43 + s 44 + s 11) := h.rank [43,44,11] 11 (by decide) (by decide) (by decide)
  have d42 : 1 ≤ s 42 + (s 10 + s 43 + s 53 + s 54) := h.dom 42 (by decide)
  have e42_53 := h.ends 42 53 (by decide +kernel)
  have e42_54 := h.ends 42 54 (by decide +kernel)
  have d43 : 1 ≤ s 43 + (s 11 + s 42 + s 44 + s 55 + s 56) := h.dom 43 (by decide)
  have e43_55 := h.ends 43 55 (by decide +kernel)
  have e43_56 := h.ends 43 56 (by decide +kernel)
  have d44 : 1 ≤ s 44 + (s 11 + s 43 + s 45 + s 64 + s 65) := h.dom 44 (by decide)
  have e44_64 := h.ends 44 64 (by decide +kernel)
  have e44_65 := h.ends 44 65 (by decide +kernel)
  have d45 : 1 ≤ s 45 + (s 10 + s 44 + s 66 + s 67) := h.dom 45 (by decide)
  have e45_66 := h.ends 45 66 (by decide +kernel)
  have e45_67 := h.ends 45 67 (by decide +kernel)
  have d10 : 1 ≤ s 10 + (s 7 + s 42 + s 45) := h.dom 10 (by decide)
  apply LocalTree.bound (s 42) (s 43) (s 44) (s 45) (s 10) (s 11) (t 42 43) (t 43 44) (t 44 45) (t 10 42) (t 10 45) (t 11 43) (t 11 44) ((s 53 - t 42 53) + (s 54 - t 42 54)) ((s 55 - t 43 55) + (s 56 - t 43 56)) ((s 64 - t 44 64) + (s 65 - t 44 65)) ((s 66 - t 45 66) + (s 67 - t 45 67)) (min 1 (s 42 + s 43 + s 44 + s 45)) (1 - (s 10 + s 7))
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b10
  · exact b11
  · exact e42_43.1
  · exact e42_43.2
  · exact e43_44.1
  · exact e43_44.2
  · exact e44_45.1
  · exact e44_45.2
  · exact e10_42.2
  · exact e10_42.1
  · exact e10_45.2
  · exact e10_45.1
  · exact e11_43.2
  · exact e11_43.1
  · exact e11_44.2
  · exact e11_44.1
  all_goals omega

theorem upper1 (h : Valid s t) : 2 + (t 40 41 + t 41 49 + t 41 60) ≤ (s 40 + s 49 + s 60) + 2 * s 41 + (min 1 (s 42 + s 43 + s 44 + s 45)) := by
  have b41 := h.bit 41 (by decide)
  have d41 : 1 ≤ s 41 + (s 40 + s 49 + s 60) := h.dom 41 (by decide)
  have q1 := forced1 h
  have cut41_1 : s 41 + s 1 ≤ 1 + (t 40 41 + t 41 49 + t 41 60) := h.cuts [41] 41 1 (by decide) (by decide) (by decide) (by decide)
  have e40_41 := h.ends 40 41 (by decide +kernel)
  have e41_49 := h.ends 41 49 (by decide +kernel)
  have e41_60 := h.ends 41 60 (by decide +kernel)
  have q48 := forced48 h
  have cut48_1 : s 48 + s 1 ≤ 1 + (t 42 54 + t 43 56 + t 48 49) := h.cuts [48,54,56,77] 48 1 (by decide) (by decide) (by decide) (by decide)
  have e42_54 := h.ends 42 54 (by decide +kernel)
  have e43_56 := h.ends 43 56 (by decide +kernel)
  have e48_49 := h.ends 48 49 (by decide +kernel)
  have q59 := forced59 h
  have cut59_1 : s 59 + s 1 ≤ 1 + (t 44 65 + t 45 67 + t 59 60) := h.cuts [59,65,67,80] 59 1 (by decide) (by decide) (by decide) (by decide)
  have e44_65 := h.ends 44 65 (by decide +kernel)
  have e45_67 := h.ends 45 67 (by decide +kernel)
  have e59_60 := h.ends 59 60 (by decide +kernel)
  omega

theorem fee0 (h : Valid s t) : 1 + t 6 9 ≤ s 9 + s 6 + (1 - (s 9 + s 6)) := by
  have e6_9 := h.ends 6 9 (by decide +kernel)
  omega

theorem fee1 (h : Valid s t) : 1 + t 7 10 ≤ s 10 + s 7 + (1 - (s 10 + s 7)) := by
  have e7_10 := h.ends 7 10 (by decide +kernel)
  omega

theorem fee2 (h : Valid s t) : t 8 11 ≤ s 8 := by
  have e8_11 := h.ends 8 11 (by decide +kernel)
  omega

theorem output21 (h : Valid s t) : t 20 21 ≤ s 21 := by
  have e20_21 := h.ends 20 21 (by decide +kernel)
  omega

theorem output32 (h : Valid s t) : t 31 32 ≤ s 32 := by
  have e31_32 := h.ends 31 32 (by decide +kernel)
  omega

theorem output49 (h : Valid s t) : t 48 49 ≤ s 49 := by
  have e48_49 := h.ends 48 49 (by decide +kernel)
  omega

theorem output60 (h : Valid s t) : t 59 60 ≤ s 60 := by
  have e59_60 := h.ends 59 60 (by decide +kernel)
  omega

theorem clique1 (h : Valid s t) : (t 1 2 + t 1 12 + t 1 40 + t 2 12 + t 2 40 + t 12 40) ≤ 2 * s 2 + (s 12 + s 40) := by
  have r : (t 1 2 + t 1 12 + t 1 40 + t 2 12 + t 2 40 + t 12 40) + s 1 ≤ (s 1 + s 2 + s 12 + s 40) := h.rank [1,2,12,40] 1 (by decide) (by decide) (by decide)
  omega

theorem clique3 (h : Valid s t) : (t 3 5 + t 3 6 + t 3 7 + t 3 8 + t 5 6 + t 5 7 + t 5 8 + t 6 7 + t 6 8 + t 7 8) ≤ 2 * s 5 + (s 6 + s 7 + s 8) := by
  have r : (t 3 5 + t 3 6 + t 3 7 + t 3 8 + t 5 6 + t 5 7 + t 5 8 + t 6 7 + t 6 8 + t 7 8) + s 3 ≤ (s 3 + s 5 + s 6 + s 7 + s 8) := h.rank [3,5,6,7,8] 3 (by decide) (by decide) (by decide)
  omega

theorem leaf0 (h : Valid s t) : t 0 1 ≤ 2 * s 0 := by
  have e0_1 := h.ends 0 1 (by decide +kernel)
  omega

theorem leaf68 (h : Valid s t) : t 3 68 ≤ 2 * s 68 := by
  have e3_68 := h.ends 3 68 (by decide +kernel)
  omega

theorem leaf69 (h : Valid s t) : t 18 69 ≤ 2 * s 69 := by
  have e18_69 := h.ends 18 69 (by decide +kernel)
  omega

theorem leaf70 (h : Valid s t) : t 19 70 ≤ 2 * s 70 := by
  have e19_70 := h.ends 19 70 (by decide +kernel)
  omega

theorem leaf71 (h : Valid s t) : t 20 71 ≤ 2 * s 71 := by
  have e20_71 := h.ends 20 71 (by decide +kernel)
  omega

theorem leaf72 (h : Valid s t) : t 29 72 ≤ 2 * s 72 := by
  have e29_72 := h.ends 29 72 (by decide +kernel)
  omega

theorem leaf73 (h : Valid s t) : t 30 73 ≤ 2 * s 73 := by
  have e30_73 := h.ends 30 73 (by decide +kernel)
  omega

theorem leaf74 (h : Valid s t) : t 31 74 ≤ 2 * s 74 := by
  have e31_74 := h.ends 31 74 (by decide +kernel)
  omega

theorem leaf75 (h : Valid s t) : t 46 75 ≤ 2 * s 75 := by
  have e46_75 := h.ends 46 75 (by decide +kernel)
  omega

theorem leaf76 (h : Valid s t) : t 47 76 ≤ 2 * s 76 := by
  have e47_76 := h.ends 47 76 (by decide +kernel)
  omega

theorem leaf77 (h : Valid s t) : t 48 77 ≤ 2 * s 77 := by
  have e48_77 := h.ends 48 77 (by decide +kernel)
  omega

theorem leaf78 (h : Valid s t) : t 57 78 ≤ 2 * s 78 := by
  have e57_78 := h.ends 57 78 (by decide +kernel)
  omega

theorem leaf79 (h : Valid s t) : t 58 79 ≤ 2 * s 79 := by
  have e58_79 := h.ends 58 79 (by decide +kernel)
  omega

theorem leaf80 (h : Valid s t) : t 59 80 ≤ 2 * s 80 := by
  have e59_80 := h.ends 59 80 (by decide +kernel)
  omega

theorem port4 (h : Valid s t) : (t 1 4 + t 3 4) ≤ 2 * s 4 := by
  have e1_4 := h.ends 1 4 (by decide +kernel)
  have e3_4 := h.ends 3 4 (by decide +kernel)
  omega

theorem port22 (h : Valid s t) : (t 1 22 + t 18 22) ≤ 2 * s 22 := by
  have e1_22 := h.ends 1 22 (by decide +kernel)
  have e18_22 := h.ends 18 22 (by decide +kernel)
  omega

theorem port23 (h : Valid s t) : (t 18 23 + t 19 23) ≤ 2 * s 23 := by
  have e18_23 := h.ends 18 23 (by decide +kernel)
  have e19_23 := h.ends 19 23 (by decide +kernel)
  omega

theorem port24 (h : Valid s t) : (t 18 24 + t 21 24) ≤ 2 * s 24 := by
  have e18_24 := h.ends 18 24 (by decide +kernel)
  have e21_24 := h.ends 21 24 (by decide +kernel)
  omega

theorem port25 (h : Valid s t) : (t 14 25 + t 19 25) + (s 25 - t 14 25) ≤ 2 * s 25 := by
  have e14_25 := h.ends 14 25 (by decide +kernel)
  have e19_25 := h.ends 19 25 (by decide +kernel)
  omega

theorem port26 (h : Valid s t) : (t 14 26 + t 20 26) + (s 26 - t 14 26) ≤ 2 * s 26 := by
  have e14_26 := h.ends 14 26 (by decide +kernel)
  have e20_26 := h.ends 20 26 (by decide +kernel)
  omega

theorem port27 (h : Valid s t) : (t 15 27 + t 19 27) + (s 27 - t 15 27) ≤ 2 * s 27 := by
  have e15_27 := h.ends 15 27 (by decide +kernel)
  have e19_27 := h.ends 19 27 (by decide +kernel)
  omega

theorem port28 (h : Valid s t) : (t 15 28 + t 20 28) + (s 28 - t 15 28) ≤ 2 * s 28 := by
  have e15_28 := h.ends 15 28 (by decide +kernel)
  have e20_28 := h.ends 20 28 (by decide +kernel)
  omega

theorem port33 (h : Valid s t) : (t 1 33 + t 29 33) ≤ 2 * s 33 := by
  have e1_33 := h.ends 1 33 (by decide +kernel)
  have e29_33 := h.ends 29 33 (by decide +kernel)
  omega

theorem port34 (h : Valid s t) : (t 29 34 + t 30 34) ≤ 2 * s 34 := by
  have e29_34 := h.ends 29 34 (by decide +kernel)
  have e30_34 := h.ends 30 34 (by decide +kernel)
  omega

theorem port35 (h : Valid s t) : (t 29 35 + t 32 35) ≤ 2 * s 35 := by
  have e29_35 := h.ends 29 35 (by decide +kernel)
  have e32_35 := h.ends 32 35 (by decide +kernel)
  omega

theorem port36 (h : Valid s t) : (t 16 36 + t 30 36) + (s 36 - t 16 36) ≤ 2 * s 36 := by
  have e16_36 := h.ends 16 36 (by decide +kernel)
  have e30_36 := h.ends 30 36 (by decide +kernel)
  omega

theorem port37 (h : Valid s t) : (t 16 37 + t 31 37) + (s 37 - t 16 37) ≤ 2 * s 37 := by
  have e16_37 := h.ends 16 37 (by decide +kernel)
  have e31_37 := h.ends 31 37 (by decide +kernel)
  omega

theorem port38 (h : Valid s t) : (t 17 38 + t 30 38) + (s 38 - t 17 38) ≤ 2 * s 38 := by
  have e17_38 := h.ends 17 38 (by decide +kernel)
  have e30_38 := h.ends 30 38 (by decide +kernel)
  omega

theorem port39 (h : Valid s t) : (t 17 39 + t 31 39) + (s 39 - t 17 39) ≤ 2 * s 39 := by
  have e17_39 := h.ends 17 39 (by decide +kernel)
  have e31_39 := h.ends 31 39 (by decide +kernel)
  omega

theorem port50 (h : Valid s t) : (t 1 50 + t 46 50) ≤ 2 * s 50 := by
  have e1_50 := h.ends 1 50 (by decide +kernel)
  have e46_50 := h.ends 46 50 (by decide +kernel)
  omega

theorem port51 (h : Valid s t) : (t 46 51 + t 47 51) ≤ 2 * s 51 := by
  have e46_51 := h.ends 46 51 (by decide +kernel)
  have e47_51 := h.ends 47 51 (by decide +kernel)
  omega

theorem port52 (h : Valid s t) : (t 46 52 + t 49 52) ≤ 2 * s 52 := by
  have e46_52 := h.ends 46 52 (by decide +kernel)
  have e49_52 := h.ends 49 52 (by decide +kernel)
  omega

theorem port53 (h : Valid s t) : (t 42 53 + t 47 53) + (s 53 - t 42 53) ≤ 2 * s 53 := by
  have e42_53 := h.ends 42 53 (by decide +kernel)
  have e47_53 := h.ends 47 53 (by decide +kernel)
  omega

theorem port54 (h : Valid s t) : (t 42 54 + t 48 54) + (s 54 - t 42 54) ≤ 2 * s 54 := by
  have e42_54 := h.ends 42 54 (by decide +kernel)
  have e48_54 := h.ends 48 54 (by decide +kernel)
  omega

theorem port55 (h : Valid s t) : (t 43 55 + t 47 55) + (s 55 - t 43 55) ≤ 2 * s 55 := by
  have e43_55 := h.ends 43 55 (by decide +kernel)
  have e47_55 := h.ends 47 55 (by decide +kernel)
  omega

theorem port56 (h : Valid s t) : (t 43 56 + t 48 56) + (s 56 - t 43 56) ≤ 2 * s 56 := by
  have e43_56 := h.ends 43 56 (by decide +kernel)
  have e48_56 := h.ends 48 56 (by decide +kernel)
  omega

theorem port61 (h : Valid s t) : (t 1 61 + t 57 61) ≤ 2 * s 61 := by
  have e1_61 := h.ends 1 61 (by decide +kernel)
  have e57_61 := h.ends 57 61 (by decide +kernel)
  omega

theorem port62 (h : Valid s t) : (t 57 62 + t 58 62) ≤ 2 * s 62 := by
  have e57_62 := h.ends 57 62 (by decide +kernel)
  have e58_62 := h.ends 58 62 (by decide +kernel)
  omega

theorem port63 (h : Valid s t) : (t 57 63 + t 60 63) ≤ 2 * s 63 := by
  have e57_63 := h.ends 57 63 (by decide +kernel)
  have e60_63 := h.ends 60 63 (by decide +kernel)
  omega

theorem port64 (h : Valid s t) : (t 44 64 + t 58 64) + (s 64 - t 44 64) ≤ 2 * s 64 := by
  have e44_64 := h.ends 44 64 (by decide +kernel)
  have e58_64 := h.ends 58 64 (by decide +kernel)
  omega

theorem port65 (h : Valid s t) : (t 44 65 + t 59 65) + (s 65 - t 44 65) ≤ 2 * s 65 := by
  have e44_65 := h.ends 44 65 (by decide +kernel)
  have e59_65 := h.ends 59 65 (by decide +kernel)
  omega

theorem port66 (h : Valid s t) : (t 45 66 + t 58 66) + (s 66 - t 45 66) ≤ 2 * s 66 := by
  have e45_66 := h.ends 45 66 (by decide +kernel)
  have e58_66 := h.ends 58 66 (by decide +kernel)
  omega

theorem port67 (h : Valid s t) : (t 45 67 + t 59 67) + (s 67 - t 45 67) ≤ 2 * s 67 := by
  have e45_67 := h.ends 45 67 (by decide +kernel)
  have e59_67 := h.ends 59 67 (by decide +kernel)
  omega

theorem anchors (h : Valid s t) : 28 ≤ 2 * (s 1 + s 3 + s 18 + s 19 + s 20 + s 29 + s 30 + s 31 + s 46 + s 47 + s 48 + s 57 + s 58 + s 59) := by
  have q1 := forced1 h
  have q3 := forced3 h
  have q18 := forced18 h
  have q19 := forced19 h
  have q20 := forced20 h
  have q29 := forced29 h
  have q30 := forced30 h
  have q31 := forced31 h
  have q46 := forced46 h
  have q47 := forced47 h
  have q48 := forced48 h
  have q57 := forced57 h
  have q58 := forced58 h
  have q59 := forced59 h
  omega

theorem treeBound (h : Valid s t) : 37 ≤ tot s (List.range 81) := by
  have size : (t 0 1 + t 1 2 + t 1 4 + t 1 12 + t 1 22 + t 1 33 + t 1 40 + t 1 50 + t 1 61 + t 2 12 + t 2 40 + t 3 4 + t 3 5 + t 3 6 + t 3 7 + t 3 8 + t 3 68 + t 5 6 + t 5 7 + t 5 8 + t 6 7 + t 6 8 + t 6 9 + t 7 8 + t 7 10 + t 8 11 + t 9 14 + t 9 17 + t 10 42 + t 10 45 + t 11 15 + t 11 16 + t 11 43 + t 11 44 + t 12 13 + t 12 40 + t 13 21 + t 13 32 + t 14 15 + t 14 25 + t 14 26 + t 15 16 + t 15 27 + t 15 28 + t 16 17 + t 16 36 + t 16 37 + t 17 38 + t 17 39 + t 18 22 + t 18 23 + t 18 24 + t 18 69 + t 19 23 + t 19 25 + t 19 27 + t 19 70 + t 20 21 + t 20 26 + t 20 28 + t 20 71 + t 21 24 + t 29 33 + t 29 34 + t 29 35 + t 29 72 + t 30 34 + t 30 36 + t 30 38 + t 30 73 + t 31 32 + t 31 37 + t 31 39 + t 31 74 + t 32 35 + t 40 41 + t 41 49 + t 41 60 + t 42 43 + t 42 53 + t 42 54 + t 43 44 + t 43 55 + t 43 56 + t 44 45 + t 44 64 + t 44 65 + t 45 66 + t 45 67 + t 46 50 + t 46 51 + t 46 52 + t 46 75 + t 47 51 + t 47 53 + t 47 55 + t 47 76 + t 48 49 + t 48 54 + t 48 56 + t 48 77 + t 49 52 + t 57 61 + t 57 62 + t 57 63 + t 57 78 + t 58 62 + t 58 64 + t 58 66 + t 58 79 + t 59 60 + t 59 65 + t 59 67 + t 59 80 + t 60 63) + 1 = (s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 + s 16 + s 17 + s 18 + s 19 + s 20 + s 21 + s 22 + s 23 + s 24 + s 25 + s 26 + s 27 + s 28 + s 29 + s 30 + s 31 + s 32 + s 33 + s 34 + s 35 + s 36 + s 37 + s 38 + s 39 + s 40 + s 41 + s 42 + s 43 + s 44 + s 45 + s 46 + s 47 + s 48 + s 49 + s 50 + s 51 + s 52 + s 53 + s 54 + s 55 + s 56 + s 57 + s 58 + s 59 + s 60 + s 61 + s 62 + s 63 + s 64 + s 65 + s 66 + s 67 + s 68 + s 69 + s 70 + s 71 + s 72 + s 73 + s 74 + s 75 + s 76 + s 77 + s 78 + s 79 + s 80) := h.size
  have total := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (path0 h) (Nat.add_le_add (upper0 h) (path1 h))) (Nat.add_le_add (Nat.add_le_add (upper1 h) (fee0 h)) (Nat.add_le_add (fee1 h) (fee2 h)))) (Nat.add_le_add (Nat.add_le_add (output21 h) (Nat.add_le_add (output32 h) (output49 h))) (Nat.add_le_add (Nat.add_le_add (output60 h) (clique1 h)) (Nat.add_le_add (clique3 h) (leaf0 h))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (leaf68 h) (Nat.add_le_add (leaf69 h) (leaf70 h))) (Nat.add_le_add (Nat.add_le_add (leaf71 h) (leaf72 h)) (Nat.add_le_add (leaf73 h) (leaf74 h)))) (Nat.add_le_add (Nat.add_le_add (leaf75 h) (Nat.add_le_add (leaf76 h) (leaf77 h))) (Nat.add_le_add (Nat.add_le_add (leaf78 h) (leaf79 h)) (Nat.add_le_add (leaf80 h) (port4 h)))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (port22 h) (Nat.add_le_add (port23 h) (port24 h))) (Nat.add_le_add (Nat.add_le_add (port25 h) (port26 h)) (Nat.add_le_add (port27 h) (port28 h)))) (Nat.add_le_add (Nat.add_le_add (port33 h) (Nat.add_le_add (port34 h) (port35 h))) (Nat.add_le_add (Nat.add_le_add (port36 h) (port37 h)) (Nat.add_le_add (port38 h) (port39 h))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (port50 h) (Nat.add_le_add (port51 h) (port52 h))) (Nat.add_le_add (Nat.add_le_add (port53 h) (port54 h)) (Nat.add_le_add (port55 h) (port56 h)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (port61 h) (port62 h)) (Nat.add_le_add (port63 h) (port64 h))) (Nat.add_le_add (Nat.add_le_add (port65 h) (port66 h)) (Nat.add_le_add (port67 h) (anchors h))))))
  change 37 ≤ (s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 + s 14 + s 15 + s 16 + s 17 + s 18 + s 19 + s 20 + s 21 + s 22 + s 23 + s 24 + s 25 + s 26 + s 27 + s 28 + s 29 + s 30 + s 31 + s 32 + s 33 + s 34 + s 35 + s 36 + s 37 + s 38 + s 39 + s 40 + s 41 + s 42 + s 43 + s 44 + s 45 + s 46 + s 47 + s 48 + s 49 + s 50 + s 51 + s 52 + s 53 + s 54 + s 55 + s 56 + s 57 + s 58 + s 59 + s 60 + s 61 + s 62 + s 63 + s 64 + s 65 + s 66 + s 67 + s 68 + s 69 + s 70 + s 71 + s 72 + s 73 + s 74 + s 75 + s 76 + s 77 + s 78 + s 79 + s 80)
  omega

#print axioms treeBound
end Tree81
