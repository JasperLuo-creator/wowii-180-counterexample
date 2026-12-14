import Std

/-!
# Arithmetic for the 81-vertex example

The connected domination calculation below is conditional on the structural
bounds of sections 4 and 5 of the manuscript. It does not formalize their
graph-theoretic derivation. The bipartite upper bound in the next namespace
uses the given edge list directly, without a normalization assumption.
-/
namespace Accounting

/-- l counts a and the two x's. delta records u. hit records a nonempty
intersection with the corresponding four-vertex path. -/
theorem laneCharge (l delta hit : Nat) (du : delta ≤ 1)
    (nonempty : 1 ≤ l) (route : hit = 0 → 2 ≤ l) :
    2 + delta * (l - 1) ≤ l + delta + hit := by
  have d : delta = 0 ∨ delta = 1 := by omega
  rcases d with rfl | rfl <;> simp <;> omega

/-- x,p,k,kp denote |X|, |P|, |K|, |K ∩ K_P| respectively.
h counts selected S vertices. C is the component count before restoring S.
c,e,d and hit0+hit1 are the local path quantities. -/
theorem cdsBound
    (x p k kp h C c e d l0 l1 delta0 delta1 hit0 hit1 : Nat)
    (du0 : delta0 ≤ 1) (du1 : delta1 ≤ 1)
    (ne0 : 1 ≤ l0) (ne1 : 1 ≤ l1)
    (route0 : hit0 = 0 → 2 ≤ l0) (route1 : hit1 = 0 → 2 ≤ l1)
    (ports : C + e ≤ h + 1)
    (pieces : 14 + c ≤ C + kp + delta0 * (l0 - 1) + delta1 * (l1 - 1))
    (labels : 3 + kp ≤ p + k + d)
    (paths : 3 + d + hit0 + hit1 ≤ x + c + e) :
    37 ≤ h + 14 + x + p + k + l0 + delta0 + l1 + delta1 := by
  have a := laneCharge l0 delta0 hit0 du0 ne0 route0
  have b := laneCharge l1 delta1 hit1 du1 ne1 route1
  omega

theorem gap (L b alpha M : Nat) (internal : 37 + L ≤ 81)
    (bip : b ≤ 68) (independent : 50 ≤ alpha) (even : 62 ≤ M) :
    L + b < 1 + alpha + M := by omega

#print axioms cdsBound
#print axioms gap

end Accounting

namespace Bipartite81

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- 0 is omitted. 1 and 2 are the two colours. -/
abbrev Colour := Fin 3
abbrev Painting := Nat → Colour
def hit (x : Colour) : Nat := if x = 0 then 0 else 1
def ok (x y : Colour) : Prop := x = 0 ∨ x ≠ y

instance okDec (x y : Colour) : Decidable (ok x y) := by unfold ok; infer_instance

theorem hit_le (x : Colour) : hit x ≤ 1 := by unfold hit; split <;> decide

theorem hit_full {x : Colour} (h : hit x = 1) : x ≠ 0 := by
  intro e
  simp [hit,e] at h

theorem adj {x y : Colour} (o : ok x y) (a : x ≠ 0) : x ≠ y :=
  o.resolve_left a

theorem via : ∀ a b c : Colour, ok a b → ok c b →
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a = c := by decide

/-- A selected path vertex and all its lane data would create a 9-cycle. -/
theorem nine (p t o x u pt px tu ou : Colour)
    (hp_pt : ok p pt) (ht_pt : ok t pt) (hp_px : ok p px) (hx_px : ok x px)
    (ht_tu : ok t tu) (hu_tu : ok u tu) (ho_ou : ok o ou) (hu_ou : ok u ou)
    (ho_x : ok o x) :
    hit p + hit t + hit o + hit x + hit u + hit pt + hit px + hit tu + hit ou ≤ 8 := by
  apply Classical.byContradiction
  intro bad
  have bp := hit_le p
  have bt := hit_le t
  have bo := hit_le o
  have bx := hit_le x
  have bu := hit_le u
  have bpt := hit_le pt
  have bpx := hit_le px
  have btu := hit_le tu
  have bou := hit_le ou
  have ap : p ≠ 0 := hit_full (by omega)
  have a_t : t ≠ 0 := hit_full (by omega)
  have ao : o ≠ 0 := hit_full (by omega)
  have ax : x ≠ 0 := hit_full (by omega)
  have au : u ≠ 0 := hit_full (by omega)
  have apt : pt ≠ 0 := hit_full (by omega)
  have apx : px ≠ 0 := hit_full (by omega)
  have atu : tu ≠ 0 := hit_full (by omega)
  have aou : ou ≠ 0 := hit_full (by omega)
  have e1 := via _ _ _ ho_ou hu_ou ao aou au
  have e2 := via _ _ _ hu_tu ht_tu au atu a_t
  have e3 := via _ _ _ ht_pt hp_pt a_t apt ap
  have e4 := via _ _ _ hp_px hx_px ap apx ax
  exact adj ho_x ao (e1.trans (e2.trans (e3.trans e4)))

/-- The two selected adjacent path vertices also exclude an entire tip. -/
theorem five (t u v tu tv : Colour)
    (ht_tu : ok t tu) (hu_tu : ok u tu) (ht_tv : ok t tv) (hv_tv : ok v tv)
    (hu_v : ok u v) :
    hit t + hit u + hit v + hit tu + hit tv ≤ 4 := by
  apply Classical.byContradiction
  intro bad
  have bt := hit_le t
  have bu := hit_le u
  have bv := hit_le v
  have btu := hit_le tu
  have btv := hit_le tv
  have a_t : t ≠ 0 := hit_full (by omega)
  have au : u ≠ 0 := hit_full (by omega)
  have av : v ≠ 0 := hit_full (by omega)
  have atu : tu ≠ 0 := hit_full (by omega)
  have atv : tv ≠ 0 := hit_full (by omega)
  have e1 := via _ _ _ hu_tu ht_tu au atu a_t
  have e2 := via _ _ _ ht_tv hv_tv a_t atv av
  exact adj hu_v au (e1.trans e2)

/-- At least two of these twelve vertices are omitted. If u and v are
both selected, apply the two five-cycle bounds. If only one is selected,
apply a nine-cycle bound. -/
theorem lane (p t o x u v pt px tu ou tv ov : Colour)
    (hp_pt : ok p pt)
    (ht_pt : ok t pt)
    (hp_px : ok p px)
    (hx_px : ok x px)
    (ht_tu : ok t tu)
    (hu_tu : ok u tu)
    (ho_ou : ok o ou)
    (hu_ou : ok u ou)
    (ht_tv : ok t tv)
    (hv_tv : ok v tv)
    (ho_ov : ok o ov)
    (hv_ov : ok v ov)
    (ho_x : ok o x)
    (hu_v : ok u v) :
    hit p + hit t + hit o + hit x + hit u + hit v + hit pt + hit px + hit tu + hit ou + hit tv + hit ov ≤ 10 := by
  have bp := hit_le p
  have bt := hit_le t
  have bo := hit_le o
  have bx := hit_le x
  have bu := hit_le u
  have bv := hit_le v
  have bpt := hit_le pt
  have bpx := hit_le px
  have btu := hit_le tu
  have bou := hit_le ou
  have btv := hit_le tv
  have bov := hit_le ov
  have n1 := nine p t o x u pt px tu ou hp_pt ht_pt hp_px hx_px ht_tu hu_tu ho_ou hu_ou ho_x
  have n2 := nine p t o x v pt px tv ov hp_pt ht_pt hp_px hx_px ht_tv hv_tv ho_ov hv_ov ho_x
  have t1 := five t u v tu tv ht_tu hu_tu ht_tv hv_tv hu_v
  have t2 := five o u v ou ov ho_ou hu_ou ho_ov hv_ov hu_v
  by_cases eu : hit u = 0
  · omega
  by_cases ev : hit v = 0 <;> omega

theorem clique4 : ∀ a b c d : Colour,
    ok a b → ok a c → ok a d → ok b c → ok b d → ok c d →
    hit a + hit b + hit c + hit d ≤ 2 := by
  decide +kernel

theorem clique5 : ∀ a b c d e : Colour,
    ok a b → ok a c → ok a d → ok a e → ok b c → ok b d → ok b e → ok c d → ok c e → ok d e →
    hit a + hit b + hit c + hit d + hit e ≤ 2 := by
  decide +kernel

/-- The 115 pairs below are the undirected edges of the supplied 81-vertex graph. -/
def edges : List (Nat × Nat) := [
  (0,1), (1,2), (1,4), (1,12), (1,22), (1,33), (1,40), (1,50), (1,61),
  (2,12), (2,40), (3,4), (3,5), (3,6), (3,7), (3,8), (3,68), (5,6),
  (5,7), (5,8), (6,7), (6,8), (6,9), (7,8), (7,10), (8,11), (9,14),
  (9,17), (10,42), (10,45), (11,15), (11,16), (11,43), (11,44), (12,13), (12,40),
  (13,21), (13,32), (14,15), (14,25), (14,26), (15,16), (15,27), (15,28), (16,17),
  (16,36), (16,37), (17,38), (17,39), (18,22), (18,23), (18,24), (18,69), (19,23),
  (19,25), (19,27), (19,70), (20,21), (20,26), (20,28), (20,71), (21,24), (29,33),
  (29,34), (29,35), (29,72), (30,34), (30,36), (30,38), (30,73), (31,32), (31,37),
  (31,39), (31,74), (32,35), (40,41), (41,49), (41,60), (42,43), (42,53), (42,54),
  (43,44), (43,55), (43,56), (44,45), (44,64), (44,65), (45,66), (45,67), (46,50),
  (46,51), (46,52), (46,75), (47,51), (47,53), (47,55), (47,76), (48,49), (48,54),
  (48,56), (48,77), (49,52), (57,61), (57,62), (57,63), (57,78), (58,62), (58,64),
  (58,66), (58,79), (59,60), (59,65), (59,67), (59,80), (60,63)]

def Valid (f : Painting) : Prop :=
  ∀ i j : Nat, (i,j) ∈ edges → ok (f i) (f j)

def selected (f : Painting) : Nat :=
  hit (f 0) + hit (f 1) + hit (f 2) + hit (f 3) + hit (f 4) + hit (f 5) +
  hit (f 6) + hit (f 7) + hit (f 8) + hit (f 9) + hit (f 10) + hit (f 11) +
  hit (f 12) + hit (f 13) + hit (f 14) + hit (f 15) + hit (f 16) + hit (f 17) +
  hit (f 18) + hit (f 19) + hit (f 20) + hit (f 21) + hit (f 22) + hit (f 23) +
  hit (f 24) + hit (f 25) + hit (f 26) + hit (f 27) + hit (f 28) + hit (f 29) +
  hit (f 30) + hit (f 31) + hit (f 32) + hit (f 33) + hit (f 34) + hit (f 35) +
  hit (f 36) + hit (f 37) + hit (f 38) + hit (f 39) + hit (f 40) + hit (f 41) +
  hit (f 42) + hit (f 43) + hit (f 44) + hit (f 45) + hit (f 46) + hit (f 47) +
  hit (f 48) + hit (f 49) + hit (f 50) + hit (f 51) + hit (f 52) + hit (f 53) +
  hit (f 54) + hit (f 55) + hit (f 56) + hit (f 57) + hit (f 58) + hit (f 59) +
  hit (f 60) + hit (f 61) + hit (f 62) + hit (f 63) + hit (f 64) + hit (f 65) +
  hit (f 66) + hit (f 67) + hit (f 68) + hit (f 69) + hit (f 70) + hit (f 71) +
  hit (f 72) + hit (f 73) + hit (f 74) + hit (f 75) + hit (f 76) + hit (f 77) +
  hit (f 78) + hit (f 79) + hit (f 80)

/-- Any 0,1,2 assignment whose nonzero colours form a proper two-colouring
on every listed edge uses at most 68 of the 81 vertices. -/
theorem bipartiteBound (f : Painting) (e : Valid f) : selected f ≤ 68 := by
  have cl0 := clique4 (f 1) (f 2) (f 12) (f 40)
    (e 1 2 (by decide +kernel)) (e 1 12 (by decide +kernel)) (e 1 40 (by decide +kernel))
    (e 2 12 (by decide +kernel)) (e 2 40 (by decide +kernel)) (e 12 40 (by decide +kernel))
  have cl1 := clique5 (f 3) (f 5) (f 6) (f 7) (f 8)
    (e 3 5 (by decide +kernel)) (e 3 6 (by decide +kernel)) (e 3 7 (by decide +kernel))
    (e 3 8 (by decide +kernel)) (e 5 6 (by decide +kernel)) (e 5 7 (by decide +kernel))
    (e 5 8 (by decide +kernel)) (e 6 7 (by decide +kernel)) (e 6 8 (by decide +kernel))
    (e 7 8 (by decide +kernel))
  have l0 := lane (f 18) (f 19) (f 20) (f 21) (f 14) (f 15) (f 23) (f 24) (f 25) (f 26) (f 27) (f 28)
    (e 18 23 (by decide +kernel)) (e 19 23 (by decide +kernel)) (e 18 24 (by decide +kernel))
    (e 21 24 (by decide +kernel)) (e 19 25 (by decide +kernel)) (e 14 25 (by decide +kernel))
    (e 20 26 (by decide +kernel)) (e 14 26 (by decide +kernel)) (e 19 27 (by decide +kernel))
    (e 15 27 (by decide +kernel)) (e 20 28 (by decide +kernel)) (e 15 28 (by decide +kernel))
    (e 20 21 (by decide +kernel)) (e 14 15 (by decide +kernel))
  have l1 := lane (f 29) (f 30) (f 31) (f 32) (f 16) (f 17) (f 34) (f 35) (f 36) (f 37) (f 38) (f 39)
    (e 29 34 (by decide +kernel)) (e 30 34 (by decide +kernel)) (e 29 35 (by decide +kernel))
    (e 32 35 (by decide +kernel)) (e 30 36 (by decide +kernel)) (e 16 36 (by decide +kernel))
    (e 31 37 (by decide +kernel)) (e 16 37 (by decide +kernel)) (e 30 38 (by decide +kernel))
    (e 17 38 (by decide +kernel)) (e 31 39 (by decide +kernel)) (e 17 39 (by decide +kernel))
    (e 31 32 (by decide +kernel)) (e 16 17 (by decide +kernel))
  have l2 := lane (f 46) (f 47) (f 48) (f 49) (f 42) (f 43) (f 51) (f 52) (f 53) (f 54) (f 55) (f 56)
    (e 46 51 (by decide +kernel)) (e 47 51 (by decide +kernel)) (e 46 52 (by decide +kernel))
    (e 49 52 (by decide +kernel)) (e 47 53 (by decide +kernel)) (e 42 53 (by decide +kernel))
    (e 48 54 (by decide +kernel)) (e 42 54 (by decide +kernel)) (e 47 55 (by decide +kernel))
    (e 43 55 (by decide +kernel)) (e 48 56 (by decide +kernel)) (e 43 56 (by decide +kernel))
    (e 48 49 (by decide +kernel)) (e 42 43 (by decide +kernel))
  have l3 := lane (f 57) (f 58) (f 59) (f 60) (f 44) (f 45) (f 62) (f 63) (f 64) (f 65) (f 66) (f 67)
    (e 57 62 (by decide +kernel)) (e 58 62 (by decide +kernel)) (e 57 63 (by decide +kernel))
    (e 60 63 (by decide +kernel)) (e 58 64 (by decide +kernel)) (e 44 64 (by decide +kernel))
    (e 59 65 (by decide +kernel)) (e 44 65 (by decide +kernel)) (e 58 66 (by decide +kernel))
    (e 45 66 (by decide +kernel)) (e 59 67 (by decide +kernel)) (e 45 67 (by decide +kernel))
    (e 59 60 (by decide +kernel)) (e 44 45 (by decide +kernel))
  have u0 := hit_le (f 0)
  have u4 := hit_le (f 4)
  have u9 := hit_le (f 9)
  have u10 := hit_le (f 10)
  have u11 := hit_le (f 11)
  have u13 := hit_le (f 13)
  have u22 := hit_le (f 22)
  have u33 := hit_le (f 33)
  have u41 := hit_le (f 41)
  have u50 := hit_le (f 50)
  have u61 := hit_le (f 61)
  have u68 := hit_le (f 68)
  have u69 := hit_le (f 69)
  have u70 := hit_le (f 70)
  have u71 := hit_le (f 71)
  have u72 := hit_le (f 72)
  have u73 := hit_le (f 73)
  have u74 := hit_le (f 74)
  have u75 := hit_le (f 75)
  have u76 := hit_le (f 76)
  have u77 := hit_le (f 77)
  have u78 := hit_le (f 78)
  have u79 := hit_le (f 79)
  have u80 := hit_le (f 80)
  unfold selected
  omega

#print axioms lane
#print axioms bipartiteBound
end Bipartite81

