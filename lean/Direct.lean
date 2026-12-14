import Std

/-!
# A direct kernel check of the two-path inequality

This file is independent of TwoPaths.lean. In particular it does not assume
an identity for the component count after gluing. It enumerates all 2,048
induced subgraphs using the entire eleven-vertex adjacency matrix.

The path orders are 0-1-2-3 and 4-5-6-7. Private labels 8 and 9 see
the respective endpoint pairs. The shared label 10 sees 1,2,5,6.
-/
namespace Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- The open neighbourhood of an eleven-bit mask. -/
def nbr (s : Nat) : Nat :=
  (((s >>> 0) &&& 1) * 258) |||
  (((s >>> 1) &&& 1) * 1029) |||
  (((s >>> 2) &&& 1) * 1034) |||
  (((s >>> 3) &&& 1) * 260) |||
  (((s >>> 4) &&& 1) * 544) |||
  (((s >>> 5) &&& 1) * 1104) |||
  (((s >>> 6) &&& 1) * 1184) |||
  (((s >>> 7) &&& 1) * 576) |||
  (((s >>> 8) &&& 1) * 9) |||
  (((s >>> 9) &&& 1) * 144) |||
  (((s >>> 10) &&& 1) * 102)

def count (s : Nat) : Nat :=
  ((s >>> 0) &&& 1) +
  ((s >>> 1) &&& 1) +
  ((s >>> 2) &&& 1) +
  ((s >>> 3) &&& 1) +
  ((s >>> 4) &&& 1) +
  ((s >>> 5) &&& 1) +
  ((s >>> 6) &&& 1) +
  ((s >>> 7) &&& 1) +
  ((s >>> 8) &&& 1) +
  ((s >>> 9) &&& 1) +
  ((s >>> 10) &&& 1)

def grow (s r : Nat) : Nat := (r ||| nbr r) &&& s

def closure (s : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k+1, r => let t := grow s r
              if t = r then r else closure s k t

/-- Starting at the least set bit, follow all paths of length ≤ 10. -/
def firstComponent (s : Nat) : Nat :=
  closure s 10 (s &&& (2048 - s))

def components : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, s => if s = 0 then 0 else 1 + components k (s ^^^ firstComponent s)

def tags (s : Nat) : Nat :=
  (if s &&& 15 = 0 then 0 else 1) + (if s &&& 240 = 0 then 0 else 1)

def absentTouchedLabels (s : Nat) : Nat :=
  count ((nbr s >>> 8) &&& (7 - (s >>> 8)))

def uncovered (s : Nat) : Nat :=
  count (255 - ((s ||| nbr s) &&& 255))

def goal (s : Nat) : Prop :=
  3 + absentTouchedLabels s + tags s ≤
  count (s &&& 255) + components 11 s + uncovered s

instance goalDec (s : Nat) : Decidable (goal s) := by unfold goal; infer_instance

/-- All selections of hubs and all choices of active parents. -/
theorem direct : ∀ p : Fin 8, ∀ x : Fin 256, goal (x.val + 256 * p.val) := by
  decide +kernel

theorem independent : ∀ s : Fin 256, s.val &&& nbr s.val = 0 →
    count (s.val &&& 15) ≤ 2 ∧ count (s.val &&& 240) ≤ 2 := by decide +kernel

theorem attained : 153 &&& nbr 153 = 0 ∧ count (153 &&& 15) = 2 ∧
    count (153 &&& 240) = 2 := by decide +kernel

#print axioms direct
#print axioms independent
#print axioms attained
end Direct

