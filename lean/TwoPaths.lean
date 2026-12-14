import Std

/-!
# Shared-label two-path bound

The selected hubs on a four-vertex path use the low four bits in path order.
Bits 4 and 5 indicate the private and shared label vertices. Every path edge
is present. The private vertex sees only endpoints 0,3. The shared vertex
sees only internal vertices 1,2. All six vertices are optional.

The second path has its own private vertex and the same shared vertex.
The final inequality uses the standard component count for a union along
a single vertex. See the accompanying text for the graph interpretation.
-/
namespace TwoPaths

abbrev Hubs := Fin 16

def flag (b : Bool) : Nat := if b then 1 else 0
def chosen (x : Hubs) (p s : Bool) : Nat := x.val + 16 * flag p + 32 * flag s

/-- Bits in the union of the open neighbourhoods. Each numeral is a row
of the adjacency matrix, read with vertex 0 at the least significant bit. -/
def nbr (a : Nat) : Nat :=
  (((a >>> 0) &&& 1) * 18) |||
  (((a >>> 1) &&& 1) * 37) |||
  (((a >>> 2) &&& 1) * 42) |||
  (((a >>> 3) &&& 1) * 20) |||
  (((a >>> 4) &&& 1) * 9) |||
  (((a >>> 5) &&& 1) * 6)

def count (a : Nat) : Nat :=
  (a &&& 1) + ((a >>> 1) &&& 1) + ((a >>> 2) &&& 1) +
  ((a >>> 3) &&& 1) + ((a >>> 4) &&& 1) + ((a >>> 5) &&& 1)

/-- Expand from a set of reached vertices using only vertices of a. -/
def reach (a : Nat) : Nat → Nat → Nat
  | 0, r => r
  | n+1, r => let t := a &&& (r ||| nbr r)
              if r = t then r else reach a n t

/-- For a nonempty six-bit mask the seed is the least set bit.
Every simple path has length at most five. -/
def firstComponent (a : Nat) := reach a 5 (a &&& (64 - a))

/-- Remove whole components one at a time. On a six-vertex graph
six removals suffice. -/
def components : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => if a = 0 then 0 else 1 + components n (a ^^^ firstComponent a)

def c (x : Hubs) (p s : Bool) : Nat := components 6 (chosen x p s)

def uncov (x : Hubs) (p s : Bool) : Nat :=
  let a := chosen x p s
  count (15 - ((a ||| nbr a) &&& 15))

def tag (x : Hubs) : Nat := if x.val = 0 then 0 else 1
def privateLoss (x : Hubs) (p : Bool) : Nat :=
  if p then 0 else if x.val &&& 9 = 0 then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- One path contributes at least two after charging its tag and any
touched but absent private label. There are 16 × 2 × 2 = 64 cases. -/
theorem onePath : ∀ (x : Hubs) (p s : Bool),
    2 + tag x + privateLoss x p ≤ count x.val + c x p s + uncov x p s := by
  decide +kernel

/-- The independence number of each tag is two. -/
theorem pathIndependence :
    (∀ x : Hubs, x.val &&& nbr x.val = 0 → count x.val ≤ 2) ∧
    (∃ x : Hubs, x.val &&& nbr x.val = 0 ∧ count x.val = 2) := by
  refine ⟨by decide +kernel, 9, ?_⟩
  decide +kernel

def sharedLoss (x y : Hubs) (s : Bool) : Nat :=
  if s then 0 else if (x.val ||| y.val) &&& 6 = 0 then 0 else 1

/-- The only double-counted vertex is the shared label, when present.
In that case the component containing it on each side becomes one. -/
def unionComponents (x y : Hubs) (p q s : Bool) : Nat :=
  c x p s + c y q s - flag s

theorem sharedCost (x y : Hubs) (s : Bool) : flag s + sharedLoss x y s ≤ 1 := by
  unfold flag sharedLoss
  split <;> simp_all
  split <;> decide

/-- Both paths together. The left side charges the tags hit by
the selected hubs (one per nonempty choice) and the three possible absent
labels that were touched. -/
theorem bound (x y : Hubs) (p q s : Bool) :
    3 + tag x + tag y + privateLoss x p + privateLoss y q + sharedLoss x y s ≤
    count x.val + count y.val + unionComponents x y p q s + uncov x p s + uncov y q s := by
  have a := onePath x p s
  have b := onePath y q s
  have d := sharedCost x y s
  unfold unionComponents
  omega

#print axioms onePath
#print axioms pathIndependence
#print axioms sharedCost
#print axioms bound

end TwoPaths

