import Witness
import Accounting
import Tree

/-!
The finite statement proved below is the negation of a relaxation of the
proposed inequality on the specified graph. All three edge lists agree.
A proof of the original inequality for this graph would supply a solution
to the relaxation via the internal tree of a maximum-leaf spanning tree.
See README.md for the elementary translation to graph terminology.
-/
namespace Counterexample81
open Witness81

theorem sameEdges :
    (Witness81.edges.map (fun e => (e.1.val, e.2.val)) = Tree81.edges) ∧
    Tree81.edges = Bipartite81.edges := by decide +kernel

/-- For any independent set and any root with its distance function,
there are a feasible internal tree and a partial proper two-colouring
satisfying the proposed comparison. The witnesses may depend on the
independent set and the root. -/
def RelaxedComparison : Prop :=
  ∀ I : List V, Independent I →
  ∀ (r : V) (d : V → Nat), Shortest r d →
  ∃ (s : Nat → Nat) (t : Nat → Nat → Nat) (f : Bipartite81.Painting),
    Tree81.Valid s t ∧ Bipartite81.Valid f ∧
    1 + I.length + evenCount d ≤
      (81 - Tree81.tot s (List.range 81)) + Bipartite81.selected f

theorem counterexample : ¬ RelaxedComparison := by
  intro h
  obtain ⟨s,t,f,ht,hf,hclaim⟩ :=
    h witness independent_fifty.1 0 level even_sixty_two.1
  have a := Tree81.treeBound ht
  have b := Bipartite81.bipartiteBound f hf
  rw [independent_fifty.2, even_sixty_two.2] at hclaim
  omega

#print axioms sameEdges
#print axioms counterexample
end Counterexample81
