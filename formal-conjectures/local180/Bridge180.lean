import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic
import Counterexample

open SimpleGraph
open scoped BigOperators

namespace WOWII180

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev V := Witness81.V

def G : SimpleGraph V :=
  { Adj := Witness81.Adj
    symm := ⟨fun _ _ h => Witness81.symmetric h⟩
    loopless := ⟨Witness81.loopless⟩ }

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (Witness81.Adj u v))

private theorem walkToGraph {r v : V} {n : Nat} (h : Witness81.Walk r v n) :
    ∃ p : G.Walk r v, p.length = n := by
  induction h with
  | start => exact ⟨.nil, rfl⟩
  | step _ hEdge ih =>
    obtain ⟨p, hp⟩ := ih
    have e : G.Adj _ _ := hEdge
    exact ⟨p.concat e, by rw [SimpleGraph.Walk.length_concat, hp]⟩

private theorem walkFromGraph {r v : V} (p : G.Walk r v) :
    Witness81.Walk r v p.length := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => exact .start
  | Hconcat p h ih => simpa using Witness81.Walk.step ih (show Witness81.Adj _ _ from h)

theorem connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨0, fun v => (walkToGraph (Witness81.reach v)).elim fun p _ => ⟨p⟩⟩

theorem rootDist (v : V) : G.dist 0 v = Witness81.level v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := walkToGraph (Witness81.reach v)
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist 0 v
    rw [← hp]
    exact (Witness81.shortest v).2 _ (walkFromGraph p)

theorem rootDistEven : G.distEven 0 = 62 := by
  unfold distEven
  simp_rw [rootDist, Nat.even_iff]
  let s : Finset V := Finset.univ.filter (fun v => Witness81.level v % 2 = 0)
  have hs : s.card = 62 := by decide +kernel
  exact hs

theorem indepLower : 50 ≤ G.indepNum := by
  let s := Witness81.witness.toFinset
  have hc : s.card = 50 := by decide +kernel
  have hi : G.IsIndepSet ↑s := by
    intro u hu v hv _
    exact fun h => Witness81.independent_fifty.1.2 u v h
      (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv)
  simpa [hc] using hi.card_le_indepNum (t := s)

theorem rhsLower :
    113 ≤ (1 + (G.indepNum : ℝ) +
      (Finset.univ.image (distEven G)).max' (by simp) : ℝ) := by
  have hm : 62 ≤ (Finset.univ.image (distEven G)).max' (by simp) := by
    rw [← rootDistEven]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : V)))
  have hi : (50 : ℝ) ≤ G.indepNum := by exact_mod_cast indepLower
  have hm' : (62 : ℝ) ≤ ((Finset.univ.image (distEven G)).max' (by simp) : ℝ) := by
    exact_mod_cast hm
  linarith

private theorem natEdges (a b : Nat) (he : (a,b) ∈ Bipartite81.edges) :
    ∃ u v : V, u.val = a ∧ v.val = b ∧ G.Adj u v := by
  rw [← Counterexample81.sameEdges.2, ← Counterexample81.sameEdges.1] at he
  obtain ⟨⟨u,v⟩, hu, hpair⟩ := List.mem_map.mp he
  exact ⟨u,v, congrArg Prod.fst hpair, congrArg Prod.snd hpair, Or.inl hu⟩

private def paint (s : Finset V) (c : V → Fin 2) : Bipartite81.Painting := fun i =>
  if hi : i < 81 then
    if ⟨i, hi⟩ ∈ s then ⟨(c ⟨i, hi⟩).val + 1, by omega⟩ else 0
  else 0

private theorem paint_at (s : Finset V) (c : V → Fin 2) (v : V) :
    (paint s c v.val).val = if v ∈ s then (c v).val + 1 else 0 := by
  simp [paint, v.isLt]
  split <;> rfl

private theorem paint_hit (s : Finset V) (c : V → Fin 2) (v : V) :
    Bipartite81.hit (paint s c v.val) = if v ∈ s then 1 else 0 := by
  unfold Bipartite81.hit
  have h := paint_at s c v
  by_cases hv : v ∈ s
  · have nz : paint s c v.val ≠ 0 := by
      intro he
      have h' := congrArg Fin.val he
      simp [hv] at h
      omega
    simp [hv, nz]
  · have hz : paint s c v.val = 0 := by
      apply Fin.ext
      simpa [hv] using h
    simp [hv, hz]

private theorem paint_valid (s : Finset V) (c : V → Fin 2)
    (hc : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :
    Bipartite81.Valid (paint s c) := by
  intro a b he
  obtain ⟨u,v,rfl,rfl,huv⟩ := natEdges a b he
  have hu := paint_at s c u
  have hv := paint_at s c v
  unfold Bipartite81.ok
  by_cases hU : u ∈ s
  · right
    intro hEq
    have he' := congrArg Fin.val hEq
    by_cases hV : v ∈ s
    · apply hc u hU v hV huv
      apply Fin.ext
      simp [hU] at hu
      simp [hV] at hv
      omega
    · simp [hU] at hu
      simp [hV] at hv
      omega
  · left
    apply Fin.ext
    simpa [hU] using hu

private theorem selected_sum (f : Bipartite81.Painting) :
    Bipartite81.selected f = ∑ v : V, Bipartite81.hit (f v.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => Bipartite81.hit (f n))]
  unfold Bipartite81.selected
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem bipartiteUpper : b G ≤ 68 := by
  unfold b
  suffices h : largestInducedBipartiteSubgraphSize G ≤ 68 by exact_mod_cast h
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le
  · exact ⟨0, ∅, (induce_isBipartite_iff_exists_coloring G ∅).mpr ⟨fun _ => 0, by simp⟩,
      rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs
    have h := Bipartite81.bipartiteBound _ (paint_valid s c hc)
    rw [selected_sum] at h
    simp_rw [paint_hit] at h
    simpa using h

#print axioms connected
#print axioms rootDistEven
#print axioms rhsLower
#print axioms bipartiteUpper

end WOWII180
