import Std

/-!
# Witnesses for the 81-vertex graph

The edge list below is the full list in g81.edges. The independent set
is column I of g81.csv. The BFS labels and parents are certificates. We
check the parent edges, prove paths exist by descent, and prove minimality
by induction on arbitrary walks, using the edge-wise distance bounds.

A clique partition and disjoint closed neighbourhoods give the matching
upper bounds. This establishes both terms on the right hand side.
This file does not address the two upper bounds on the left.
-/

namespace Witness81
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev V := Fin 81

def edges : List (V × V) :=
  [(0,1), (1,2), (1,4), (1,12), (1,22), (1,33), (1,40), (1,50),
   (1,61), (2,12), (2,40), (3,4), (3,5), (3,6), (3,7), (3,8),
   (3,68), (5,6), (5,7), (5,8), (6,7), (6,8), (6,9), (7,8),
   (7,10), (8,11), (9,14), (9,17), (10,42), (10,45), (11,15), (11,16),
   (11,43), (11,44), (12,13), (12,40), (13,21), (13,32), (14,15), (14,25),
   (14,26), (15,16), (15,27), (15,28), (16,17), (16,36), (16,37), (17,38),
   (17,39), (18,22), (18,23), (18,24), (18,69), (19,23), (19,25), (19,27),
   (19,70), (20,21), (20,26), (20,28), (20,71), (21,24), (29,33), (29,34),
   (29,35), (29,72), (30,34), (30,36), (30,38), (30,73), (31,32), (31,37),
   (31,39), (31,74), (32,35), (40,41), (41,49), (41,60), (42,43), (42,53),
   (42,54), (43,44), (43,55), (43,56), (44,45), (44,64), (44,65), (45,66),
   (45,67), (46,50), (46,51), (46,52), (46,75), (47,51), (47,53), (47,55),
   (47,76), (48,49), (48,54), (48,56), (48,77), (49,52), (57,61), (57,62),
   (57,63), (57,78), (58,62), (58,64), (58,66), (58,79), (59,60), (59,65),
   (59,67), (59,80), (60,63)]

def Adj (u v : V) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges
instance (u v : V) : Decidable (Adj u v) := by unfold Adj; infer_instance

theorem symmetric {u v : V} (h : Adj u v) : Adj v u := Or.symm h

theorem simple : edges.length = 115 ∧ edges.Nodup ∧
    ∀ e ∈ edges, e.1 < e.2 := by decide +kernel

theorem loopless (v : V) : ¬ Adj v v := by
  intro h
  have hv := simple.2.2 (v,v) (h.elim id id)
  exact (Nat.lt_irrefl v.val) hv

def witness : List V :=
  [0, 2, 4, 5, 9, 10, 11, 13, 22, 23, 24, 25, 26, 27, 28,
   33, 34, 35, 36, 37, 38, 39, 41, 50, 51, 52, 53, 54, 55, 56,
   61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
   76, 77, 78, 79, 80]

def Independent (s : List V) : Prop :=
  s.Nodup ∧ ∀ u v : V, Adj u v → u ∈ s → v ∉ s

theorem independent_fifty : Independent witness ∧ witness.length = 50 := by
  have h : ∀ e ∈ edges, e.1 ∈ witness → e.2 ∉ witness := by decide +kernel
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  intro u v huv hu hv
  rcases huv with he | he
  · exact h (u,v) he hu hv
  · exact h (v,u) he hv hu

def level (v : V) : Nat :=
  ([0, 1, 2, 3, 2, 4, 4, 4, 4, 5, 5, 5, 2, 3, 6,
   6, 6, 6, 3, 5, 5, 4, 2, 4, 4, 6, 6, 6, 6, 3,
   5, 5, 4, 2, 4, 4, 6, 6, 6, 6, 2, 3, 6, 6, 6,
   6, 3, 5, 5, 4, 2, 4, 4, 6, 6, 6, 6, 3, 5, 5,
   4, 2, 4, 4, 6, 6, 6, 6, 4, 4, 6, 6, 4, 6, 6,
   4, 6, 6, 4, 6, 6] : List Nat).getD v.val 0

def parent (v : V) : V :=
  ([0, 0, 1, 4, 1, 3, 3, 3, 3, 6, 7, 8, 1, 12, 9,
   11, 11, 9, 22, 23, 21, 13, 1, 18, 18, 19, 20, 19, 20, 33,
   34, 32, 13, 1, 29, 29, 30, 31, 30, 31, 1, 40, 10, 11, 11,
   10, 50, 51, 49, 41, 1, 46, 46, 47, 48, 47, 48, 61, 62, 60,
   41, 1, 57, 57, 58, 59, 58, 59, 3, 18, 19, 20, 29, 30, 31,
   46, 47, 48, 57, 58, 59] : List V).getD v.val 0

inductive Walk (r : V) : V → Nat → Prop where
  | start : Walk r r 0
  | step {u v : V} {n : Nat} : Walk r u n → Adj u v → Walk r v (n+1)

def Shortest (r : V) (dist : V → Nat) : Prop :=
  ∀ v : V, Walk r v (dist v) ∧ ∀ n, Walk r v n → dist v ≤ n

theorem predecessor : ∀ v : V, v ≠ 0 →
    Adj (parent v) v ∧ level v = level (parent v) + 1 := by decide +kernel

theorem step_bound (u v : V) (huv : Adj u v) : level v ≤ level u + 1 := by
  have h : ∀ e ∈ edges, level e.2 ≤ level e.1 + 1 ∧ level e.1 ≤ level e.2 + 1 := by
    decide +kernel
  rcases huv with he | he
  · exact (h (u,v) he).1
  · exact (h (v,u) he).2

theorem reach (v : V) : Walk 0 v (level v) := by
  by_cases hv : v = 0
  · subst v
    exact Walk.start
  · have hp := predecessor v hv
    rw [hp.2]
    exact Walk.step (reach (parent v)) hp.1
termination_by level v
decreasing_by omega

theorem shortest : Shortest 0 level := by
  intro v
  refine ⟨reach v, ?_⟩
  intro n path
  induction path with
  | start => exact Nat.le_refl 0
  | step _ he ih => exact Nat.le_trans (step_bound _ _ he) (Nat.succ_le_succ ih)

def evenCount (d : V → Nat) : Nat :=
  ((List.finRange 81).filter (fun v => d v % 2 == 0)).length

theorem even_sixty_two : Shortest 0 level ∧ evenCount level = 62 :=
  ⟨shortest, by decide +kernel⟩

theorem rhs_at_least (alpha M : Nat)
    (ha : ∀ s, Independent s → s.length ≤ alpha)
    (hm : ∀ r d, Shortest r d → evenCount d ≤ M) :
    113 ≤ 1 + alpha + M := by
  have hl := ha witness independent_fifty.1
  have hr := hm 0 level even_sixty_two.1
  rw [independent_fifty.2] at hl
  rw [even_sixty_two.2] at hr
  omega

#print axioms simple
#print axioms loopless
#print axioms independent_fifty
#print axioms even_sixty_two
#print axioms rhs_at_least

/-- A clique partition keyed by the representative in the displayed set.
A private leaf shares its key with its forced terminal. The two remaining
cliques near the root use keys 2 and 5. Each x or w is paired with an
adjacent pin. Any vertex not yet accounted for is its own singleton. -/
def key (v : V) : V :=
  ([0, 0, 2, 68, 4, 5, 5, 5, 5, 9, 10, 11, 2, 13, 25,
   27, 36, 38, 69, 70, 71, 24, 22, 23, 24, 25, 26, 27, 28, 72,
   73, 74, 35, 33, 34, 35, 36, 37, 38, 39, 2, 41, 53, 55, 64,
   66, 75, 76, 77, 52, 50, 51, 52, 53, 54, 55, 56, 78, 79, 80,
   63, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80] : List V).getD v.val 0

theorem key_mem : ∀ v, key v ∈ witness := by decide +kernel

theorem same_clique : ∀ u v, key u = key v → u ≠ v → Adj u v := by decide +kernel

theorem distinct_keys (s : List V) (h : Independent s) :
    (s.map key).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons v s ih =>
    have hv := List.nodup_cons.mp h.1
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp hm
      have ne : w ≠ v := by
        intro he
        subst w
        exact hv.1 hw
      exact h.2 w v (same_clique w v eq ne) (List.mem_cons_of_mem _ hw) (List.mem_cons_self)
    · apply ih
      refine ⟨hv.2, ?_⟩
      intro i j e hi hj
      exact h.2 i j e (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj)

theorem maximum_independent :
    (Independent witness ∧ witness.length = 50) ∧
    ∀ s, Independent s → s.length ≤ 50 := by
  refine ⟨independent_fifty, ?_⟩
  intro s hs
  have sub : s.map key ⊆ witness := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact key_mem x
  have bound := (distinct_keys s hs).length_le_of_subset sub
  rw [List.length_map, independent_fifty.2] at bound
  exact bound

#print axioms maximum_independent

/-- Nineteen vertices with disjoint closed neighbourhoods. -/
def centres : List V := [0, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 9, 10, 11, 13, 41]
def owner (v : V) : V :=
  ([0, 0, 2, 68, 4, 5, 9, 10, 11, 9, 10, 11, 13, 13, 9,
   11, 11, 9, 69, 70, 71, 13, 22, 23, 24, 25, 26, 27, 28, 72,
   73, 74, 13, 33, 34, 35, 36, 37, 38, 39, 41, 41, 10, 11, 11,
   10, 75, 76, 77, 41, 50, 51, 52, 53, 54, 55, 56, 78, 79, 80,
   41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80] : List V).getD v.val 0

theorem centre_size : centres.Nodup ∧ centres.length = 19 := by decide +kernel

theorem owns {i j : V} (h : i ∈ centres) (e : i = j ∨ Adj i j) : owner j = i := by
  have hself : ∀ c ∈ centres, owner c = c := by decide +kernel
  have hedge : ∀ p ∈ edges,
      (p.1 ∈ centres → owner p.2 = p.1) ∧ (p.2 ∈ centres → owner p.1 = p.2) := by
    decide +kernel
  rcases e with rfl | he | he
  · exact hself _ h
  · exact (hedge (i,j) he).1 h
  · exact (hedge (j,i) he).2 h

theorem even_has_odd {r : V} {d : V → Nat} (h : Shortest r d) (i : V) :
    ∃ j : V, (i = j ∨ Adj i j) ∧ d j % 2 = 1 := by
  have le {x y : V} (e : Adj x y) : d y ≤ d x + 1 :=
    (h y).2 _ (Walk.step (h x).1 e)
  by_cases ho : d i % 2 = 1
  · exact ⟨i, Or.inl rfl, ho⟩
  have hi := (h i).1
  generalize hd : d i = n at hi
  cases hi with
  | start =>
    have hn : ∀ v : V, Adj v (if v = 0 then 1 else parent v) := by
      intro v
      by_cases hv : v = 0
      · subst v
        exact (by decide +kernel : Adj 0 1)
      · simpa [hv] using symmetric (predecessor v hv).1
    let j : V := if r = 0 then 1 else parent r
    have e : Adj r j := hn r
    have ub := le e
    have nz : d j ≠ 0 := by
      intro hz
      have hj := (h j).1
      rw [hz] at hj
      have eq : ∀ x : V, Walk r x 0 → x = r := by
        intro x path
        cases path
        rfl
      exact loopless r ((eq j hj) ▸ e)
    exact ⟨j, Or.inr e, by omega⟩
  | @step x y m path e =>
    have h1 := (h x).2 _ path
    have h2 := le e
    exact ⟨x, Or.inr (symmetric e), by omega⟩

theorem count_split (d : V → Nat) (l : List V) :
    (l.filter (fun v => d v % 2 == 0)).length +
      (l.filter (fun v => d v % 2 == 1)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases he : d i % 2 = 0
    · simp [he]
      omega
    · have ho : d i % 2 = 1 := by omega
      simp [ho]
      omega

theorem maximum_even :
    (Shortest 0 level ∧ evenCount level = 62) ∧
    ∀ (r : V) (d : V → Nat), Shortest r d → evenCount d ≤ 62 := by
  refine ⟨even_sixty_two, ?_⟩
  intro r d h
  let pick : V → V := fun i => Classical.choose (even_has_odd h i)
  have hp (i : V) : (i = pick i ∨ Adj i (pick i)) ∧ d (pick i) % 2 = 1 :=
    Classical.choose_spec (even_has_odd h i)
  have nodup : ∀ s : List V, s ⊆ centres → s.Nodup → (s.map pick).Nodup := by
    intro s
    induction s with
    | nil => exact fun _ _ => List.nodup_nil
    | cons x xs ih =>
      intro sub nd
      have hx := List.nodup_cons.mp nd
      have st : xs ⊆ centres := fun _ mem => sub (List.mem_cons_of_mem _ mem)
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih st hx.2⟩
      intro hm
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hm
      have ox := owns (sub List.mem_cons_self) (hp x).1
      have oy := owns (st hy) (hp y).1
      rw [eq,ox] at oy
      exact hx.1 (oy.symm ▸ hy)
  have incl : centres.map pick ⊆ (List.finRange 81).filter (fun v => d v % 2 == 1) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [(hp i).2]⟩
  have n := (nodup centres (fun _ a => a) centre_size.1).length_le_of_subset incl
  rw [List.length_map, centre_size.2] at n
  have m := count_split d (List.finRange 81)
  rw [List.length_finRange] at m
  unfold evenCount
  omega

#print axioms maximum_even
end Witness81

