import Bridge180

open SimpleGraph
open scoped BigOperators

namespace WOWII180

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def embed (n : Nat) : V := ⟨n % 81, Nat.mod_lt _ (by decide)⟩

@[simp] theorem embed_val (v : V) : embed v.val = v := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt v.isLt

@[simp] theorem embed_inj_small {n : Nat} (h : n < 81) : (embed n).val = n :=
  Nat.mod_eq_of_lt h

def edgeCode (e : Nat × Nat) : Sym2 V := s(embed e.1, embed e.2)

theorem validEndpoints : ∀ e ∈ Tree81.edges, e.1 < 81 ∧ e.2 < 81 := by
  rw [← Counterexample81.sameEdges.1]
  intro e he
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp he
  exact ⟨u.isLt,v.isLt⟩

theorem orderedEdges : ∀ e ∈ Tree81.edges, e.1 < e.2 := by
  rw [← Counterexample81.sameEdges.1]
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Witness81.simple.2.2 q hq

theorem edgeCodesNodup : (Tree81.edges.map edgeCode).Nodup := by
  have h : Tree81.edges.Nodup := by
    rw [← Counterexample81.sameEdges.1]
    apply Witness81.simple.2.1.map
    intro a b h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  apply h.map_on
  intro a ha b hb hab
  have ha' := validEndpoints a ha
  have hb' := validEndpoints b hb
  rcases Sym2.eq_iff.mp hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · apply Prod.ext
    · simpa [embed_inj_small ha'.1, embed_inj_small hb'.1] using congrArg Fin.val h1
    · simpa [embed_inj_small ha'.2, embed_inj_small hb'.2] using congrArg Fin.val h2
  · have x := congrArg Fin.val h1
    have y := congrArg Fin.val h2
    simp only [embed_inj_small ha'.1, embed_inj_small hb'.2] at x
    simp only [embed_inj_small ha'.2, embed_inj_small hb'.1] at y
    have ltA := orderedEdges a ha
    have ltB := orderedEdges b hb
    omega

theorem edgeCodesExact : (Tree81.edges.map edgeCode).toFinset = G.edgeFinset := by
  have hh : Tree81.edges = Witness81.edges.map (fun e => (e.1.val,e.2.val)) :=
    Counterexample81.sameEdges.1.symm
  rw [hh, List.map_map]
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [List.mem_toFinset, mem_edgeFinset, mem_edgeSet, List.mem_map, Function.comp_apply,
      edgeCode, embed_val, Sym2.eq_iff]
    change (∃ q ∈ Witness81.edges, q.1 = u ∧ q.2 = v ∨ q.1 = v ∧ q.2 = u) ↔
      ((u,v) ∈ Witness81.edges ∨ (v,u) ∈ Witness81.edges)
    constructor
    · rintro ⟨⟨a,b⟩, h, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact Or.inl h
      · exact Or.inr h
    · intro hh
      rcases hh with h₁ | h₂
      · exact ⟨(u,v),h₁,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨(v,u),h₂,Or.inr ⟨rfl,rfl⟩⟩

theorem sumN_eq_sum (l : List Nat) : Tree81.sumN l = l.sum := by
  cases l with
  | nil => rfl
  | cons a l =>
    unfold Tree81.sumN
    rw [List.sum_eq_foldl_nat]
    simp only [List.foldl_cons, Nat.zero_add]
    rfl

theorem sumIndicators {X : Type} (p : X → Prop) [DecidablePred p] (l : List X) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a <;> simp [ha, ih, Nat.add_comm]

def marked (H : SimpleGraph V) [DecidableRel H.Adj] (i : Nat) : Nat :=
  if H.degree (embed i) ≠ 1 then 1 else 0

def edgeMarked (K : SimpleGraph V) [DecidableRel K.Adj] (a b : Nat) : Nat :=
  if K.Adj (embed a) (embed b) then 1 else 0

theorem totalAsLength (H : SimpleGraph V) [DecidableRel H.Adj] (A : List Nat) :
    Tree81.tot (marked H) A = (A.filter (fun i => H.degree (embed i) ≠ 1)).length := by
  rw [Tree81.tot, sumN_eq_sum]
  exact sumIndicators _ _

theorem usedAsLength (K : SimpleGraph V) [DecidableRel K.Adj] (E : List (Nat × Nat)) :
    Tree81.used (edgeMarked K) E =
      (E.filter (fun e => K.Adj (embed e.1) (embed e.2))).length := by
  rw [Tree81.used, sumN_eq_sum]
  exact sumIndicators _ _

theorem vertexCount {p : V → Prop} [DecidablePred p] (A : List Nat) (hA : A.Nodup)
    (hA' : ∀ i ∈ A, i < 81) :
    (A.filter fun i => p (embed i)).length =
      (((A.map embed).toFinset).filter p).card := by
  have he : (A.map embed).Nodup := by
    apply hA.map_on
    intro x hx y hy h
    simpa [embed_inj_small (hA' x hx), embed_inj_small (hA' y hy)] using congrArg Fin.val h
  have hs : (((A.map embed).filter p).toFinset) = ((A.map embed).toFinset).filter p := by
    ext v
    simp
  rw [← hs, List.toFinset_card_of_nodup (he.filter _), List.filter_map, List.length_map]
  rfl

theorem embedRange : ((List.range 81).map embed).toFinset = (Finset.univ : Finset V) := by
  ext v
  exact ⟨fun _ => Finset.mem_univ _, fun _ =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, embed_val v⟩)⟩

theorem edgeCount (K : SimpleGraph V) [DecidableRel K.Adj] (hK : K ≤ G) :
    Tree81.used (edgeMarked K) Tree81.edges = K.edgeFinset.card := by
  rw [usedAsLength]
  let L := Tree81.edges.filter (fun e => K.Adj (embed e.1) (embed e.2))
  have hn : (L.map edgeCode).Nodup := by
    exact List.Nodup.sublist ((List.filter_sublist (l := Tree81.edges)).map _) edgeCodesNodup
  have he : (L.map edgeCode).toFinset = K.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have h := (List.mem_filter.mp hp).2
      simpa [edgeCode] using h
    · intro he
      have hGe : e ∈ G.edgeFinset := by
        simpa only [mem_edgeFinset] using edgeSet_mono hK (mem_edgeFinset.mp he)
      rw [← edgeCodesExact] at hGe
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hGe)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_filter.mpr
        ⟨hp, by simpa [edgeCode] using he⟩, rfl⟩)
  rw [← he, List.toFinset_card_of_nodup hn, List.length_map]

def restrict (H : SimpleGraph V) (p : V → Prop) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ p u ∧ p v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩

instance (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Prop) [DecidablePred p] :
    DecidableRel (restrict H p).Adj := fun u v => inferInstanceAs (Decidable (H.Adj u v ∧ p u ∧ p v))

theorem restrict_le (H : SimpleGraph V) (p : V → Prop) : restrict H p ≤ H :=
  fun _ _ h => h.1

theorem restrictCard (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Prop)
    [DecidablePred p] :
    (restrict H p).edgeFinset.card = (H.induce {v | p v}).edgeFinset.card := by
  classical
  let X := {v : V // p v}
  let e : (restrict H p).induce {v | p v} ≃g H.induce {v | p v} :=
    { toEquiv := Equiv.refl X
      map_rel_iff' := by
        intro a b
        change H.Adj a.val b.val ↔ H.Adj a.val b.val ∧ p a.val ∧ p b.val
        exact ⟨fun h => ⟨h, a.property, b.property⟩, And.left⟩ }
  rw [← card_edgeFinset_induce_of_support_subset (s := {v | p v}) (G := restrict H p)]
  · exact e.card_edgeFinset_eq
  · intro v hv
    obtain ⟨w, hw⟩ := ((restrict H p).mem_support).mp hv
    exact hw.2.1

theorem nearMem {u v : V} (h : G.Adj u v) :
    v.val ∈ Tree81.near u.val := by
  have hh : Tree81.edges = Witness81.edges.map (fun e => (e.1.val,e.2.val)) :=
    Counterexample81.sameEdges.1.symm
  unfold Tree81.near
  have aux (x y : V) (h : (x,y) ∈ Witness81.edges) :
      (x.val,y.val) ∈ Tree81.edges := by rw [hh]; exact List.mem_map.mpr ⟨(x,y),h,rfl⟩
  have hvu : u.val ≠ v.val := fun hEq => h.ne (Fin.ext hEq)
  rcases (show Witness81.Adj u v from h) with h₁ | h₂
  · exact List.mem_map.mpr ⟨(u.val,v.val),List.mem_filter.mpr ⟨aux u v h₁, by simp⟩, by simp⟩
  · exact List.mem_map.mpr ⟨(v.val,u.val),List.mem_filter.mpr ⟨aux v u h₂, by simp⟩, by simp [hvu]⟩

theorem edgeCodeFind {u v : V} (h : G.Adj u v) :
    ∃ e ∈ Tree81.edges, (embed e.1 = u ∧ embed e.2 = v) ∨
      (embed e.1 = v ∧ embed e.2 = u) := by
  have hs : s(u,v) ∈ G.edgeFinset := mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr h)
  rw [← edgeCodesExact] at hs
  obtain ⟨e, he, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact ⟨e, he, Sym2.eq_iff.mp hEq⟩

end WOWII180
