import Counting180

open SimpleGraph
open scoped BigOperators

namespace WOWII180

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem crosses {X : Type} {H : SimpleGraph X} {u v : X} (p : H.Walk u v)
    (A : Set X) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a ∈ A, ∃ b ∉ A, H.Adj a b := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v huw p ih =>
    by_cases hw : w ∈ A
    · exact ih hw hv
    · exact ⟨u, hu, w, hw, huw⟩

private theorem oneLeafNeighbor (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.Connected) {u v : V} (huv : H.Adj u v) (hu : H.degree u = 1) :
    H.degree v ≠ 1 := by
  classical
  intro hv
  have uniqueU : ∀ {x y : V}, H.Adj u x → H.Adj u y → x = y := fun {_ _} hx hy => (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu).unique hx hy
  have uniqueV : ∀ {x y : V}, H.Adj v x → H.Adj v y → x = y := fun {_ _} hx hy => (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv).unique hx hy
  let A : Set V := {u, v}
  have hw : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_cases h0u : (0 : V) = u
    · by_cases h1v : (1 : V) = v
      · exact ⟨2, by simp [← h0u],
          by simp [← h1v]⟩
      · exact ⟨1, by simp [← h0u], h1v⟩
    · by_cases h0v : (0 : V) = v
      · by_cases h1u : (1 : V) = u
        · exact ⟨2, by simp [← h1u],
            by simp [← h0v]⟩
        · exact ⟨1, h1u, by simp [← h0v]⟩
      · exact ⟨0, h0u, h0v⟩
  obtain ⟨w, hwu, hwv⟩ := hw
  obtain ⟨p⟩ := hH u w
  obtain ⟨a, ha, b, hb, hab⟩ := crosses p A (by simp [A]) (by simp [A, hwu, hwv])
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl
  · exact hb (Or.inr (uniqueU hab huv))
  · exact hb (Or.inl (uniqueV hab huv.symm))

private theorem internalDominates (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.Connected) (u : V) :
    H.degree u ≠ 1 ∨ ∃ v, H.Adj u v ∧ H.degree v ≠ 1 := by
  by_cases hu : H.degree u = 1
  · obtain ⟨v, huv, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
    exact Or.inr ⟨v, huv, oneLeafNeighbor H hH huv hu⟩
  · exact Or.inl hu

private theorem internalTree (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.IsTree) :
    (H.induce {v | H.degree v ≠ 1}).IsTree := by
  classical
  have hNonempty : Nonempty {v : V // H.degree v ≠ 1} := by
    rcases internalDominates H hH.connected 0 with h | ⟨v, _, h⟩
    · exact ⟨⟨0,h⟩⟩
    · exact ⟨⟨v,h⟩⟩
  refine ⟨@SimpleGraph.Connected.mk _ _ (hH.connected.preconnected.induce_of_degree_eq_one ?_)
    hNonempty, hH.isAcyclic.induce _⟩
  intro v hv
  have hv' : H.degree v = 1 := by simpa using hv
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv'
  exact fun x hx y hy => (huniq x hx).trans (huniq y hy).symm

private theorem forestRank {X : Type} [Fintype X] {H : SimpleGraph X} [Fintype H.edgeSet]
    (hH : H.IsAcyclic) (h : Nonempty X) :
    H.edgeFinset.card + 1 ≤ Fintype.card X := by
  classical
  obtain ⟨T, hHT, _, hT⟩ :=
    (connected_top : (⊤ : SimpleGraph X).Connected).exists_isTree_le_of_le_of_isAcyclic
      (H := H) le_top hH
  rw [← hT.card_edgeFinset, Nat.add_le_add_iff_right]
  exact Finset.card_mono (fun e he => mem_edgeFinset.mpr (edgeSet_mono hHT (mem_edgeFinset.mp he)))

private theorem verticesRangeCard (H : SimpleGraph V) [DecidableRel H.Adj] :
    Tree81.tot (marked H) (List.range 81) =
      Fintype.card {v : V // H.degree v ≠ 1} := by
  rw [totalAsLength, vertexCount (p := fun v => H.degree v ≠ 1) _ List.nodup_range
    (fun i hi => List.mem_range.mp hi), embedRange]
  exact (Fintype.card_ofFinset _ (fun v => by change _ ↔ H.degree v ≠ 1; simp)).symm

private theorem edgeRestrictWithin (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : K ≤ G) (A : List Nat) (_hA : ∀ n ∈ A, n < 81) :
    Tree81.used (edgeMarked K) (Tree81.within A) =
      (restrict K (fun v => v.val ∈ A)).edgeFinset.card := by
  let K' := restrict K (fun v => v.val ∈ A)
  rw [← edgeCount K' ((restrict_le K _).trans hK), usedAsLength, usedAsLength]
  unfold Tree81.within
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e he
  have hh := validEndpoints e he
  have hAdj : K'.Adj (embed e.1) (embed e.2) ↔
      K.Adj (embed e.1) (embed e.2) ∧ e.1 ∈ A ∧ e.2 ∈ A := by
    change (_ ∧ (embed e.1).val ∈ A ∧ (embed e.2).val ∈ A) ↔ _
    rw [embed_inj_small hh.1, embed_inj_small hh.2]
  simp only [List.contains_eq_mem]
  by_cases h : K.Adj (embed e.1) (embed e.2) <;>
    by_cases h₁ : e.1 ∈ A <;> by_cases h₂ : e.2 ∈ A <;>
    simp [hAdj, h, h₁, h₂]

private theorem countPos {X : Type} {p : X → Bool} {L : List X} {x : X}
    (hx : x ∈ L) (hp : p x = true) : 1 ≤ (L.filter p).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hp⟩)

private theorem inducedLeafBound (H : SimpleGraph V) [DecidableRel H.Adj]
    (hHG : H ≤ G) (hH : H.IsTree) :
    37 ≤ Fintype.card {v : V // H.degree v ≠ 1} := by
  classical
  let K := restrict H (fun v => H.degree v ≠ 1)
  have hKG : K ≤ G := (restrict_le H _).trans hHG
  let s := marked H
  let t := edgeMarked K
  have hI := internalTree H hH
  have hv : Tree81.Valid s t := by
    constructor
    · intro i _
      show (if H.degree (embed i) ≠ 1 then 1 else 0) ≤ 1
      split <;> omega
    · intro a b _
      change (if K.Adj (embed a) (embed b) then 1 else 0) ≤ s a ∧
        (if K.Adj (embed a) (embed b) then 1 else 0) ≤ s b
      by_cases h : K.Adj (embed a) (embed b)
      · have h' : H.Adj (embed a) (embed b) ∧
            H.degree (embed a) ≠ 1 ∧ H.degree (embed b) ≠ 1 := h
        simp [h, s, marked, h'.2.1, h'.2.2]
      · simp [h]
    · intro i hi
      rcases internalDominates H hH.connected (embed i) with hu | ⟨v,hav,hv⟩
      · have : s i = 1 := by simp [s, marked, hu]
        omega
      · have hm := nearMem (hHG hav)
        rw [embed_inj_small hi] at hm
        have hn : 1 ≤ Tree81.tot s (Tree81.near i) := by
          rw [show s = marked H from rfl, totalAsLength]
          apply countPos hm
          exact decide_eq_true (by rw [embed_val]; exact hv)
        omega
    · rw [show t = edgeMarked K from rfl, edgeCount K hKG,
        restrictCard H (fun v => H.degree v ≠ 1),
        show s = marked H from rfl, verticesRangeCard]
      exact hI.card_edgeFinset
    · intro A i j hi hj hj' hA'
      by_cases hui : H.degree (embed i) ≠ 1
      · by_cases huj : H.degree (embed j) ≠ 1
        · let S : Set {v : V // H.degree v ≠ 1} := {x | x.val.val ∈ A}
          obtain ⟨p⟩ := hI.connected ⟨embed i, hui⟩ ⟨embed j, huj⟩
          have hi' : (⟨embed i, hui⟩ : {v : V // H.degree v ≠ 1}) ∈ S := by
            have hi0 : i < 81 := by
              -- The list bound is supplied by Valid.cuts.
              exact of_decide_eq_true (List.all_eq_true.mp hA' i hi)
            simpa [S, embed_inj_small hi0] using hi
          have hj'' : (⟨embed j, huj⟩ : {v : V // H.degree v ≠ 1}) ∉ S := by
            simpa [S, embed_inj_small hj'] using hj
          obtain ⟨a, ha, b, hb, hab⟩ := crosses p S hi' hj''
          obtain ⟨e, he, he'⟩ := edgeCodeFind (hHG hab)
          have hKe : K.Adj (embed e.1) (embed e.2) := by
            rcases he' with ⟨h1,h2⟩ | ⟨h1,h2⟩
            · rw [h1,h2]; exact ⟨hab,a.property,b.property⟩
            · rw [h1,h2]; exact ⟨hab.symm,b.property,a.property⟩
          have hbetween : e ∈ Tree81.between A := by
            unfold Tree81.between
            apply List.mem_filter.mpr
            refine ⟨he, ?_⟩
            have hh := validEndpoints e he
            change a.val.val ∈ A at ha
            change b.val.val ∉ A at hb
            rcases he' with ⟨h1,h2⟩ | ⟨h1,h2⟩
            · have x := congrArg Fin.val h1
              have y := congrArg Fin.val h2
              simp only [embed_inj_small hh.1] at x
              simp only [embed_inj_small hh.2] at y
              simp [x,y,List.contains_eq_mem,ha,hb]
            · have x := congrArg Fin.val h1
              have y := congrArg Fin.val h2
              simp only [embed_inj_small hh.1] at x
              simp only [embed_inj_small hh.2] at y
              simp [x,y,List.contains_eq_mem,ha,hb]
          have hpos : 1 ≤ Tree81.used t (Tree81.between A) := by
            rw [show t = edgeMarked K from rfl, usedAsLength]
            exact countPos hbetween (by simpa using hKe)
          simp [s, marked, hui, huj]
          omega
        · simp [s, marked, hui, huj]
      · by_cases huj : H.degree (embed j) ≠ 1 <;> simp [s, marked, hui, huj]
    · intro A i hAn hi hA'
      let Q := ((A.map embed).toFinset).filter (fun v => H.degree v ≠ 1)
      have hA : ∀ n ∈ A, n < 81 := fun n hn => of_decide_eq_true (List.all_eq_true.mp hA' n hn)
      have htot : Tree81.tot s A = Q.card := by
        rw [show s = marked H from rfl, totalAsLength]
        exact vertexCount (p := fun v => H.degree v ≠ 1) _ hAn hA
      -- Restrict the original tree to exactly the vertices selected in A.
      have hEdges : Tree81.used t (Tree81.within A) = (H.induce {v : V | v ∈ Q}).edgeFinset.card := by
        rw [show t = edgeMarked K from rfl, edgeRestrictWithin K hKG A hA]
        have hQ : ∀ v : V, v ∈ Q ↔ H.degree v ≠ 1 ∧ v.val ∈ A := by
          intro v
          simp only [Q, Finset.mem_filter, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨⟨n,hn,he⟩,hd⟩
            have hh := congrArg Fin.val he
            rw [embed_inj_small (hA n hn)] at hh
            exact ⟨hd, hh ▸ hn⟩
          · rintro ⟨hd, hv⟩
            exact ⟨⟨v.val,hv,embed_val v⟩,hd⟩
        have hRestr : restrict K (fun v => v.val ∈ A) = restrict H (fun v => v ∈ Q) := by
          ext u v
          change (H.Adj u v ∧ H.degree u ≠ 1 ∧ H.degree v ≠ 1) ∧
            u.val ∈ A ∧ v.val ∈ A ↔ H.Adj u v ∧ u ∈ Q ∧ v ∈ Q
          rw [hQ, hQ]
          tauto
        have hCong := congrArg (fun J : SimpleGraph V => Nat.card J.edgeSet) hRestr
        have hr := restrictCard H (fun v => v ∈ Q)
        simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hr ⊢
        exact hCong.trans hr
      rw [hEdges, htot]
      by_cases hq : Q.Nonempty
      · have hN : Nonempty (Q : Set V) := ⟨⟨hq.choose, hq.choose_spec⟩⟩
        have hh := forestRank (hH.isAcyclic.induce (Q : Set V)) hN
        have hc : Fintype.card {v : V // v ∈ (Q : Set V)} = Q.card :=
          Fintype.card_ofFinset _ (fun _ => Iff.rfl)
        have hh₁ : (H.induce {v : V | v ∈ Q}).edgeFinset.card + 1 ≤ Q.card := by
          simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hh ⊢
          rw [← Nat.card_eq_fintype_card] at hc
          exact hc ▸ hh
        have hh' : s i ≤ 1 := by
          show (if H.degree (embed i) ≠ 1 then 1 else 0) ≤ 1
          split <;> omega
        omega
      · have hsi : s i = 0 := by
          have hmem : embed i ∈ (A.map embed).toFinset :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)
          by_contra hs
          have hm : H.degree (embed i) ≠ 1 := by
            by_contra hc
            exact hs (by simp [s,marked,hc])
          have : embed i ∈ Q := Finset.mem_filter.mpr ⟨hmem,hm⟩
          exact hq ⟨embed i, this⟩
        have hZero : (H.induce {v : V | v ∈ Q}).edgeFinset.card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e _
          induction e using Sym2.ind with
          | h a b =>
            exact hq ⟨a.val, a.property⟩
        rw [hZero,hsi]
        exact Nat.zero_le _
  have h := Tree81.treeBound hv
  simpa [s, verticesRangeCard] using h

theorem leafUpper : Ls G ≤ 44 := by
  classical
  unfold Ls
  dsimp only
  by_cases he : ({T : G.Subgraph | T.IsSpanning ∧ T.coe.IsTree} : Set G.Subgraph).Nonempty
  · apply csSup_le (he.image _)
    rintro _ ⟨T, ⟨hs,ht⟩, rfl⟩
    let H := T.spanningCoe
    have hHT : H.IsTree := (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.mpr ht
    have hn := inducedLeafBound H T.spanningCoe_le hHT
    let A : Finset V := Finset.univ.filter (fun v => H.degree v = 1)
    have hA : T.verts.toFinset.filter (fun v => T.degree v = 1) = A := by
      ext v
      simp [A, H, hs.verts_eq_univ]
    change ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ 44
    rw [hA]
    have hCard : A.card + Fintype.card {v : V // H.degree v ≠ 1} = 81 := by
      have hcomp : Fintype.card {v : V // H.degree v ≠ 1} =
          (Finset.univ.filter (fun v => H.degree v ≠ 1)).card :=
        Fintype.card_ofFinset _ (fun v => by change _ ↔ H.degree v ≠ 1; simp)
      rw [hcomp]
      simpa [A] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun v => H.degree v = 1))
    have h44 : A.card ≤ 44 := by omega
    exact_mod_cast h44
  · have hz : ({T : G.Subgraph | T.IsSpanning ∧ T.coe.IsTree} : Set G.Subgraph) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp he
    rw [hz, Set.image_empty, Real.sSup_empty]
    norm_num

/-- The exact inequality from GraphConjecture180 fails for G. -/
theorem refutes_original_statement :
    ¬ (let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
       1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G) := by
  dsimp only
  intro h
  have a := rhsLower
  have b := bipartiteUpper
  have c := leafUpper
  linarith

#print axioms leafUpper
#print axioms refutes_original_statement

end WOWII180
