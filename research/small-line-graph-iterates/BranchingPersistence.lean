import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.SetTheory.Cardinal.Finite

def gardenNextLine (X : Σ V : Type, SimpleGraph V) : Σ V : Type, SimpleGraph V :=
  ⟨X.2.edgeSet, X.2.lineGraph⟩

noncomputable def gardenOrder {V : Type} (T : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (gardenNextLine^[k] ⟨V, T⟩).1

def wishpool_target_prop : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (T : SimpleGraph V) (U : SimpleGraph W),
    T.IsTree → U.IsTree →
    (∀ k : ℕ, gardenOrder T k = gardenOrder U k) → Nonempty (T ≃g U)

open SimpleGraph

def HasTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

private def edgeOfAdj {V : Type} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) : G.edgeSet := ⟨s(a, b), h⟩

private theorem edgeOfAdj_ne_at_center {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c) :
    edgeOfAdj hab ≠ edgeOfAdj hac := by
  intro h
  have h' := congrArg Subtype.val h
  change s(a, b) = s(a, c) at h'
  rcases (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (a, c))).mp h' with h' | h'
  · exact hne (congrArg Prod.snd h')
  · exact hac.ne (congrArg Prod.fst h')

private theorem line_adj_at_center {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c) :
    G.lineGraph.Adj (edgeOfAdj hab) (edgeOfAdj hac) := by
  apply lineGraph_adj_iff_exists.mpr
  refine ⟨edgeOfAdj_ne_at_center hab hac hne, a, ?_, ?_⟩ <;>
    simp [edgeOfAdj]

theorem triangle_of_three_neighbors {V : Type} {G : SimpleGraph V} {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : HasTriangle G.lineGraph := by
  exact ⟨edgeOfAdj ha, edgeOfAdj hb, edgeOfAdj hc,
    line_adj_at_center ha hb hab, line_adj_at_center hb hc hbc, line_adj_at_center hc ha hca⟩

private theorem edgeOfAdj_reverse {V : Type} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) : edgeOfAdj h.symm = edgeOfAdj h := by
  apply Subtype.ext
  exact Sym2.eq_swap

theorem triangle_lineGraph {V : Type} {G : SimpleGraph V} :
    HasTriangle G → HasTriangle G.lineGraph := by
  rintro ⟨a, b, c, hab, hbc, hca⟩
  refine ⟨edgeOfAdj hab, edgeOfAdj hbc, edgeOfAdj hca, ?_, ?_, ?_⟩
  · rw [← edgeOfAdj_reverse hab]
    exact line_adj_at_center hab.symm hbc hca.ne.symm
  · rw [← edgeOfAdj_reverse hbc]
    exact line_adj_at_center hbc.symm hca hab.ne.symm
  · rw [← edgeOfAdj_reverse hca]
    exact line_adj_at_center hca.symm hab hbc.ne.symm

theorem triangle_all_iterates (X : Σ V : Type, SimpleGraph V)
    (h : HasTriangle X.2) (n : ℕ) : HasTriangle ((gardenNextLine^[n]) X).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact triangle_lineGraph ih

private theorem triangle_card {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasTriangle G) : 3 ≤ Nat.card V := by
  rcases h with ⟨a, b, c, hab, hbc, hca⟩
  let f : Fin 3 → V := fun i => if i = 0 then a else if i = 1 then b else c
  have hf : Function.Injective f := by
    intro i j hij
    have hab' := hab.ne
    have hbc' := hbc.ne
    have hca' := hca.ne
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> grind
  simpa using Nat.card_le_card_of_injective f hf

private theorem finite_iterates (X : Σ V : Type, SimpleGraph V) [Finite X.1] (n : ℕ) :
    Finite ((gardenNextLine^[n]) X).1 := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using (inferInstance : Finite X.1)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let : Finite ((gardenNextLine^[n]) X).1 := ih
    exact inferInstanceAs (Finite ((gardenNextLine^[n]) X).2.edgeSet)

theorem branching_lower_bound {V : Type} [Finite V] (G : SimpleGraph V)
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (n : ℕ) :
    3 ≤ gardenOrder G (n + 1) := by
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  let : Finite ((gardenNextLine^[n + 1]) X).1 := finite_iterates X (n+1)
  unfold gardenOrder
  apply triangle_card
  let hp (Y : Σ V : Type, SimpleGraph V) : Prop := HasTriangle Y.2
  change hp ((gardenNextLine^[n + 1]) X)
  rw [Function.iterate_succ_apply]
  exact triangle_all_iterates (gardenNextLine X)
    (triangle_of_three_neighbors ha hb hc hab hbc hca) n

#print axioms branching_lower_bound

/-- In a finite tree, excluding every triple of distinct neighbors forces a
spanning path, and its length is determined by the vertex cardinality. -/
theorem tree_iso_path_of_no_fan {V : Type} [Finite V] (G : SimpleGraph V)
    (ht : G.IsTree)
    (noFan : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → c ≠ a → False) :
    ∃ n : ℕ, n + 1 = Nat.card V ∧ Nonempty (pathGraph (n+1) ≃g G) := by
  classical
  have : Nonempty V := ht.connected.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have closed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    by_contra hy
    obtain ⟨i, hi, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    subst x
    by_cases hi0 : i = 0
    · subst i
      rw [Walk.getVert_zero] at hxy
      have hlong := hmax y v (p.cons hxy.symm) (hp.cons hy)
      simp at hlong
    by_cases hiend : i = p.length
    · subst i
      rw [Walk.getVert_length] at hxy
      have hlong := hmax u y (p.concat hxy) (hp.concat hy hxy)
      simp at hlong
    have hprev : i - 1 + 1 = i := by omega
    have hpa := p.adj_getVert_succ (i := i-1) (by omega)
    rw [hprev] at hpa
    have hpb := p.adj_getVert_succ (i := i) (by omega)
    have hab : p.getVert (i-1) ≠ p.getVert (i+1) := by
      intro he
      have := hp.getVert_injOn (show i-1 ∈ {m | m ≤ p.length} from by change i-1 ≤ p.length; omega)
        (show i+1 ∈ {m | m ≤ p.length} from by change i+1 ≤ p.length; omega) he
      omega
    have hyb : p.getVert (i+1) ≠ y := by
      intro he
      exact hy (he ▸ p.getVert_mem_support (i+1))
    have hya : y ≠ p.getVert (i-1) := by
      intro he
      exact hy (he.symm ▸ p.getVert_mem_support (i-1))
    exact noFan _ _ _ _ hpa.symm hpb hxy hab hyb hya
  have walkClosed {a b : V} (q : G.Walk a b) : b ∈ p.support → a ∈ p.support := by
    induction q with
    | nil => exact id
    | cons h q ih =>
      intro hb
      exact closed _ (ih hb) _ h.symm
  have hs : p.toSubgraph.IsSpanning := by
    intro w
    obtain ⟨q⟩ := ht.connected.preconnected w u
    exact p.mem_verts_toSubgraph.mpr <| walkClosed q (by simp)
  let eqv := p.toSubgraph.spanningCoeEquivCoeOfSpanning hs
  have hc : p.toSubgraph.spanningCoe.Connected :=
    eqv.connected_iff.mpr p.toSubgraph_connected
  have hg : p.toSubgraph.spanningCoe = G := by
    apply le_antisymm p.toSubgraph.spanningCoe_le
    exact (isTree_iff_minimal_connected.mp ht).le_of_le hc p.toSubgraph.spanningCoe_le
  have hi : Nonempty (pathGraph (p.length+1) ≃g G) := by
    let e := hp.pathGraphIsoToSubgraph.trans eqv.symm
    rw [hg] at e
    exact ⟨e⟩
  refine ⟨p.length, ?_, hi⟩
  obtain ⟨e⟩ := hi
  simpa using Nat.card_congr e.toEquiv

/-- Any positive iterate of order at most two rules out a branch in a tree. -/
theorem tree_path_of_small_iterate {V : Type} [Finite V]
    (G : SimpleGraph V) (ht : G.IsTree) (k : ℕ)
    (hk : gardenOrder G (k+1) < 3) :
    ∃ n : ℕ, n + 1 = Nat.card V ∧ Nonempty (pathGraph (n+1) ≃g G) := by
  apply tree_iso_path_of_no_fan G ht
  intro v a b c ha hb hc hab hbc hca
  have h := branching_lower_bound G ha hb hc hab hbc hca k
  omega

theorem reconstruction_of_small_iterate {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (h0 : gardenOrder G 0 = gardenOrder H 0)
    (k : ℕ) (hkG : gardenOrder G (k+1) < 3)
    (hkH : gardenOrder H (k+1) < 3) :
    Nonempty (G ≃g H) := by
  obtain ⟨m, hm, ⟨eG⟩⟩ := tree_path_of_small_iterate G hG k hkG
  obtain ⟨n, hn, ⟨eH⟩⟩ := tree_path_of_small_iterate H hH k hkH
  change Nat.card V = Nat.card W at h0
  have he : m = n := by omega
  subst n
  exact ⟨eG.symm.trans eH⟩

#print axioms reconstruction_of_small_iterate

/-- A common sequence with a small positive iterate is sufficient for reconstruction. -/
theorem reconstruction_of_common_small_iterate {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ k : ℕ, gardenOrder G k = gardenOrder H k)
    (k : ℕ) (hk : gardenOrder G (k + 1) < 3) : Nonempty (G ≃g H) :=
  reconstruction_of_small_iterate G H hG hH (h 0) k hk (by rw [← h (k + 1)]; exact hk)

#print axioms reconstruction_of_common_small_iterate
