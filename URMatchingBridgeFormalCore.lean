import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Uniquely restricted matchings and the full bridge bound

This file targets Lean 4.22.0 and mathlib tag `v4.22.0`.

STATUS: this is a kernel-checked formal core, not yet a proof of Theorem 1.
The companion module `URMatchingBridgeConcrete` now supplies the concrete
matching maps for equation (2), its root-deleted form, and equation (6).
The remaining obligations are the bridge-block tree/trunk construction and
the full rooted-branch induction over that decomposition.

The only intended external mathematical assumption is
`fhr_good_bridge_bound`, the theorem of Fürst--Henning--Rautenbach with
*good* bridges.  In particular, the bridge gluing lemma, the two-state
matching identities, and the lifting step must not be introduced as axioms.
-/

open scoped symmDiff

namespace URBridge

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Basic definitions -/

/-- The degree, expressed with `Set.ncard` to avoid decidability artifacts. -/
noncomputable def vertexDegree [Finite V] (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- A finite graph is subcubic when every degree is at most three. -/
def IsSubcubic [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ v, vertexDegree G v ≤ 3

/-- The exceptional graph in the statement. -/
def IsK33 (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))

/-- A graph isomorphism restricts to an equivalence of neighbor sets. -/
def neighborSetEquivOfIso
    {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    G.neighborSet v ≃ H.neighborSet (e v) where
  toFun w := ⟨e w, e.map_adj_iff.mpr w.property⟩
  invFun w :=
    ⟨e.symm w,
      by
        have hw : H.Adj (e v) w := w.property
        have hw' :
            H.Adj (e v) (e (e.symm w)) := by
          simpa using hw
        exact e.map_adj_iff.mp hw'⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv w := by
    apply Subtype.ext
    simp

/-- Vertex degree is invariant under graph isomorphism. -/
theorem vertexDegree_iso
    {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    vertexDegree H (e v) = vertexDegree G v := by
  unfold vertexDegree Set.ncard
  exact congrArg ENat.toNat
    (Set.encard_congr
      (neighborSetEquivOfIso e v).symm)

/-- Every vertex of `K₃,₃` has degree three. -/
theorem vertexDegree_completeBipartite_fin3
    (v : Fin 3 ⊕ Fin 3) :
    vertexDegree
      (completeBipartiteGraph (Fin 3) (Fin 3)) v = 3 := by
  cases v with
  | inl i =>
      have heq :
          (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet
              (Sum.inl i) =
            Set.range
              (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext z
        cases z <;> simp
      rw [vertexDegree, heq, ← Set.image_univ]
      rw [Set.ncard_image_of_injective]
      · simp
      · exact Sum.inr_injective
  | inr i =>
      have heq :
          (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet
              (Sum.inr i) =
            Set.range
              (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext z
        cases z <;> simp
      rw [vertexDegree, heq, ← Set.image_univ]
      rw [Set.ncard_image_of_injective]
      · simp
      · exact Sum.inl_injective

/-- A graph with a vertex of degree at most two cannot be `K₃,₃`. -/
theorem not_isK33_of_vertexDegree_le_two
    [Finite V] {G : SimpleGraph V} {v : V}
    (hv : vertexDegree G v ≤ 2) :
    ¬ IsK33 G := by
  rintro ⟨e⟩
  have hdegree :
      vertexDegree
          (completeBipartiteGraph (Fin 3) (Fin 3))
          (e v) =
        vertexDegree G v :=
    vertexDegree_iso e v
  have hk :
      vertexDegree
          (completeBipartiteGraph (Fin 3) (Fin 3))
          (e v) = 3 :=
    vertexDegree_completeBipartite_fin3 (e v)
  omega

/--
The definition used in the paper: a matching is uniquely restricted when
no other matching covers exactly the same vertices.
-/
def IsUniquelyRestricted {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧
    ∀ N : G.Subgraph, N.IsMatching → N.verts = M.verts → N = M

/-- A bundled uniquely restricted matching. -/
def URMatching (G : SimpleGraph V) :=
  {M : G.Subgraph // IsUniquelyRestricted M}

instance (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    Finite (URMatching G) := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : Fintype G.Subgraph := inferInstance
  letI : Finite G.Subgraph := Finite.of_fintype _
  unfold URMatching
  infer_instance

/-- The number of edges in a bundled matching. -/
noncomputable def URMatching.card {G : SimpleGraph V} [Finite V]
    (M : URMatching G) : ℕ :=
  M.1.edgeSet.ncard

private theorem bottom_isUR (G : SimpleGraph V) :
    IsUniquelyRestricted (⊥ : G.Subgraph) := by
  constructor
  · intro v hv
    simp at hv
  · intro N _ hverts
    ext v w
    · simpa using congrArg (fun s : Set V ↦ v ∈ s) hverts
    · constructor
      · intro hvw
        have hv : v ∈ N.verts := N.edge_vert hvw
        rw [hverts] at hv
        have hnot : v ∉ (⊥ : G.Subgraph).verts := by simp
        exact (hnot hv).elim
      · intro hbot
        have hnot : ¬ (⊥ : G.Subgraph).Adj v w := by simp
        exact (hnot hbot).elim

instance (G : SimpleGraph V) : Nonempty (URMatching G) :=
  ⟨⟨⊥, bottom_isUR G⟩⟩

/--
The uniquely restricted matching number.  It is a finite supremum, so this
definition also packages the existence of an optimizer.
-/
noncomputable def nuUR [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ := by
  classical
  letI : Fintype (URMatching G) := Fintype.ofFinite _
  exact (Finset.univ : Finset (URMatching G)).sup URMatching.card

theorem URMatching.card_le_nuUR [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : URMatching G) :
    M.card ≤ nuUR G := by
  classical
  letI : Fintype (URMatching G) := Fintype.ofFinite _
  exact Finset.le_sup (s := (Finset.univ : Finset (URMatching G)))
    (f := URMatching.card) (Finset.mem_univ M)

theorem exists_URMatching_card_eq_nuUR [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ M : URMatching G, M.card = nuUR G := by
  classical
  letI : Fintype (URMatching G) := Fintype.ofFinite _
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_mem_eq_sup
      (s := (Finset.univ : Finset (URMatching G)))
      (f := URMatching.card)
      (Finset.univ_nonempty :
        (Finset.univ : Finset (URMatching G)).Nonempty)
  exact ⟨M, by simpa [nuUR] using hM.symm⟩

/-! ## Root-avoiding uniquely restricted matchings -/

/--
A uniquely restricted matching which leaves the distinguished vertex
uncovered.  This is the quantity denoted by `c(R)` in the uploaded proof.
-/
def RootAvoidingURMatching (G : SimpleGraph V) (r : V) :=
  {M : URMatching G // r ∉ M.1.verts}

instance (G : SimpleGraph V) (r : V)
    [Fintype V] [DecidableEq V] :
    Finite (RootAvoidingURMatching G r) := by
  unfold RootAvoidingURMatching
  infer_instance

instance (G : SimpleGraph V) (r : V) :
    Nonempty (RootAvoidingURMatching G r) :=
  ⟨⟨⟨⊥, bottom_isUR G⟩, by simp⟩⟩

/-- The number of edges in a root-avoiding bundled matching. -/
noncomputable def RootAvoidingURMatching.card
    {G : SimpleGraph V} {r : V} [Finite V]
    (M : RootAvoidingURMatching G r) : ℕ :=
  M.1.card

/-- The maximum size of a uniquely restricted matching avoiding `r`. -/
noncomputable def cUR [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : ℕ := by
  classical
  letI : Fintype (RootAvoidingURMatching G r) := Fintype.ofFinite _
  exact (Finset.univ : Finset (RootAvoidingURMatching G r)).sup
    RootAvoidingURMatching.card

theorem RootAvoidingURMatching.card_le_cUR
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V}
    (M : RootAvoidingURMatching G r) :
    M.card ≤ cUR G r := by
  classical
  letI : Fintype (RootAvoidingURMatching G r) := Fintype.ofFinite _
  exact Finset.le_sup
    (s := (Finset.univ : Finset (RootAvoidingURMatching G r)))
    (f := RootAvoidingURMatching.card) (Finset.mem_univ M)

theorem exists_rootAvoidingURMatching_card_eq_cUR
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    ∃ M : RootAvoidingURMatching G r, M.card = cUR G r := by
  classical
  letI : Fintype (RootAvoidingURMatching G r) := Fintype.ofFinite _
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_mem_eq_sup
      (s := (Finset.univ : Finset (RootAvoidingURMatching G r)))
      (f := RootAvoidingURMatching.card)
      (Finset.univ_nonempty :
        (Finset.univ : Finset (RootAvoidingURMatching G r)).Nonempty)
  exact ⟨M, by simpa [cUR] using hM.symm⟩

/-- Forgetting the root-avoidance certificate cannot increase the optimum. -/
theorem cUR_le_nuUR [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    cUR G r ≤ nuUR G := by
  obtain ⟨M, hM⟩ :=
    exists_rootAvoidingURMatching_card_eq_cUR G r
  rw [← hM]
  exact M.1.card_le_nuUR

/-- Number of edges of a finite graph. -/
noncomputable def edgeCount [Finite V] (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

/-- Edge count is invariant under graph isomorphism. -/
theorem edgeCount_iso
    {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    edgeCount H = edgeCount G := by
  have htop :
      (⊤ : G.Subgraph).map e.toHom =
        (⊤ : H.Subgraph) :=
    Subgraph.map_iso_top e
  have hedge :
      Sym2.map e '' G.edgeSet = H.edgeSet := by
    have h :=
      congrArg (fun K : H.Subgraph ↦ K.edgeSet) htop
    simpa only [Subgraph.edgeSet_map,
      Subgraph.edgeSet_top] using h
  unfold edgeCount
  rw [← hedge]
  exact Set.ncard_image_of_injective _
    e.toEmbedding.sym2Map.injective

/-! ## Canonical pendant-leaf extension -/

/--
`pendantExtension G attach` is the graph obtained from `G` by adding one
new leaf `l` at `attach l` for every `l : L`.  This is the common concrete
construction underlying the auxiliary graphs `J` and `B*`.
-/
def pendantExtension {L : Type*}
    (G : SimpleGraph V) (attach : L → V) :
    SimpleGraph (V ⊕ L) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr l => u = attach l
    | Sum.inr l, Sum.inl u => u = attach l
    | Sum.inr _, Sum.inr _ => False
  symm := by
    intro x y h
    cases x <;> cases y <;>
      simp_all [G.adj_comm]
  loopless := by
    intro x
    cases x <;> simp

@[simp]
theorem pendantExtension_inl_adj
    {L : Type*} (G : SimpleGraph V) (a : L → V)
    (u v : V) :
    (pendantExtension G a).Adj
        (Sum.inl u) (Sum.inl v) ↔
      G.Adj u v :=
  Iff.rfl

@[simp]
theorem pendantExtension_inl_inr_adj
    {L : Type*} (G : SimpleGraph V) (a : L → V)
    (u : V) (l : L) :
    (pendantExtension G a).Adj
        (Sum.inl u) (Sum.inr l) ↔
      u = a l :=
  Iff.rfl

@[simp]
theorem pendantExtension_inr_inl_adj
    {L : Type*} (G : SimpleGraph V) (a : L → V)
    (l : L) (u : V) :
    (pendantExtension G a).Adj
        (Sum.inr l) (Sum.inl u) ↔
      u = a l :=
  Iff.rfl

@[simp]
theorem pendantExtension_inr_adj
    {L : Type*} (G : SimpleGraph V) (a : L → V)
    (l k : L) :
    ¬ (pendantExtension G a).Adj
        (Sum.inr l) (Sum.inr k) :=
  id

theorem pendantExtension_edgeSet
    {L : Type*} (G : SimpleGraph V) (a : L → V) :
    (pendantExtension G a).edgeSet =
      (Sym2.map Sum.inl '' G.edgeSet) ∪
        ((fun l ↦
          s(Sum.inl (a l), Sum.inr l)) ''
          Set.univ) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
      cases x with
      | inl u =>
          cases y with
          | inl v =>
              constructor
              · intro huv
                left
                exact ⟨s(u, v), huv, by simp⟩
              · rintro (⟨e, he, heq⟩ |
                  ⟨l, -, heq⟩)
                · induction e using Sym2.inductionOn with
                  | _ p q =>
                      simp only [Sym2.map_pair_eq] at heq
                      rcases Sym2.eq_iff.mp heq with h | h
                      · have hp : p = u := Sum.inl.inj h.1
                        have hq : q = v := Sum.inl.inj h.2
                        simpa [hp, hq] using he
                      · have hp : p = v := Sum.inl.inj h.1
                        have hq : q = u := Sum.inl.inj h.2
                        simpa [hp, hq] using he.symm
                · simp at heq
          | inr l =>
              constructor
              · intro hul
                rw [SimpleGraph.mem_edgeSet] at hul
                change u = a l at hul
                right
                refine ⟨l, Set.mem_univ _, ?_⟩
                simp [hul]
              · rintro (⟨e, -, heq⟩ |
                  ⟨k, -, heq⟩)
                · induction e using Sym2.inductionOn with
                  | _ p q =>
                      simp at heq
                · simp only [Sym2.eq_iff] at heq
                  rcases heq with h | h
                  · have hu : a k = u := Sum.inl.inj h.1
                    have hk : k = l := Sum.inr.inj h.2
                    simpa [hk] using hu.symm
                  · cases h.1
      | inr l =>
          cases y with
          | inl u =>
              constructor
              · intro hlu
                rw [SimpleGraph.mem_edgeSet] at hlu
                change u = a l at hlu
                right
                refine ⟨l, Set.mem_univ _, ?_⟩
                simp [hlu]
              · rintro (⟨e, -, heq⟩ |
                  ⟨k, -, heq⟩)
                · induction e using Sym2.inductionOn with
                  | _ p q =>
                      simp at heq
                · simp only [Sym2.eq_iff] at heq
                  rcases heq with h | h
                  · cases h.1
                  · have hu : a k = u := Sum.inl.inj h.1
                    have hk : k = l := Sum.inr.inj h.2
                    simpa [hk] using hu.symm
          | inr k =>
              constructor
              · intro h
                exact h.elim
              · rintro (⟨e, -, heq⟩ |
                  ⟨j, -, heq⟩)
                · induction e using Sym2.inductionOn with
                  | _ p q =>
                      simp at heq
                · simp at heq

theorem pendantEdgeMap_injective
    {L : Type*} (a : L → V) :
    Function.Injective
      (fun l ↦ s(Sum.inl (a l), Sum.inr l)) := by
  intro l k h
  simp only [Sym2.eq_iff] at h
  rcases h with h | h
  · exact Sum.inr.inj h.2
  · cases h.1

/-- Adding `|L|` pendant leaves adds exactly `|L|` edges. -/
theorem edgeCount_pendantExtension
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V) :
    edgeCount (pendantExtension G a) =
      edgeCount G + Nat.card L := by
  let A : Set (Sym2 (V ⊕ L)) :=
    Sym2.map Sum.inl '' G.edgeSet
  let P : Set (Sym2 (V ⊕ L)) :=
    (fun l ↦ s(Sum.inl (a l), Sum.inr l)) ''
      Set.univ
  have hdisj : Disjoint A P := by
    rw [Set.disjoint_left]
    intro e heA heP
    obtain ⟨e₀, -, rfl⟩ := heA
    obtain ⟨l, -, hl⟩ := heP
    induction e₀ using Sym2.inductionOn with
    | _ u v =>
        simp only [Sym2.map_pair_eq] at hl
        simp at hl
  have hA : A.ncard = G.edgeSet.ncard := by
    exact Set.ncard_image_of_injective _
      (Function.Embedding.inl.sym2Map.injective)
  have hP : P.ncard = Nat.card L := by
    rw [Set.ncard_image_of_injective _
      (pendantEdgeMap_injective a)]
    simp
  unfold edgeCount
  rw [pendantExtension_edgeSet]
  rw [Set.ncard_union_eq hdisj]
  omega

/-- The original graph embeds in its pendant extension. -/
def pendantCoreHom {L : Type*}
    (G : SimpleGraph V) (a : L → V) :
    G →g pendantExtension G a where
  toFun := Sum.inl
  map_rel' := id

/-- Adding pendant leaves to a connected graph preserves connectedness. -/
theorem pendantExtension_connected
    {L : Type*} {G : SimpleGraph V} {a : L → V}
    (hG : G.Connected) :
    (pendantExtension G a).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl v₀, ?_⟩
  intro z
  cases z with
  | inl v =>
      exact (hG.preconnected v₀ v).map
        (pendantCoreHom G a)
  | inr l =>
      have hcore :
          (pendantExtension G a).Reachable
            (Sum.inl v₀) (Sum.inl (a l)) :=
        (hG.preconnected v₀ (a l)).map
          (pendantCoreHom G a)
      exact hcore.trans
        ((pendantExtension_inl_inr_adj
          G a (a l) l).2 rfl).reachable

/-- Every newly added vertex is a leaf. -/
theorem vertexDegree_pendantLeaf
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V) (l : L) :
    vertexDegree (pendantExtension G a)
      (Sum.inr l) = 1 := by
  have hset :
      (pendantExtension G a).neighborSet
          (Sum.inr l) =
        {Sum.inl (a l)} := by
    ext z
    cases z <;> simp
  simp [vertexDegree, hset]

/-- Exact degree of an original vertex after pendant leaves are added. -/
theorem vertexDegree_pendantCore
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V) (v : V) :
    vertexDegree (pendantExtension G a) (Sum.inl v) =
      vertexDegree G v +
        {l | a l = v}.ncard := by
  let A : Set (V ⊕ L) :=
    Sum.inl '' G.neighborSet v
  let P : Set (V ⊕ L) :=
    Sum.inr '' {l | a l = v}
  have hset :
      (pendantExtension G a).neighborSet (Sum.inl v) =
        A ∪ P := by
    ext z
    cases z <;> simp [A, P, eq_comm]
  have hdisj : Disjoint A P := by
    rw [Set.disjoint_left]
    rintro z ⟨u, -, rfl⟩ ⟨l, -, h⟩
    cases h
  have hA : A.ncard = (G.neighborSet v).ncard :=
    Set.ncard_image_of_injective _
      Sum.inl_injective
  have hP : P.ncard = {l | a l = v}.ncard :=
    Set.ncard_image_of_injective _
      Sum.inr_injective
  unfold vertexDegree
  rw [hset, Set.ncard_union_eq hdisj, hA, hP]

/--
The precise capacity condition under which adding pendant leaves preserves
subcubicity.
-/
theorem pendantExtension_isSubcubic
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V)
    (hcapacity :
      ∀ v, vertexDegree G v +
        {l | a l = v}.ncard ≤ 3) :
    IsSubcubic (pendantExtension G a) := by
  intro z
  cases z with
  | inl v =>
      rw [vertexDegree_pendantCore]
      exact hcapacity v
  | inr l =>
      rw [vertexDegree_pendantLeaf]
      omega

/-- Every newly added pendant edge is a bridge. -/
theorem pendantExtension_isBridge
    {L : Type*} (G : SimpleGraph V) (a : L → V)
    (l : L) :
    (pendantExtension G a).IsBridge
      s(Sum.inl (a l), Sum.inr l) := by
  rw [SimpleGraph.isBridge_iff]
  constructor
  · simp
  · rintro ⟨p⟩
    have hnon : ¬ p.Nil :=
      Walk.not_nil_of_ne (by simp)
    have hadj := p.adj_penultimate hnon
    have hbase :
        (pendantExtension G a).Adj
          p.penultimate (Sum.inr l) :=
      hadj.1
    have hedge :
        s(p.penultimate, Sum.inr l) =
          s(Sum.inl (a l), Sum.inr l) := by
      cases hp : p.penultimate with
      | inl u =>
          have hu : u = a l := by
            simpa [hp] using hbase
          simp [hp, hu]
      | inr k =>
          simp [hp] at hbase
    exact hadj.2
      (by simpa [hedge] using hbase.ne)

theorem vertexDegree_eq_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDegree G v = G.degree v := by
  rw [vertexDegree, Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp [SimpleGraph.neighborFinset_def]

theorem edgeCount_eq_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card :=
  Set.ncard_eq_toFinset_card' G.edgeSet

/-- A bridge lying on a path with two low-degree endpoints. -/
def IsGoodBridge [Finite V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  G.IsBridge e ∧
    ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ vertexDegree G u ≤ 2 ∧ vertexDegree G v ≤ 2 ∧ e ∈ p.edges

/-- Number of bridges. -/
noncomputable def bridgeCount [Finite V]
    (G : SimpleGraph V) : ℕ := by
  exact {e ∈ G.edgeSet | G.IsBridge e}.ncard

/-- Number of good bridges. -/
noncomputable def goodBridgeCount [Finite V]
    (G : SimpleGraph V) : ℕ := by
  exact {e ∈ G.edgeSet | IsGoodBridge G e}.ncard

/--
A pendant edge is good as soon as the extended graph has any core vertex of
degree at most two.  Connectedness supplies a path from the new leaf to that
vertex, and the first edge of every such path is the pendant edge.
-/
theorem pendantExtension_isGoodBridge
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V)
    (hconn : G.Connected) (l : L) (q : V)
    (hq : vertexDegree (pendantExtension G a)
        (Sum.inl q) ≤ 2) :
    IsGoodBridge (pendantExtension G a)
      s(Sum.inl (a l), Sum.inr l) := by
  refine ⟨pendantExtension_isBridge G a l, ?_⟩
  have hreach :
      (pendantExtension G a).Reachable
        (Sum.inr l) (Sum.inl q) :=
    (pendantExtension_connected hconn).preconnected _ _
  apply hreach.elim_path
  intro p
  refine
    ⟨Sum.inr l, Sum.inl q, p.1, p.2,
      ?_, hq, ?_⟩
  · rw [vertexDegree_pendantLeaf]
    omega
  · cases hp : p.1 with
    | @cons _ w _ hadj rest =>
        have hw : w = Sum.inl (a l) := by
          cases hw' : w with
          | inl u =>
              have hu : u = a l := by
                simpa [hw'] using hadj
              simp [hw', hu]
          | inr k =>
              simp [hw'] at hadj
        subst w
        simp [hp]

/-- Distinct new leaves give distinct good bridges. -/
theorem natCard_le_goodBridgeCount_pendantExtension
    {L : Type*} [Fintype V] [Fintype L]
    (G : SimpleGraph V) (a : L → V)
    (hconn : G.Connected) (q : V)
    (hq : vertexDegree (pendantExtension G a)
        (Sum.inl q) ≤ 2) :
    Nat.card L ≤
      goodBridgeCount (pendantExtension G a) := by
  unfold goodBridgeCount
  let f : L → Sym2 (V ⊕ L) :=
    fun l ↦ s(Sum.inl (a l), Sum.inr l)
  have hmap :
      Set.MapsTo f Set.univ
        {e ∈ (pendantExtension G a).edgeSet |
          IsGoodBridge (pendantExtension G a) e} := by
    change ∀ l : L, l ∈ Set.univ →
      f l ∈
        {e ∈ (pendantExtension G a).edgeSet |
          IsGoodBridge (pendantExtension G a) e}
    intro l _
    exact ⟨(pendantExtension_isBridge G a l).1,
      pendantExtension_isGoodBridge G a hconn l q hq⟩
  have hinj : Set.InjOn f Set.univ :=
    Set.injOn_of_injective
      (pendantEdgeMap_injective a)
  have hncard :=
    Set.ncard_le_ncard_of_injOn f hmap hinj
  simpa [f] using hncard

/--
The rooted cubic branches used in the induction: the root has degree two
and every other vertex has degree three.
-/
structure RootedBranch [Finite V] where
  graph : SimpleGraph V
  root : V
  connected : graph.Connected
  root_degree : vertexDegree graph root = 2
  other_degree : ∀ v, v ≠ root → vertexDegree graph v = 3

/-- `a(R)` in the paper. -/
noncomputable def RootedBranch.a
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) : ℕ :=
  nuUR R.graph

/-- `c(R)` in the paper. -/
noncomputable def RootedBranch.c
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) : ℕ :=
  cUR R.graph R.root

/-- `w(R)=m(R)+b(R)+2` in the paper. -/
noncomputable def RootedBranch.weight
    [Finite V] (R : RootedBranch (V := V)) : ℕ :=
  edgeCount R.graph + bridgeCount R.graph + 2

theorem RootedBranch.c_le_a
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) :
    R.c ≤ R.a :=
  cUR_le_nuUR R.graph R.root

theorem RootedBranch.isSubcubic
    [Finite V] (R : RootedBranch (V := V)) :
    IsSubcubic R.graph := by
  intro v
  by_cases h : v = R.root
  · subst v
    rw [R.root_degree]
    omega
  · rw [R.other_degree v h]

theorem RootedBranch.not_isK33
    [Finite V] (R : RootedBranch (V := V)) :
    ¬ IsK33 R.graph := by
  apply not_isK33_of_vertexDegree_le_two
  rw [R.root_degree]

theorem bridgeCount_eq_zero_of_no_bridge
    [Finite V] (G : SimpleGraph V)
    (h : ∀ e, ¬ G.IsBridge e) :
    bridgeCount G = 0 := by
  unfold bridgeCount
  simp [h]

/--
The handshaking identity `2m = 3n - 1` for a rooted cubic branch.
-/
theorem RootedBranch.twice_edgeCount
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) :
    2 * edgeCount R.graph = 3 * Fintype.card V - 1 := by
  classical
  letI : DecidableRel R.graph.Adj := Classical.decRel _
  have hdeg (v : V) :
      R.graph.degree v = if v = R.root then 2 else 3 := by
    split_ifs with h
    · subst v
      simpa [vertexDegree_eq_degree] using R.root_degree
    · simpa [vertexDegree_eq_degree] using R.other_degree v h
  have hsum :
      ∑ v, R.graph.degree v =
        3 * Fintype.card V - 1 := by
    have herase :
        (Finset.univ.erase R.root).card + 1 =
          Fintype.card V := by
      simpa using Finset.card_erase_add_one
        (Finset.mem_univ R.root)
    calc
      ∑ v, R.graph.degree v =
          R.graph.degree R.root +
            ∑ v ∈ Finset.univ.erase R.root,
              R.graph.degree v := by
        exact (Finset.add_sum_erase Finset.univ
          (fun v ↦ R.graph.degree v)
          (Finset.mem_univ R.root)).symm
      _ = 2 + (Finset.univ.erase R.root).card * 3 := by
        rw [hdeg R.root, if_pos rfl]
        congr 1
        exact Finset.sum_const_nat (fun v hv ↦ by
          rw [hdeg v,
            if_neg (Finset.ne_of_mem_erase hv)])
      _ = 3 * Fintype.card V - 1 := by omega
  rw [edgeCount_eq_card_edgeFinset]
  exact
    R.graph.sum_degrees_eq_twice_card_edges.symm.trans hsum

/-- The residue restriction `m ≡ 1 or 4 (mod 6)` used in the base case. -/
theorem RootedBranch.edgeCount_mod_six
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) :
    edgeCount R.graph % 6 = 1 ∨
      edgeCount R.graph % 6 = 4 := by
  have hn : 1 ≤ Fintype.card V :=
    Fintype.card_pos_iff.mpr ⟨R.root⟩
  have h := R.twice_edgeCount
  omega

/--
Turn an edge-only subgraph `H ≤ G` into a `G.Subgraph` whose vertex set is
exactly the support of `H`.  Unlike `SimpleGraph.toSubgraph`, this introduces
no isolated vertices, which is essential when `H` is used as a matching.
-/
def supportSubgraph {G H : SimpleGraph V} (hHG : H ≤ G) : G.Subgraph where
  verts := H.support
  Adj := H.Adj
  adj_sub := by
    intro u v huv
    exact hHG huv
  edge_vert := by
    intro u v huv
    exact ⟨v, huv⟩
  symm := H.symm

@[simp]
theorem supportSubgraph_adj {G H : SimpleGraph V} (hHG : H ≤ G)
    (u v : V) :
    (supportSubgraph (G := G) (H := H) hHG).Adj u v ↔ H.Adj u v := by
  rfl

@[simp]
theorem supportSubgraph_verts {G H : SimpleGraph V} (hHG : H ≤ G) :
    (supportSubgraph (G := G) (H := H) hHG).verts = H.support := by
  rfl

@[simp]
theorem supportSubgraph_edgeSet {G H : SimpleGraph V} (hHG : H ≤ G) :
    (supportSubgraph (G := G) (H := H) hHG).edgeSet = H.edgeSet := by
  rfl

/-!
The single black box permitted by the requested formalization.  Replacing
this axiom by a formalization of Theorem 3 removes the final trusted boundary.
-/
axiom fhr_good_bridge_bound
    [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hsub : IsSubcubic X) (hne : ¬ IsK33 X) :
    edgeCount X + goodBridgeCount X ≤ 6 * nuUR X

/--
The exact numerical consequence of Theorem 3 for a pendant extension:
the `|L|` new edges and the `|L|` certified good bridges contribute
`2|L|` to the lower bound.
-/
theorem fhr_pendantExtension_bound
    {L : Type*}
    [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L]
    (G : SimpleGraph V) (a : L → V)
    (hconn : G.Connected)
    (hcapacity :
      ∀ v, vertexDegree G v +
        {l | a l = v}.ncard ≤ 3)
    (q : V)
    (hq : vertexDegree (pendantExtension G a)
        (Sum.inl q) ≤ 2)
    (hne : ¬ IsK33 (pendantExtension G a)) :
    edgeCount G + 2 * Nat.card L ≤
      6 * nuUR (pendantExtension G a) := by
  have hfhr :=
    fhr_good_bridge_bound
      (pendantExtension G a)
      (pendantExtension_connected hconn)
      (pendantExtension_isSubcubic G a hcapacity)
      hne
  have hgood :=
    natCard_le_goodBridgeCount_pendantExtension
      G a hconn q hq
  rw [edgeCount_pendantExtension] at hfhr
  omega

/-! ## Alternating-cycle interface -/

/-- An `M`-alternating cycle, represented by a cyclic walk. -/
def IsAlternatingCycle {G : SimpleGraph V} (M : G.Subgraph) {v : V}
    (p : G.Walk v v) : Prop :=
  p.IsCycle ∧
    p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe

/--
Every edge of a cycle is a non-bridge.  This is the exact fact needed by
all later bridge-gluing arguments.
-/
theorem cycle_edge_not_isBridge
    {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ G.IsBridge e := by
  intro hbridge
  rw [G.isBridge_iff_mem_and_forall_cycle_notMem] at hbridge
  exact hbridge.2 p hp he

/--
An alternating cycle avoids any specified family of bridge edges and hence
can be transferred to the graph obtained by deleting those edges.
-/
theorem alternatingCycle_toDeleteEdges
    {G : SimpleGraph V} {M : G.Subgraph} {B : Set (Sym2 V)}
    (hB : ∀ e ∈ B, G.IsBridge e) {v : V} {p : G.Walk v v}
    (hp : IsAlternatingCycle M p) :
    ∃ q : (G.deleteEdges B).Walk v v,
      q.IsCycle ∧
      q.edgeSet = p.edgeSet ∧
      q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
  have hav : ∀ e, e ∈ p.edges → e ∉ B := by
    intro e he heB
    exact cycle_edge_not_isBridge hp.1 he (hB e heB)
  let q : (G.deleteEdges B).Walk v v := p.toDeleteEdges B hav
  refine ⟨q, hp.1.transfer _, ?_, ?_⟩
  · simp [q]
  · have hgraph :
        q.toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
      ext x y
      change q.toSubgraph.Adj x y ↔ p.toSubgraph.Adj x y
      simpa [q] using
        (Walk.adj_toSubgraph_mapLe
          (p := q) (G.deleteEdges_le B)).symm
    simpa [hgraph] using hp.2

/-! ## Matchings glued through bridges -/

/--
The symmetric difference of two matchings covering the same vertices is a
disjoint union of cycles (isolated vertices are allowed).
-/
theorem matching_symmDiff_isCycles
    {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching)
    (hverts : M.verts = N.verts) :
    (M.spanningCoe ∆ N.spanningCoe).IsCycles := by
  intro v hnonempty
  obtain ⟨z, hz⟩ := hnonempty
  rw [SimpleGraph.mem_neighborSet] at hz
  have hz' :
      (M.Adj v z ∧ ¬ N.Adj v z) ∨
      (N.Adj v z ∧ ¬ M.Adj v z) := by
    simpa [symmDiff_def] using hz
  have hvM : v ∈ M.verts := by
    rcases hz' with h | h
    · exact M.edge_vert h.1
    · rw [hverts]
      exact N.edge_vert h.1
  have hvN : v ∈ N.verts := by
    rw [← hverts]
    exact hvM
  obtain ⟨w, hMw, hMuniq⟩ := hM hvM
  obtain ⟨w', hNw, hNuniq⟩ := hN hvN
  have hne : w ≠ w' := by
    intro heq
    subst w'
    rcases hz' with h | h
    · have hzw : z = w := hMuniq z h.1
      subst z
      exact h.2 hNw
    · have hzw : z = w := hNuniq z h.1
      subst z
      exact h.2 hMw
  rw [Set.ncard_eq_two]
  refine ⟨w, w', hne, Set.ext ?_⟩
  intro y
  rw [Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet]
  simp only [symmDiff_def, SimpleGraph.sup_adj, sdiff_adj,
    Subgraph.spanningCoe_adj]
  constructor
  · rintro (⟨hMy, -⟩ | ⟨hNy, -⟩)
    · exact Or.inl (hMuniq y hMy)
    · exact Or.inr (hNuniq y hNy)
  · rintro (hyw | hyw')
    · subst y
      exact Or.inl ⟨hMw, fun h ↦ hne (hNuniq _ h)⟩
    · subst y
      exact Or.inr ⟨hNw, fun h ↦ hne (hMuniq _ h).symm⟩

/--
If two matchings cover the same vertices, their symmetric difference
alternates with either matching.  This is the non-spanning counterpart of
`Subgraph.IsPerfectMatching.isAlternating_symmDiff_left`.
-/
theorem matching_symmDiff_isAlternating
    {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching)
    (hverts : M.verts = N.verts) :
    (M.spanningCoe ∆ N.spanningCoe).IsAlternating M.spanningCoe := by
  intro v w w' hww' hvw hvw'
  have hvM : v ∈ M.verts := by
    have hvw'' :
        (M.Adj v w ∧ ¬ N.Adj v w) ∨
        (N.Adj v w ∧ ¬ M.Adj v w) := by
      simpa [symmDiff_def] using hvw
    rcases hvw'' with h | h
    · exact M.edge_vert h.1
    · rw [hverts]
      exact N.edge_vert h.1
  have hvN : v ∈ N.verts := by
    rw [← hverts]
    exact hvM
  obtain ⟨v₁, hm₁, hv₁⟩ := hM hvM
  obtain ⟨v₂, hm₂, hv₂⟩ := hN hvN
  simp only [symmDiff_def, SimpleGraph.sup_adj, sdiff_adj,
    Subgraph.spanningCoe_adj] at hvw hvw' ⊢
  aesop

/--
The easy direction of the alternating-cycle characterization: a matching
with no alternating cycle is uniquely restricted.
-/
theorem isUR_of_no_alternatingCycle
    [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching)
    (hno :
      ∀ (v : V) (p : G.Walk v v), ¬ IsAlternatingCycle M p) :
    IsUniquelyRestricted M := by
  refine ⟨hM, ?_⟩
  intro N hN hverts
  by_contra hne
  have hAdjNe : M.Adj ≠ N.Adj := by
    intro hAdj
    apply hne
    ext u v
    · simpa using congrArg (fun s : Set V ↦ u ∈ s) hverts
    · have h := congrFun (congrFun hAdj u) v
      exact ⟨fun hN ↦ Eq.mp h.symm hN,
        fun hM ↦ Eq.mp h hM⟩
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hAdjNe
  obtain ⟨v, huv⟩ := Function.ne_iff.mp hu
  let D : SimpleGraph V := M.spanningCoe ∆ N.spanningCoe
  have hDuv : D.Adj u v := by
    simp only [D, symmDiff_def, SimpleGraph.sup_adj, sdiff_adj,
      Subgraph.spanningCoe_adj]
    by_cases h₁ : M.Adj u v <;> by_cases h₂ : N.Adj u v <;>
      simp_all
  have hDcycles : D.IsCycles := by
    simpa [D] using matching_symmDiff_isCycles hM hN hverts.symm
  have hDalt : D.IsAlternating M.spanningCoe := by
    simpa [D] using matching_symmDiff_isAlternating hM hN hverts.symm
  have hDG : D ≤ G := by
    exact le_trans symmDiff_le_sup
      (sup_le M.spanningCoe_le N.spanningCoe_le)
  let c : D.ConnectedComponent := D.connectedComponentMk u
  have huc : u ∈ c.supp := by
    simp [c, ConnectedComponent.mem_supp_iff]
  have hnonempty : (D.neighborSet u).Nonempty := by
    exact ⟨v, hDuv⟩
  obtain ⟨p, hpcycle, -⟩ :=
    hDcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      huc hnonempty
  let q : G.Walk u u := p.mapLe hDG
  have hqcycle : q.IsCycle := hpcycle.mapLe hDG
  have hpalt :
      p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe :=
    hDalt.spanningCoe p.toSubgraph
  have hgraph :
      q.toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
    ext x y
    change q.toSubgraph.Adj x y ↔ p.toSubgraph.Adj x y
    simpa [q] using
      (Walk.adj_toSubgraph_mapLe (p := p) hDG)
  have hqalt :
      q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
    simpa [hgraph] using hpalt
  exact hno u q ⟨hqcycle, hqalt⟩

private theorem symmDiff_neighbor_existsUnique
    {G C : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching)
    (hcycles : C.IsCycles)
    (halt : C.IsAlternating M.spanningCoe)
    {v : V} (hv : v ∈ M.verts) :
    ∃! w, (M.spanningCoe ∆ C).Adj v w := by
  classical
  obtain ⟨m, hm, hmuniq⟩ := hM hv
  by_cases hc : (C.neighborSet v).Nonempty
  · obtain ⟨c₁, hc₁⟩ := hc
    rw [SimpleGraph.mem_neighborSet] at hc₁
    by_cases hmc₁ : M.Adj v c₁
    · obtain ⟨c₂, ⟨hc₁c₂, hc₂⟩, hc₂uniq⟩ :=
        hcycles.existsUnique_ne_adj hc₁
      have hnmc₂ : ¬ M.Adj v c₂ :=
        (halt hc₁c₂ hc₁ hc₂).mp hmc₁
      refine ⟨c₂, ?_, ?_⟩
      · simp [symmDiff_def, hc₂, hnmc₂]
      · intro y hy
        have hy' :
            (M.Adj v y ∧ ¬ C.Adj v y) ∨
            (C.Adj v y ∧ ¬ M.Adj v y) := by
          simpa [symmDiff_def] using hy
        rcases hy' with hyM | hyC
        · have hyc₁ : y = c₁ :=
            hM.eq_of_adj_left hyM.1 hmc₁
          subst y
          exact (hyM.2 hc₁).elim
        · by_cases hyc₁ : y = c₁
          · subst y
            exact (hyC.2 hmc₁).elim
          · exact hc₂uniq y ⟨Ne.symm hyc₁, hyC.1⟩
    · refine ⟨c₁, ?_, ?_⟩
      · simp [symmDiff_def, hc₁, hmc₁]
      · intro y hy
        have hy' :
            (M.Adj v y ∧ ¬ C.Adj v y) ∨
            (C.Adj v y ∧ ¬ M.Adj v y) := by
          simpa [symmDiff_def] using hy
        rcases hy' with hyM | hyC
        · obtain ⟨c₂, hc₁c₂, hc₂⟩ :=
            hcycles.other_adj_of_adj hc₁
          have hmc₂ : M.Adj v c₂ := by
            by_contra hnmc₂
            exact hmc₁ ((halt hc₁c₂ hc₁ hc₂).mpr hnmc₂)
          have hyc₂ : y = c₂ :=
            hM.eq_of_adj_left hyM.1 hmc₂
          subst y
          exact (hyM.2 hc₂).elim
        · by_contra hyc₁
          exact hmc₁ ((halt (Ne.symm hyc₁) hc₁ hyC.1).mpr hyC.2)
  · refine ⟨m, ?_, ?_⟩
    · have hCm : ¬ C.Adj v m := fun h ↦ hc ⟨m, h⟩
      simp [symmDiff_def, hm, hCm]
    · intro y hy
      have hCy : ¬ C.Adj v y := fun h ↦ hc ⟨y, h⟩
      have hyM : M.Adj v y := by
        simpa [symmDiff_def, hCy] using hy
      exact hmuniq y hyM

private theorem symmDiff_support_subset_matching_verts
    {G C : SimpleGraph V} {M : G.Subgraph}
    (hcycles : C.IsCycles)
    (halt : C.IsAlternating M.spanningCoe) :
    (M.spanningCoe ∆ C).support ⊆ M.verts := by
  classical
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  have hvw' :
      (M.Adj v w ∧ ¬ C.Adj v w) ∨
      (C.Adj v w ∧ ¬ M.Adj v w) := by
    simpa [symmDiff_def] using hvw
  rcases hvw' with hMedge | hCedge
  · exact M.edge_vert hMedge.1
  · obtain ⟨w', hww', hCvw'⟩ :=
      hcycles.other_adj_of_adj hCedge.1
    have hMvw' : M.Adj v w' := by
      by_contra hnot
      exact hCedge.2 ((halt hww' hCedge.1 hCvw').mpr hnot)
    exact M.edge_vert hMvw'

/--
Toggling a matching along a nonempty alternating union of cycles produces a
different matching covering exactly the same vertices.
-/
theorem exists_alternative_matching_of_alternating_cycles
    {G C : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching)
    (hCG : C ≤ G)
    (hcycles : C.IsCycles)
    (halt : C.IsAlternating M.spanningCoe)
    (hnonempty : ∃ u v, C.Adj u v) :
    ∃ N : G.Subgraph,
      N.IsMatching ∧ N.verts = M.verts ∧ N ≠ M := by
  classical
  let H : SimpleGraph V := M.spanningCoe ∆ C
  have hHG : H ≤ G := by
    exact le_trans symmDiff_le_sup
      (sup_le M.spanningCoe_le hCG)
  let N : G.Subgraph := supportSubgraph hHG
  have hsupp : H.support = M.verts := by
    apply Set.Subset.antisymm
    · simpa [H] using
        symmDiff_support_subset_matching_verts hcycles halt
    · intro v hv
      obtain ⟨w, hvw, -⟩ :=
        symmDiff_neighbor_existsUnique hM hcycles halt hv
      exact ⟨w, by simpa [H] using hvw⟩
  have hNmatch : N.IsMatching := by
    intro v hv
    have hvM : v ∈ M.verts := by
      rw [← hsupp]
      exact hv
    obtain ⟨w, hvw, huniq⟩ :=
      symmDiff_neighbor_existsUnique hM hcycles halt hvM
    refine ⟨w, ?_, ?_⟩
    · simpa [N, H] using hvw
    · intro y hy
      apply huniq y
      simpa [N, H] using hy
  have hNverts : N.verts = M.verts := by
    simpa [N] using hsupp
  have hNne : N ≠ M := by
    obtain ⟨u, v, hCuv⟩ := hnonempty
    intro hNM
    have htoggle : N.Adj u v ↔ ¬ M.Adj u v := by
      simp [N, H, symmDiff_def, hCuv]
    rw [hNM] at htoggle
    by_cases hMuv : M.Adj u v <;> simp [hMuv] at htoggle
  exact ⟨N, hNmatch, hNverts, hNne⟩

/--
The converse direction: a uniquely restricted matching has no alternating
cycle.
-/
theorem no_alternatingCycle_of_isUR
    {G : SimpleGraph V} {M : G.Subgraph}
    (hUR : IsUniquelyRestricted M) :
    ∀ (v : V) (p : G.Walk v v), ¬ IsAlternatingCycle M p := by
  intro v p hp
  let C : SimpleGraph V := p.toSubgraph.spanningCoe
  have hCG : C ≤ G := by
    simpa [C] using p.toSubgraph.spanningCoe_le
  have hcycles : C.IsCycles := by
    simpa [C] using hp.1.isCycles_spanningCoe_toSubgraph
  have halt : C.IsAlternating M.spanningCoe := by
    simpa [C] using hp.2
  have hnonempty : ∃ u w, C.Adj u w := by
    obtain ⟨w, h, q, hpcons⟩ :=
      Walk.not_nil_iff.mp hp.1.not_nil
    subst p
    exact ⟨v, w, by
      simp [C, Walk.toSubgraph, h.ne]⟩
  obtain ⟨N, hN, hverts, hne⟩ :=
    exists_alternative_matching_of_alternating_cycles
      hUR.1 hCG hcycles halt hnonempty
  exact hne (hUR.2 N hN hverts)

/--
The characterization used throughout the paper: a matching is uniquely
restricted exactly when it has no alternating cycle.
-/
theorem isUniquelyRestricted_iff_no_alternatingCycle
    [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    IsUniquelyRestricted M ↔
      ∀ (v : V) (p : G.Walk v v), ¬ IsAlternatingCycle M p :=
  ⟨no_alternatingCycle_of_isUR,
    isUR_of_no_alternatingCycle hM⟩

/--
On the edges of an alternating graph, enlarging a matching to another
matching does not change which of each two incident edges is selected.
-/
theorem IsAlternating.mono_matching
    {G C : SimpleGraph V} {N M : G.Subgraph}
    (hM : M.IsMatching) (hNM : N ≤ M)
    (halt : C.IsAlternating N.spanningCoe) :
    C.IsAlternating M.spanningCoe := by
  intro v w w' hww' hvw hvw'
  have hiff := halt hww' hvw hvw'
  by_cases hNvw : N.Adj v w
  · have hMvw : M.Adj v w := hNM.2 hNvw
    have hMvw' : ¬ M.Adj v w' :=
      hM.not_adj_left_of_ne hww' hMvw
    exact ⟨fun _ ↦ hMvw', fun _ ↦ hMvw⟩
  · have hNvw' : N.Adj v w' := by
      by_contra hnot
      exact hNvw (hiff.mpr hnot)
    have hMvw' : M.Adj v w' := hNM.2 hNvw'
    have hMvw : ¬ M.Adj v w :=
      hM.not_adj_left_of_ne hww'.symm hMvw'
    exact ⟨fun h ↦ (hMvw h).elim,
      fun h ↦ (h hMvw').elim⟩

/--
Every submatching of a uniquely restricted matching is uniquely restricted.
This fact justifies all later restrictions to a block or branch without an
extra assumption.
-/
theorem IsUniquelyRestricted.of_le
    [Finite V] {G : SimpleGraph V} {N M : G.Subgraph}
    (hM : IsUniquelyRestricted M)
    (hNM : N ≤ M) (hN : N.IsMatching) :
    IsUniquelyRestricted N := by
  apply isUR_of_no_alternatingCycle hN
  intro v p hp
  apply (no_alternatingCycle_of_isUR hM v p)
  exact ⟨hp.1, IsAlternating.mono_matching hM.1 hNM hp.2⟩

/--
An induced graph embedding preserves unique restrictedness.  This is used
to move matchings between a vertex-deleted graph and the original graph.
-/
theorem IsUniquelyRestricted.map_embedding
    {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {M : G.Subgraph} (hM : IsUniquelyRestricted M)
    (f : G ↪g G') :
    IsUniquelyRestricted (M.map f.toHom) := by
  refine ⟨hM.1.map f.toHom f.injective, ?_⟩
  intro N hN hverts
  let P : G.Subgraph := N.comap f.toHom
  have hPmatch : P.IsMatching := by
    intro v hv
    change f v ∈ N.verts at hv
    obtain ⟨y, hvy, huniq⟩ := hN hv
    have hy : y ∈ N.verts := N.edge_vert hvy.symm
    rw [hverts] at hy
    obtain ⟨w, -, hfw⟩ := hy
    subst y
    refine ⟨w, ?_, ?_⟩
    · exact ⟨f.map_adj_iff.mp (N.adj_sub hvy), hvy⟩
    · intro z hz
      apply f.injective
      exact huniq (f z) hz.2
  have hPverts : P.verts = M.verts := by
    ext v
    simp [P, hverts, f.injective.eq_iff]
  have hPeq : P = M :=
    hM.2 P hPmatch hPverts
  ext x y
  · simpa using
      congrArg (fun s : Set W ↦ x ∈ s) hverts
  · constructor
    · intro hNxy
      have hx : x ∈ N.verts := N.edge_vert hNxy
      have hy : y ∈ N.verts := N.edge_vert hNxy.symm
      rw [hverts] at hx hy
      obtain ⟨u, -, hux⟩ := hx
      obtain ⟨v, -, hvy⟩ := hy
      subst x
      subst y
      have hPuv : P.Adj u v :=
        ⟨f.map_adj_iff.mp (N.adj_sub hNxy), hNxy⟩
      rw [hPeq] at hPuv
      exact ⟨u, v, hPuv, rfl, rfl⟩
    · rintro ⟨u, v, hMuv, rfl, rfl⟩
      have hPuv : P.Adj u v := by
        rw [hPeq]
        exact hMuv
      exact hPuv.2

/-- Mapping along an embedding preserves the number of matching edges. -/
theorem URMatching.card_map_embedding
    {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (M : URMatching G) (f : G ↪g G') :
    URMatching.card
      (⟨M.1.map f.toHom, M.2.map_embedding f⟩ :
        URMatching G') = M.card := by
  change (M.1.map f.toHom).edgeSet.ncard =
    M.1.edgeSet.ncard
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    f.toEmbedding.sym2Map.injective

/--
Comapping a UR matching along an induced embedding is UR whenever every
covered vertex lies in the image of the embedding.
-/
theorem IsUniquelyRestricted.comap_embedding
    {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {N : G'.Subgraph} (hN : IsUniquelyRestricted N)
    (f : G ↪g G')
    (hrange : N.verts ⊆ Set.range f) :
    IsUniquelyRestricted (N.comap f.toHom) := by
  let P : G.Subgraph := N.comap f.toHom
  have hPmatch : P.IsMatching := by
    intro v hv
    change f v ∈ N.verts at hv
    obtain ⟨y, hvy, huniq⟩ := hN.1 hv
    have hy : y ∈ N.verts := N.edge_vert hvy.symm
    obtain ⟨w, hfw⟩ := hrange hy
    subst y
    refine ⟨w, ?_, ?_⟩
    · exact ⟨f.map_adj_iff.mp (N.adj_sub hvy), hvy⟩
    · intro z hz
      apply f.injective
      exact huniq (f z) hz.2
  refine ⟨hPmatch, ?_⟩
  intro Q hQ hverts
  have hmapQ : (Q.map f.toHom).IsMatching :=
    hQ.map f.toHom f.injective
  have hmapVerts :
      (Q.map f.toHom).verts = N.verts := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hverts] at hv
      exact hv
    · intro hx
      obtain ⟨v, rfl⟩ := hrange hx
      exact ⟨v, by
        rw [hverts]
        exact hx, rfl⟩
  have hmapEq : Q.map f.toHom = N :=
    hN.2 (Q.map f.toHom) hmapQ hmapVerts
  ext u v
  · simpa using
      congrArg (fun s : Set V ↦ u ∈ s) hverts
  · constructor
    · intro hQuv
      have hmap : (Q.map f.toHom).Adj (f u) (f v) :=
        ⟨u, v, hQuv, rfl, rfl⟩
      rw [hmapEq] at hmap
      exact ⟨Q.adj_sub hQuv, hmap⟩
    · intro hPuv
      have hmap : (Q.map f.toHom).Adj (f u) (f v) := by
        rw [hmapEq]
        exact hPuv.2
      obtain ⟨u', v', hu'v', hu, hv⟩ := hmap
      have huu' : u' = u := f.injective hu
      have hvv' : v' = v := f.injective hv
      simpa [huu', hvv'] using hu'v'

/--
Mapping a comapped subgraph recovers the original subgraph when all its
vertices lie in the embedding range.
-/
theorem Subgraph.map_comap_embedding_eq
    {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (N : G'.Subgraph) (f : G ↪g G')
    (hrange : N.verts ⊆ Set.range f) :
    (N.comap f.toHom).map f.toHom = N := by
  ext x y
  · constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      obtain ⟨v, rfl⟩ := hrange hx
      exact ⟨v, hx, rfl⟩
  · constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact huv.2
    · intro hxy
      have hx : x ∈ N.verts := N.edge_vert hxy
      have hy : y ∈ N.verts := N.edge_vert hxy.symm
      obtain ⟨u, rfl⟩ := hrange hx
      obtain ⟨v, rfl⟩ := hrange hy
      exact ⟨u, v,
        ⟨f.map_adj_iff.mp (N.adj_sub hxy), hxy⟩,
        rfl, rfl⟩

/--
A walk whose support lies in `s` witnesses reachability in the graph induced
by `s`.  This avoids constructing a dependent subtype-valued walk by hand.
-/
theorem reachable_induce_of_walk_support_subset
    {G : SimpleGraph V} {s : Set V}
    {u v : V} (p : G.Walk u v)
    (h : ∀ x ∈ p.support, x ∈ s) :
    (G.induce s).Reachable
      ⟨u, h u p.start_mem_support⟩
      ⟨v, h v p.end_mem_support⟩ := by
  let t : Set V := {x | x ∈ p.support}
  have ht : t ⊆ s := by
    intro x hx
    exact h x hx
  have hconn : (G.induce t).Connected :=
    p.connected_induce_support
  have hreach :
      (G.induce t).Reachable
        ⟨u, p.start_mem_support⟩
        ⟨v, p.end_mem_support⟩ :=
    hconn.preconnected _ _
  have hmapped :=
    hreach.map (G.induceHomOfLE ht).toHom
  simpa [t] using hmapped

/--
Deleting the unique matching edge incident with `r`, when one exists,
produces a root-avoiding UR matching and loses exactly one edge.
-/
theorem exists_rootAvoiding_of_URMatching
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} (M : URMatching G) :
    ∃ N : RootAvoidingURMatching G r,
      M.card ≤ N.card + 1 := by
  classical
  by_cases hr : r ∈ M.1.verts
  · obtain ⟨w, hrw, -⟩ := M.2.1 hr
    let e : Sym2 V := s(r, w)
    have heM : e ∈ M.1.edgeSet := by
      simpa [e] using hrw
    let H : SimpleGraph V :=
      M.1.spanningCoe.deleteEdges {e}
    have hHG : H ≤ G := by
      exact le_trans
        (M.1.spanningCoe.deleteEdges_le {e})
        M.1.spanningCoe_le
    let Nsub : G.Subgraph := supportSubgraph hHG
    have hNle : Nsub ≤ M.1 := by
      constructor
      · intro v hv
        change v ∈ H.support at hv
        obtain ⟨z, hvz⟩ := hv
        change H.Adj v z at hvz
        have hvz' :
            M.1.Adj v z ∧
              s(v, z) ∉ ({e} : Set (Sym2 V)) := by
          simpa [H] using hvz
        apply M.1.edge_vert
        exact hvz'.1
      · intro u v huv
        have huvH : H.Adj u v := by
          simpa [Nsub] using huv
        have huv' :
            M.1.Adj u v ∧
              s(u, v) ∉ ({e} : Set (Sym2 V)) := by
          simpa [H] using huvH
        exact huv'.1
    have hNmatch : Nsub.IsMatching := by
      intro v hv
      change v ∈ H.support at hv
      obtain ⟨z, hvzH⟩ := hv
      change H.Adj v z at hvzH
      have hvz' :
          M.1.Adj v z ∧
            s(v, z) ∉ ({e} : Set (Sym2 V)) := by
        simpa [H] using hvzH
      have hvzM : M.1.Adj v z := hvz'.1
      refine ⟨z, ?_, ?_⟩
      · simpa [Nsub] using hvzH
      · intro y hvy
        have hvyH : H.Adj v y := by
          simpa [Nsub] using hvy
        have hvy' :
            M.1.Adj v y ∧
              s(v, y) ∉ ({e} : Set (Sym2 V)) := by
          simpa [H] using hvyH
        exact M.2.1.eq_of_adj_left hvy'.1 hvzM
    have hNroot : r ∉ Nsub.verts := by
      intro hrN
      change r ∈ H.support at hrN
      obtain ⟨z, hrzH⟩ := hrN
      change H.Adj r z at hrzH
      have hrz :
          M.1.Adj r z ∧ s(r, z) ∉ ({e} : Set (Sym2 V)) := by
        simpa [H] using hrzH
      have hzw : z = w := M.2.1.eq_of_adj_left hrz.1 hrw
      exact hrz.2 (by simp [e, hzw])
    have hNur : IsUniquelyRestricted Nsub :=
      M.2.of_le hNle hNmatch
    let N : RootAvoidingURMatching G r :=
      ⟨⟨Nsub, hNur⟩, hNroot⟩
    refine ⟨N, ?_⟩
    have hcard :
        N.card + 1 = M.card := by
      change Nsub.edgeSet.ncard + 1 =
        M.1.edgeSet.ncard
      change H.edgeSet.ncard + 1 =
        M.1.edgeSet.ncard
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.ncard_diff_singleton_add_one heM
    omega
  · let N : RootAvoidingURMatching G r := ⟨M, hr⟩
    exact ⟨N, by simp [N, RootAvoidingURMatching.card]⟩

/--
Covering one prescribed vertex can improve an optimal UR matching by at
most one edge.  Thus every rooted branch has exactly the flexible/rigid
two-state behavior used in the paper.
-/
theorem nuUR_le_cUR_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    nuUR G ≤ cUR G r + 1 := by
  obtain ⟨M, hM⟩ := exists_URMatching_card_eq_nuUR G
  obtain ⟨N, hMN⟩ :=
    exists_rootAvoiding_of_URMatching (r := r) M
  calc
    nuUR G = M.card := hM.symm
    _ ≤ N.card + 1 := hMN
    _ ≤ cUR G r + 1 :=
      Nat.add_le_add_right N.card_le_cUR 1

/-- A rooted graph is flexible when an optimum can avoid its root. -/
def IsFlexible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : Prop :=
  nuUR G = cUR G r

/-- A rooted graph is rigid when covering its root gains exactly one edge. -/
def IsRigid [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : Prop :=
  nuUR G = cUR G r + 1

/-- The flexible/rigid alternatives are exhaustive. -/
theorem isFlexible_or_isRigid [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    IsFlexible G r ∨ IsRigid G r := by
  unfold IsFlexible IsRigid
  have h₁ := cUR_le_nuUR G r
  have h₂ := nuUR_le_cUR_add_one G r
  omega

/-- The two branch states are mutually exclusive. -/
theorem not_isFlexible_and_isRigid [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    ¬ (IsFlexible G r ∧ IsRigid G r) := by
  unfold IsFlexible IsRigid
  omega

theorem RootedBranch.flexible_or_rigid
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) :
    IsFlexible R.graph R.root ∨ IsRigid R.graph R.root :=
  isFlexible_or_isRigid R.graph R.root

theorem RootedBranch.a_le_c_add_one
    [Fintype V] [DecidableEq V] (R : RootedBranch (V := V)) :
    R.a ≤ R.c + 1 :=
  nuUR_le_cUR_add_one R.graph R.root

/-! ## Deleting the root vertex -/

/-- The vertex type obtained by removing `r`. -/
abbrev AwayFrom (r : V) := {v : V // v ≠ r}

/-- The induced graph `G-r`, with no artificial isolated copy of `r`. -/
def deleteVertexGraph (G : SimpleGraph V) (r : V) :
    SimpleGraph (AwayFrom r) :=
  G.induce {v | v ≠ r}

/-- The canonical induced embedding of `G-r` into `G`. -/
def deleteVertexEmbedding (G : SimpleGraph V) (r : V) :
    deleteVertexGraph G r ↪g G :=
  SimpleGraph.Embedding.induce {v | v ≠ r}

/--
A connected bridgeless graph stays connected after deleting a vertex of
degree two.  This is the structural fact used for `H-r`, `J-r`, and the
bridge-free rigid base case.

The proof chooses the two neighbors `x,y` of `r`.  Since `rx` is not a
bridge, an `rx`-avoiding path connects `x` to `y` away from `r`.  Every other
vertex has a simple path from `r`; deleting its first vertex connects it to
either `x` or `y`.
-/
theorem connected_deleteVertex_of_degree_two_of_no_bridge
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V)
    (hconn : G.Connected)
    (hr : vertexDegree G r = 2)
    (hnobridge : ∀ e, ¬ G.IsBridge e) :
    (deleteVertexGraph G r).Connected := by
  classical
  obtain ⟨x, y, -, hneighbors⟩ :=
    Set.ncard_eq_two.mp hr
  have hrx : G.Adj r x := by
    rw [← SimpleGraph.mem_neighborSet, hneighbors]
    simp
  have hry : G.Adj r y := by
    rw [← SimpleGraph.mem_neighborSet, hneighbors]
    simp
  have hxr : x ≠ r := hrx.ne.symm
  have hyr : y ≠ r := hry.ne.symm
  let xs : AwayFrom r := ⟨x, hxr⟩
  let ys : AwayFrom r := ⟨y, hyr⟩
  have hxyReach :
      (deleteVertexGraph G r).Reachable xs ys := by
    have hdel :
        (G \ SimpleGraph.fromEdgeSet {s(r, x)}).Reachable r x := by
      by_contra hnot
      exact hnobridge s(r, x)
        (SimpleGraph.isBridge_iff.mpr ⟨hrx, hnot⟩)
    apply hdel.elim_path
    intro q
    have hqnon : ¬ q.1.Nil :=
      Walk.not_nil_of_ne hrx.ne
    have hqadj :
        (G \ SimpleGraph.fromEdgeSet {s(r, x)}).Adj
          r q.1.snd :=
      q.1.adj_snd hqnon
    have hqadjG : G.Adj r q.1.snd := hqadj.1
    have hsndMem : q.1.snd ∈ G.neighborSet r := hqadjG
    rw [hneighbors] at hsndMem
    have hsndNotX : q.1.snd ≠ x := by
      intro hsx
      apply hqadj.2
      simpa [hsx] using hrx.ne
    have hsndY : q.1.snd = y := by
      simpa [hsndNotX] using hsndMem
    have hrNotTail : r ∉ q.1.tail.support := by
      have hnodup := q.2.support_nodup
      rw [← q.1.cons_support_tail hqnon] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    let p : G.Walk q.1.snd x :=
      q.1.tail.mapLe (by simp)
    have hpSupport :
        ∀ z ∈ p.support, z ≠ r := by
      intro z hz hzr
      subst z
      apply hrNotTail
      simpa [p] using hz
    have hpReach :=
      reachable_induce_of_walk_support_subset p hpSupport
    have hyx :
        (deleteVertexGraph G r).Reachable ys xs := by
      simpa [deleteVertexGraph, xs, ys, hsndY, p] using
        hpReach
    exact hyx.symm
  have htoX :
      ∀ z : AwayFrom r,
        (deleteVertexGraph G r).Reachable z xs := by
    intro z
    apply (hconn.preconnected r z.1).elim_path
    intro p
    have hpnon : ¬ p.1.Nil :=
      Walk.not_nil_of_ne z.2.symm
    have hpadj : G.Adj r p.1.snd :=
      p.1.adj_snd hpnon
    have hsndMem : p.1.snd ∈ G.neighborSet r := hpadj
    rw [hneighbors] at hsndMem
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hsndMem
    have hrNotTail : r ∉ p.1.tail.support := by
      have hnodup := p.2.support_nodup
      rw [← p.1.cons_support_tail hpnon] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    have hpSupport :
        ∀ w ∈ p.1.tail.support, w ≠ r := by
      intro w hw hwr
      subst w
      exact hrNotTail hw
    have htail :=
      reachable_induce_of_walk_support_subset
        p.1.tail hpSupport
    rcases hsndMem with hsndX | hsndY
    · have hxz :
          (deleteVertexGraph G r).Reachable xs z := by
        simpa [deleteVertexGraph, xs, hsndX] using htail
      exact hxz.symm
    · have hyz :
          (deleteVertexGraph G r).Reachable ys z := by
        simpa [deleteVertexGraph, ys, hsndY] using htail
      exact (hxyReach.trans hyz).symm
  refine
    { preconnected := ?_
      nonempty := ⟨xs⟩ }
  intro u v
  exact (htoX u).trans (htoX v).symm

/-- Deleting `r` removes exactly the edges incident with `r`. -/
theorem edgeCount_deleteVertex
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    edgeCount (deleteVertexGraph G r) =
      edgeCount G - vertexDegree G r := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : DecidableRel (deleteVertexGraph G r).Adj :=
    Classical.decRel _
  have hs :
      ({v : V | v ≠ r} : Set V) = {r}ᶜ := by
    ext v
    simp [ne_eq]
  let e :
      {v : V // v ≠ r} ≃ ({r}ᶜ : Set V) :=
    Equiv.setCongr hs
  let ge :
      G.induce {v : V | v ≠ r} ≃g
        G.induce ({r}ᶜ : Set V) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change
          G.Adj (e u).1 (e v).1 ↔
            G.Adj u.1 v.1
        rw [show e u = ⟨u.1, by
              rw [← hs]
              exact u.2⟩ from
            Equiv.setCongr_apply hs u,
          show e v = ⟨v.1, by
              rw [← hs]
              exact v.2⟩ from
            Equiv.setCongr_apply hs v] }
  rw [edgeCount_eq_card_edgeFinset,
    edgeCount_eq_card_edgeFinset,
    vertexDegree_eq_degree]
  change
    (G.induce {v : V | v ≠ r}).edgeFinset.card =
      G.edgeFinset.card - G.degree r
  calc
    (G.induce {v : V | v ≠ r}).edgeFinset.card =
        (G.induce ({r}ᶜ : Set V)).edgeFinset.card := by
      have hcount := edgeCount_iso ge
      simpa only [edgeCount_eq_card_edgeFinset] using
        hcount.symm
    _ = (G.deleteIncidenceSet r).edgeFinset.card :=
      G.card_edgeFinset_induce_compl_singleton r
    _ = G.edgeFinset.card - G.degree r :=
      G.card_edgeFinset_deleteIncidenceSet r

/--
If `rx` is an edge, deleting `r` removes exactly one neighbor from `x`.
-/
theorem vertexDegree_deleteVertex_add_one_of_adj
    [Finite V] {G : SimpleGraph V} {r x : V}
    (hrx : G.Adj r x) :
    vertexDegree (deleteVertexGraph G r)
        (⟨x, hrx.ne.symm⟩ : AwayFrom r) + 1 =
      vertexDegree G x := by
  let xs : AwayFrom r := ⟨x, hrx.ne.symm⟩
  let S :=
    (deleteVertexGraph G r).neighborSet xs
  have himage :
      Subtype.val '' S =
        G.neighborSet x \ {r} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, by
        intro hmem
        exact w.property
          (by
            simpa only [Set.mem_singleton_iff] using
              hmem)⟩
    · rintro ⟨hxz, hzr⟩
      let w : AwayFrom r :=
        ⟨z, by simpa using hzr⟩
      exact ⟨w, by
        change G.Adj x z
        exact hxz, rfl⟩
  have himageCard :
      (Subtype.val '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective _
      Subtype.val_injective
  unfold vertexDegree
  change S.ncard + 1 =
    (G.neighborSet x).ncard
  rw [← himageCard, himage]
  exact Set.ncard_diff_singleton_add_one hrx.symm

/-- Vertex deletion preserves the subcubic degree bound. -/
theorem IsSubcubic.deleteVertex
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsSubcubic G) (r : V) :
    IsSubcubic (deleteVertexGraph G r) := by
  intro v
  have hle :
      vertexDegree (deleteVertexGraph G r) v ≤
        vertexDegree G v.1 := by
    unfold vertexDegree
    apply Set.ncard_le_ncard_of_injOn
        (fun w : AwayFrom r ↦ w.1)
    · intro w hw
      change G.Adj v.1 w.1
      exact hw
    · exact Set.injOn_of_injective
        Subtype.val_injective
  exact hle.trans (hG v.1)

/-- Map a UR matching of `G-r` into `G`; it necessarily avoids `r`. -/
def URMatching.fromDeleteVertex
    {G : SimpleGraph V} {r : V}
    (M : URMatching (deleteVertexGraph G r)) :
    RootAvoidingURMatching G r := by
  let f := deleteVertexEmbedding G r
  let Nsub : G.Subgraph := M.1.map f.toHom
  have hNur : IsUniquelyRestricted Nsub :=
    M.2.map_embedding f
  refine ⟨⟨Nsub, hNur⟩, ?_⟩
  intro hr
  change r ∈ (M.1.map f.toHom).verts at hr
  obtain ⟨v, -, hvr⟩ := hr
  exact v.property hvr

/-- Restrict a root-avoiding UR matching to the induced graph `G-r`. -/
def RootAvoidingURMatching.toDeleteVertex
    {G : SimpleGraph V} {r : V}
    (M : RootAvoidingURMatching G r) :
    URMatching (deleteVertexGraph G r) := by
  let f := deleteVertexEmbedding G r
  have hrange : M.1.1.verts ⊆ Set.range f := by
    intro v hv
    refine ⟨⟨v, ?_⟩, rfl⟩
    intro hvr
    subst v
    exact M.2 hv
  exact
    ⟨M.1.1.comap f.toHom,
      M.1.2.comap_embedding f hrange⟩

theorem URMatching.card_fromDeleteVertex
    [Finite V] {G : SimpleGraph V} {r : V}
    (M : URMatching (deleteVertexGraph G r)) :
    (M.fromDeleteVertex :
      RootAvoidingURMatching G r).card = M.card := by
  simpa [URMatching.fromDeleteVertex,
    RootAvoidingURMatching.card] using
    M.card_map_embedding (deleteVertexEmbedding G r)

theorem RootAvoidingURMatching.card_toDeleteVertex
    [Finite V] {G : SimpleGraph V} {r : V}
    (M : RootAvoidingURMatching G r) :
    M.toDeleteVertex.card = M.card := by
  let f := deleteVertexEmbedding G r
  have hrange : M.1.1.verts ⊆ Set.range f := by
    intro v hv
    refine ⟨⟨v, ?_⟩, rfl⟩
    intro hvr
    subst v
    exact M.2 hv
  have hmap :
      (M.1.1.comap f.toHom).map f.toHom = M.1.1 :=
    URBridge.Subgraph.map_comap_embedding_eq
      M.1.1 f hrange
  have hcard :=
    URMatching.card_map_embedding M.toDeleteVertex f
  change
    ((M.1.1.comap f.toHom).map f.toHom).edgeSet.ncard =
      (M.1.1.comap f.toHom).edgeSet.ncard at hcard
  rw [hmap] at hcard
  exact hcard.symm

/--
Equation (3.1): the root-avoiding optimum is precisely the UR matching
number of the induced vertex-deleted graph.
-/
theorem cUR_eq_nuUR_deleteVertex
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    cUR G r = nuUR (deleteVertexGraph G r) := by
  apply Nat.le_antisymm
  · obtain ⟨M, hM⟩ :=
      exists_rootAvoidingURMatching_card_eq_cUR G r
    calc
      cUR G r = M.card := hM.symm
      _ = M.toDeleteVertex.card :=
        M.card_toDeleteVertex.symm
      _ ≤ nuUR (deleteVertexGraph G r) :=
        M.toDeleteVertex.card_le_nuUR
  · obtain ⟨M, hM⟩ :=
      exists_URMatching_card_eq_nuUR
        (deleteVertexGraph G r)
    calc
      nuUR (deleteVertexGraph G r) = M.card := hM.symm
      _ = M.fromDeleteVertex.card :=
        M.card_fromDeleteVertex.symm
      _ ≤ cUR G r :=
        M.fromDeleteVertex.card_le_cUR

/--
Two matchings covering the same vertices must make the same decision on
every bridge.  Otherwise their symmetric difference would contain a cycle
through that bridge.
-/
theorem matching_adj_iff_of_isBridge
    [Finite V] {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching)
    (hverts : M.verts = N.verts) {u v : V}
    (hbridge : G.IsBridge s(u, v)) :
    M.Adj u v ↔ N.Adj u v := by
  have aux :
      ∀ {A C : G.Subgraph},
        A.IsMatching →
        C.IsMatching →
        A.verts = C.verts →
        A.Adj u v →
        C.Adj u v := by
    intro A C hA hC hAC hAuv
    by_contra hCuv
    let D : SimpleGraph V := A.spanningCoe ∆ C.spanningCoe
    have hDuv : D.Adj u v := by
      simp [D, symmDiff_def, hAuv, hCuv]
    have hDcycles : D.IsCycles := by
      simpa [D] using matching_symmDiff_isCycles hA hC hAC
    have hDG : D ≤ G := by
      exact le_trans symmDiff_le_sup
        (sup_le A.spanningCoe_le C.spanningCoe_le)
    obtain ⟨x, p, hpcycle, hpe⟩ :=
      SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
        ⟨hDuv, hDcycles.reachable_deleteEdges hDuv⟩
    have hpG : (p.mapLe hDG).IsCycle := hpcycle.mapLe hDG
    have hpeG : s(u, v) ∈ (p.mapLe hDG).edges := by
      simpa using hpe
    exact
      (G.isBridge_iff_adj_and_forall_cycle_notMem.mp hbridge).2
        (p.mapLe hDG) hpG hpeG
  exact ⟨aux hM hN hverts, aux hN hM hverts.symm⟩

/--
Restriction of a matching to the edges whose two endpoints are in one part.
The vertex set is reset to the actual support, avoiding isolated vertices
created by ordinary `Subgraph.induce`.
-/
def withinPart {G : SimpleGraph V} {ι : Type*}
    (M : G.Subgraph) (part : V → ι) (i : ι) : G.Subgraph where
  verts :=
    {v | part v = i ∧ ∃ w, part w = i ∧ M.Adj v w}
  Adj u v :=
    part u = i ∧ part v = i ∧ M.Adj u v
  adj_sub h := M.adj_sub h.2.2
  edge_vert := by
    intro u v h
    exact ⟨h.1, v, h.2.1, h.2.2⟩
  symm _ _ h := ⟨h.2.1, h.1, M.symm h.2.2⟩

@[simp]
theorem mem_verts_withinPart
    {G : SimpleGraph V} {ι : Type*}
    (M : G.Subgraph) (part : V → ι) (i : ι) (v : V) :
    v ∈ (withinPart M part i).verts ↔
      part v = i ∧ ∃ w, part w = i ∧ M.Adj v w :=
  Iff.rfl

@[simp]
theorem adj_withinPart
    {G : SimpleGraph V} {ι : Type*}
    (M : G.Subgraph) (part : V → ι) (i : ι) (u v : V) :
    (withinPart M part i).Adj u v ↔
      part u = i ∧ part v = i ∧ M.Adj u v :=
  Iff.rfl

theorem isMatching_withinPart
    {G : SimpleGraph V} {ι : Type*}
    {M : G.Subgraph} (hM : M.IsMatching)
    (part : V → ι) (i : ι) :
    (withinPart M part i).IsMatching := by
  intro v hv
  rcases hv with ⟨hvi, w, hwi, hvw⟩
  refine ⟨w, ⟨⟨hvi, hwi, hvw⟩, ?_⟩⟩
  intro y hy
  exact hM.eq_of_adj_left hy.2.2 hvw

theorem withinPart_le
    {G : SimpleGraph V} {ι : Type*}
    (M : G.Subgraph) (part : V → ι) (i : ι) :
    withinPart M part i ≤ M := by
  constructor
  · rintro v ⟨-, w, -, hvw⟩
    exact M.edge_vert hvw
  · intro u v huv
    exact huv.2.2

/--
Restriction to one part preserves unique restrictedness.  This was only
asserted informally in the uploaded proof; it now follows from the
alternating-cycle characterization and the submatching theorem.
-/
theorem isUR_withinPart
    [Finite V] {G : SimpleGraph V} {ι : Type*}
    {M : G.Subgraph} (hM : IsUniquelyRestricted M)
    (part : V → ι) (i : ι) :
    IsUniquelyRestricted (withinPart M part i) :=
  hM.of_le (withinPart_le M part i)
    (isMatching_withinPart hM.1 part i)

/--
Observation 2.1 in a form suitable for reuse.

`part` labels the constituent subgraphs.  Every edge crossing between two
labels must be a bridge, and the within-part restrictions must be uniquely
restricted.  Under precisely those hypotheses, their assembled matching is
uniquely restricted.
-/
theorem isUR_of_bridge_partition
    [Finite V] {G : SimpleGraph V} {ι : Type*}
    {M : G.Subgraph} (part : V → ι)
    (hM : M.IsMatching)
    (hcross :
      ∀ ⦃u v⦄, G.Adj u v → part u ≠ part v → G.IsBridge s(u, v))
    (hlocal :
      ∀ i, IsUniquelyRestricted (withinPart M part i)) :
    IsUniquelyRestricted M := by
  refine ⟨hM, ?_⟩
  intro N hN hverts
  have hbridgeAgreement :
      ∀ ⦃u v⦄, G.IsBridge s(u, v) → (N.Adj u v ↔ M.Adj u v) := by
    intro u v hb
    exact matching_adj_iff_of_isBridge hN hM hverts hb
  have hwithinVerts :
      ∀ i, (withinPart N part i).verts =
        (withinPart M part i).verts := by
    intro i
    ext v
    constructor
    · rintro ⟨hvi, w, hwi, hNvw⟩
      have hvM : v ∈ M.verts := by
        rw [← hverts]
        exact N.edge_vert hNvw
      obtain ⟨z, hMvz, -⟩ := hM hvM
      have hzi : part z = i := by
        by_contra hzi
        have hpvz : part v ≠ part z := by
          intro hvz
          exact hzi (hvz.symm.trans hvi)
        have hb : G.IsBridge s(v, z) :=
          hcross (M.adj_sub hMvz) hpvz
        have hNvz : N.Adj v z := (hbridgeAgreement hb).2 hMvz
        have hwz : w = z := hN.eq_of_adj_left hNvw hNvz
        apply hzi
        rw [← hwz]
        exact hwi
      exact ⟨hvi, z, hzi, hMvz⟩
    · rintro ⟨hvi, w, hwi, hMvw⟩
      have hvN : v ∈ N.verts := by
        rw [hverts]
        exact M.edge_vert hMvw
      obtain ⟨z, hNvz, -⟩ := hN hvN
      have hzi : part z = i := by
        by_contra hzi
        have hpvz : part v ≠ part z := by
          intro hvz
          exact hzi (hvz.symm.trans hvi)
        have hb : G.IsBridge s(v, z) :=
          hcross (N.adj_sub hNvz) hpvz
        have hMvz : M.Adj v z := (hbridgeAgreement hb).1 hNvz
        have hwz : w = z := hM.eq_of_adj_left hMvw hMvz
        apply hzi
        rw [← hwz]
        exact hwi
      exact ⟨hvi, z, hzi, hNvz⟩
  have hwithin :
      ∀ i, withinPart N part i = withinPart M part i := by
    intro i
    exact (hlocal i).2
      (withinPart N part i)
      (isMatching_withinPart hN part i)
      (hwithinVerts i)
  ext u v
  · simpa using congrArg (fun s : Set V ↦ u ∈ s) hverts
  · by_cases hpart : part u = part v
    · have hNuv_to : N.Adj u v → M.Adj u v := by
        intro hNuv
        have h :
            (withinPart N part (part u)).Adj u v :=
          ⟨rfl, hpart.symm, hNuv⟩
        rw [hwithin (part u)] at h
        exact h.2.2
      have hMuv_to : M.Adj u v → N.Adj u v := by
        intro hMuv
        have h :
            (withinPart M part (part u)).Adj u v :=
          ⟨rfl, hpart.symm, hMuv⟩
        rw [← hwithin (part u)] at h
        exact h.2.2
      exact ⟨hNuv_to, hMuv_to⟩
    · by_cases hGuv : G.Adj u v
      · exact hbridgeAgreement (hcross hGuv hpart)
      · exact ⟨fun h ↦ (hGuv (N.adj_sub h)).elim,
          fun h ↦ (hGuv (M.adj_sub h)).elim⟩

/-! ## Canonical assembly of a core and rooted branches -/

namespace StarAssembly

universe v w

variable {C : Type u} {I : Type v} {X : I → Type w}

/-- The canonical embedding of the central graph. -/
def coreEmbedding :
    C ↪ C ⊕ (Σ i, X i) :=
  Function.Embedding.inl

/-- The canonical embedding of branch `i`. -/
def branchEmbedding (i : I) :
    X i ↪ C ⊕ (Σ i, X i) :=
  (Function.Embedding.sigmaMk i).trans
    Function.Embedding.inr

/--
Attach every graph `R i` to `H` by the single edge
`attach i -- root i`.  The use of a dependent sum allows branches to have
different vertex types and sizes.
-/
def graph
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C) :
    SimpleGraph (C ⊕ (Σ i, X i)) :=
  H.map coreEmbedding ⊔
    (⨆ i, (R i).map (branchEmbedding i)) ⊔
    (⨆ i, SimpleGraph.edge
      (Sum.inl (attach i))
      (Sum.inr ⟨i, root i⟩))

@[simp]
theorem graph_core_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (u v : C) :
    (graph H R root attach).Adj
        (Sum.inl u) (Sum.inl v) ↔
      H.Adj u v := by
  simp [graph, coreEmbedding, branchEmbedding,
    SimpleGraph.edge_adj]

@[simp]
theorem graph_branch_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) (u v : X i) :
    (graph H R root attach).Adj
        (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩) ↔
      (R i).Adj u v := by
  simp [graph, coreEmbedding, branchEmbedding,
    SimpleGraph.edge_adj]
  constructor
  · rintro ⟨j, u', v', huv, ⟨hji, hu⟩, -, hv⟩
    subst j
    cases hu
    cases hv
    exact huv
  · intro huv
    exact ⟨i, u, v, huv, ⟨rfl, HEq.rfl⟩,
      rfl, HEq.rfl⟩

@[simp]
theorem graph_core_branch_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (u : C) (i : I) (v : X i) :
    (graph H R root attach).Adj
        (Sum.inl u) (Sum.inr ⟨i, v⟩) ↔
      u = attach i ∧ v = root i := by
  simp [graph, coreEmbedding, branchEmbedding,
    SimpleGraph.edge_adj]

@[simp]
theorem graph_branch_core_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) (v : X i) (u : C) :
    (graph H R root attach).Adj
        (Sum.inr ⟨i, v⟩) (Sum.inl u) ↔
      u = attach i ∧ v = root i := by
  rw [(graph H R root attach).adj_comm]
  exact graph_core_branch_adj H R root attach u i v

theorem graph_distinct_branch_not_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    {i j : I} (hij : i ≠ j) (u : X i) (v : X j) :
    ¬ (graph H R root attach).Adj
        (Sum.inr ⟨i, u⟩) (Sum.inr ⟨j, v⟩) := by
  simp [graph, coreEmbedding, branchEmbedding,
    SimpleGraph.edge_adj, hij]
  intro x x₁ x₂ _ hxi _ hxj _
  exact hij (hxi.symm.trans hxj)

/--
If every edge crossing a vertex cut is the same edge, every walk crossing
that cut contains the edge.
-/
theorem edge_mem_walk_of_crossing
    {Y : Type*} {G : SimpleGraph Y}
    (side : Y → Prop) [DecidablePred side]
    (e : Sym2 Y)
    (hcross :
      ∀ ⦃x y⦄, G.Adj x y →
        side x → ¬ side y → s(x, y) = e)
    {u v : Y} (hu : side u) (hv : ¬ side v)
    (p : G.Walk u v) :
    e ∈ p.edges := by
  induction p with
  | nil =>
      exact (hv hu).elim
  | @cons u w v huw p ih =>
      by_cases hw : side w
      · simp only [Walk.edges_cons, List.mem_cons]
        exact Or.inr (ih hw hv)
      · simp only [Walk.edges_cons, List.mem_cons]
        exact Or.inl (hcross huw hu hw).symm

/-- The cut criterion used to certify every attachment edge as a bridge. -/
theorem isBridge_of_crossing
    {Y : Type*} {G : SimpleGraph Y}
    (side : Y → Prop) [DecidablePred side]
    {u v : Y} (huv : G.Adj u v)
    (hu : side u) (hv : ¬ side v)
    (hcross :
      ∀ ⦃x y⦄, G.Adj x y →
        side x → ¬ side y → s(x, y) = s(u, v)) :
    G.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  refine ⟨huv, ?_⟩
  rintro ⟨p⟩
  let q : G.Walk u v :=
    p.mapLe (G.deleteEdges_le _)
  have he :=
    edge_mem_walk_of_crossing side s(u, v)
      hcross hu hv q
  have hep : s(u, v) ∈ p.edges := by
    simpa [q] using he
  have hdeleted :=
    p.edges_subset_edgeSet hep
  exact hdeleted.2 (by simp [huv.ne])

/-- Membership in the vertex set belonging to branch `i`. -/
def branchSide (i : I) :
    C ⊕ (Σ j, X j) → Prop
  | Sum.inl _ => False
  | Sum.inr z => z.1 = i

/-- Every canonical attachment edge is a bridge in the assembled graph. -/
theorem attachment_isBridge
    [DecidableEq I]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) :
    (graph H R root attach).IsBridge
      s(Sum.inl (attach i),
        Sum.inr ⟨i, root i⟩) := by
  classical
  let G := graph H R root attach
  let u : C ⊕ (Σ j, X j) :=
    Sum.inr ⟨i, root i⟩
  let v : C ⊕ (Σ j, X j) :=
    Sum.inl (attach i)
  have huv : G.Adj u v := by
    simp [G, u, v]
  rw [show
    s(Sum.inl (attach i), Sum.inr ⟨i, root i⟩) =
      s(u, v) by simp [u, v]]
  apply isBridge_of_crossing
    (G := G) (branchSide i) huv
  · simp [branchSide, u]
  · simp [branchSide, v]
  · intro x y hxy hx hy
    cases hxdef : x with
    | inl c =>
        simp [branchSide, hxdef] at hx
    | inr z =>
        obtain ⟨j, xj⟩ := z
        have hji : j = i := by
          simpa [branchSide, hxdef] using hx
        subst j
        cases hydef : y with
        | inl c =>
            have hc :
                c = attach i ∧ xj = root i := by
              simpa [G, hxdef, hydef] using hxy
            rcases hc with ⟨rfl, rfl⟩
            simp [u, v]
        | inr z =>
            obtain ⟨j, yj⟩ := z
            by_cases hji : j = i
            · subst j
              exact (hy (by
                simp [branchSide, hydef])).elim
            · exact
                (graph_distinct_branch_not_adj
                  H R root attach (Ne.symm hji) xj yj
                  (by simpa [G, hxdef, hydef] using
                    hxy)).elim

/-- The central graph maps homomorphically into the assembly. -/
def coreHom
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C) :
    H →g graph H R root attach where
  toFun := Sum.inl
  map_rel' := by
    intro u v huv
    simpa using huv

/-- Each branch maps homomorphically into the assembly. -/
def branchHom
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) :
    R i →g graph H R root attach where
  toFun := fun x ↦ Sum.inr ⟨i, x⟩
  map_rel' := by
    intro u v huv
    simpa using huv

/-- A connected core with connected branches has connected assembly. -/
theorem connected
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (hH : H.Connected)
    (hR : ∀ i, (R i).Connected) :
    (graph H R root attach).Connected := by
  obtain ⟨c₀⟩ := hH.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl c₀, ?_⟩
  intro z
  cases z with
  | inl c =>
      exact (hH.preconnected c₀ c).map
        (coreHom H R root attach)
  | inr z =>
      obtain ⟨i, x⟩ := z
      have hcore :
          (graph H R root attach).Reachable
            (Sum.inl c₀) (Sum.inl (attach i)) :=
        (hH.preconnected c₀ (attach i)).map
          (coreHom H R root attach)
      have hedge :
          (graph H R root attach).Reachable
            (Sum.inl (attach i))
            (Sum.inr ⟨i, root i⟩) := by
        have hadj :
            (graph H R root attach).Adj
              (Sum.inl (attach i))
              (Sum.inr ⟨i, root i⟩) := by
          simp
        exact hadj.reachable
      have hbranch :
          (graph H R root attach).Reachable
            (Sum.inr ⟨i, root i⟩)
            (Sum.inr ⟨i, x⟩) :=
        ((hR i).preconnected (root i) x).map
          (branchHom H R root attach i)
      exact (hcore.trans hedge).trans hbranch

end StarAssembly

/-! ## Exact compression and lifting interfaces -/

/--
The data that must be built for equation (2).

`encode` is the upper-bound map from a branch matching to its auxiliary
matching; `decode` is the lower-bound construction in the other direction.
Both maps return bundled uniquely restricted matchings, so preservation of
the matching and UR properties cannot be omitted.
-/
structure URCompression
    {W : Type*}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (R : SimpleGraph V) (J : SimpleGraph W) where
  base : ℕ
  encode : URMatching R → URMatching J
  decode : URMatching J → URMatching R
  encode_bound : ∀ M, M.card ≤ base + (encode M).card
  decode_bound : ∀ N, base + N.card ≤ (decode N).card

/--
Equation (2), proved as two inequalities from the two matching maps rather
than assumed as a numerical identity.
-/
theorem URCompression.nuUR_eq
    {W : Type*}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {R : SimpleGraph V} {J : SimpleGraph W}
    (C : URCompression R J) :
    nuUR R = C.base + nuUR J := by
  apply Nat.le_antisymm
  · obtain ⟨M, hM⟩ := exists_URMatching_card_eq_nuUR R
    calc
      nuUR R = M.card := hM.symm
      _ ≤ C.base + (C.encode M).card := C.encode_bound M
      _ ≤ C.base + nuUR J :=
        Nat.add_le_add_left (C.encode M).card_le_nuUR C.base
  · obtain ⟨N, hN⟩ := exists_URMatching_card_eq_nuUR J
    calc
      C.base + nuUR J = C.base + N.card := by rw [hN]
      _ ≤ (C.decode N).card := C.decode_bound N
      _ ≤ nuUR R := (C.decode N).card_le_nuUR

/--
The data needed by equation (6).  A lift is an actual function into bundled
UR matchings of `G`, together with the exact branch contribution.
-/
structure URLift
    {W : Type*}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (Bstar : SimpleGraph W) where
  branchContribution : ℕ
  lift : URMatching Bstar → URMatching G
  card_bound :
    ∀ M, branchContribution + M.card ≤ (lift M).card

/-- Equation (6), after the concrete lifting function has been built. -/
theorem URLift.nuUR_lower_bound
    {W : Type*}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {Bstar : SimpleGraph W}
    (L : URLift G Bstar) :
    L.branchContribution + nuUR Bstar ≤ nuUR G := by
  obtain ⟨M, hM⟩ := exists_URMatching_card_eq_nuUR Bstar
  calc
    L.branchContribution + nuUR Bstar =
        L.branchContribution + M.card := by rw [hM]
    _ ≤ (L.lift M).card := L.card_bound M
    _ ≤ nuUR G := (L.lift M).card_le_nuUR

/-! ## Arithmetic kernels used after the graph decomposition -/

namespace Arithmetic

/-- The `H = {r}` case with two rigid children. -/
theorem singleton_root_two_rigid
    {a₁ a₂ w₁ w₂ a w : ℕ}
    (ha : a = a₁ + a₂)
    (hw : w = w₁ + w₂ + 2)
    (h₁ : w₁ + 3 ≤ 6 * a₁)
    (h₂ : w₂ + 3 ≤ 6 * a₂) :
    w ≤ 6 * a := by
  omega

/-- The `H = {r}` case when at least one child is flexible. -/
theorem singleton_root_has_flexible
    {a₁ a₂ w₁ w₂ a w : ℕ}
    (ha : a = a₁ + a₂ + 1)
    (hw : w = w₁ + w₂ + 2)
    (h₁ : w₁ ≤ 6 * a₁)
    (h₂ : w₂ ≤ 6 * a₂) :
    w + 3 ≤ 6 * a := by
  omega

/--
The flexible nontrivial-root-block calculation following equations
(3.8)--(3.10).
-/
theorem nontrivial_flexible
    {A x mH childWeight rigid flexible a w : ℕ}
    (ha : a = A + x)
    (hw : w = mH + 2 + childWeight)
    (hchildren : childWeight + 3 * rigid ≤ 6 * A)
    (haux : mH + 2 * flexible ≤ 6 * x)
    (hnonempty : 1 ≤ rigid + flexible) :
    w ≤ 6 * a := by
  by_cases ht : flexible = 0
  · have hs : 1 ≤ rigid := by omega
    omega
  · have ht' : 1 ≤ flexible := by omega
    omega

/--
The rigid nontrivial-root-block calculation following equations
(3.8), (3.9), (3.11), and (3.12).
-/
theorem nontrivial_rigid
    {A y mH childWeight rigid flexible a w : ℕ}
    (ha : a = A + (y + 1))
    (hw : w = mH + 2 + childWeight)
    (hchildren : childWeight + 3 * rigid ≤ 6 * A)
    (hauxDeleted : mH + 2 * flexible ≤ 6 * y + 2)
    (hnonempty : 1 ≤ rigid + flexible) :
    w + 3 ≤ 6 * a := by
  omega

/-- Rounding used in the flexible bridge-free base case. -/
theorem base_flexible_rounding {a m : ℕ}
    (hmod : m % 6 = 1 ∨ m % 6 = 4)
    (h : m ≤ 6 * a) :
    m + 2 ≤ 6 * a := by
  omega

/-- Rounding used in the rigid bridge-free base case. -/
theorem base_rigid_rounding {a m : ℕ}
    (hmod : m % 6 = 1 ∨ m % 6 = 4)
    (h : m - 2 ≤ 6 * (a - 1))
    (ha : 1 ≤ a) :
    m + 5 ≤ 6 * a := by
  omega

/-- The final combination of (4.2)--(4.4), or (4.6)--(4.8). -/
theorem final_assembly
    {nu sumA mB b₀ flexible rigid total : ℕ}
    (hlift : 6 * sumA + mB + b₀ + flexible ≤ 6 * nu)
    (hcount : total ≤ mB + b₀ + 6 * sumA - 3 * rigid) :
    total ≤ 6 * nu := by
  omega

end Arithmetic

/-! ## The bridge-free rooted-branch base case -/

theorem RootedBranch.deleteVertex_not_isK33
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) :
    ¬ IsK33 (deleteVertexGraph R.graph R.root) := by
  classical
  obtain ⟨x, y, -, hneighbors⟩ :=
    Set.ncard_eq_two.mp R.root_degree
  have hrx : R.graph.Adj R.root x := by
    rw [← SimpleGraph.mem_neighborSet, hneighbors]
    simp
  have hxdeg :
      vertexDegree (deleteVertexGraph R.graph R.root)
          (⟨x, hrx.ne.symm⟩ : AwayFrom R.root) +
          1 =
        vertexDegree R.graph x :=
    vertexDegree_deleteVertex_add_one_of_adj hrx
  have hxne : x ≠ R.root := hrx.ne.symm
  have hxthree : vertexDegree R.graph x = 3 :=
    R.other_degree x hxne
  apply not_isK33_of_vertexDegree_le_two
    (v := (⟨x, hxne⟩ : AwayFrom R.root))
  omega

/--
Case 3 of Lemma 3.1, flexible state.  All graph hypotheses needed by
Theorem 3 and the modular rounding are discharged here.
-/
theorem RootedBranch.bridgeFree_flexible_bound
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V))
    (hnobridge : ∀ e, ¬ R.graph.IsBridge e)
    (_hflex : IsFlexible R.graph R.root) :
    R.weight ≤ 6 * R.a := by
  have hfhr :=
    fhr_good_bridge_bound R.graph
      R.connected R.isSubcubic R.not_isK33
  have hedge :
      edgeCount R.graph ≤ 6 * R.a := by
    change edgeCount R.graph ≤ 6 * nuUR R.graph
    omega
  have hround :
      edgeCount R.graph + 2 ≤ 6 * R.a :=
    Arithmetic.base_flexible_rounding
      R.edgeCount_mod_six hedge
  have hb :
      bridgeCount R.graph = 0 :=
    bridgeCount_eq_zero_of_no_bridge R.graph hnobridge
  simpa [RootedBranch.weight, hb] using hround

/--
Case 3 of Lemma 3.1, rigid state.  The FHR theorem is applied to the
connected induced graph `R-r`; the exact root-deletion matching and edge
counts above turn its conclusion into the required sharp bound.
-/
theorem RootedBranch.bridgeFree_rigid_bound
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V))
    (hnobridge : ∀ e, ¬ R.graph.IsBridge e)
    (hrigid : IsRigid R.graph R.root) :
    R.weight + 3 ≤ 6 * R.a := by
  let D := deleteVertexGraph R.graph R.root
  have hDconn : D.Connected := by
    exact connected_deleteVertex_of_degree_two_of_no_bridge
      R.graph R.root R.connected R.root_degree hnobridge
  have hDsub : IsSubcubic D :=
    R.isSubcubic.deleteVertex R.root
  have hDne : ¬ IsK33 D :=
    R.deleteVertex_not_isK33
  have hfhr :=
    fhr_good_bridge_bound D hDconn hDsub hDne
  have hDedge :
      edgeCount D ≤ 6 * nuUR D := by
    omega
  have hrigidEq : R.a = R.c + 1 := by
    simpa [RootedBranch.a, RootedBranch.c,
      IsRigid] using hrigid
  have ha : 1 ≤ R.a := by omega
  have hdeleted :
      edgeCount R.graph - 2 ≤
        6 * (R.a - 1) := by
    have hm :
        edgeCount D =
          edgeCount R.graph - 2 := by
      simpa [D, R.root_degree] using
        edgeCount_deleteVertex R.graph R.root
    have hnu :
        nuUR D = R.c := by
      simpa [D, RootedBranch.c] using
        (cUR_eq_nuUR_deleteVertex
          R.graph R.root).symm
    rw [hm, hnu] at hDedge
    omega
  have hround :
      edgeCount R.graph + 5 ≤ 6 * R.a :=
    Arithmetic.base_rigid_rounding
      R.edgeCount_mod_six hdeleted ha
  have hb :
      bridgeCount R.graph = 0 :=
    bridgeCount_eq_zero_of_no_bridge R.graph hnobridge
  simp [RootedBranch.weight, hb] at *
  omega

end URBridge
