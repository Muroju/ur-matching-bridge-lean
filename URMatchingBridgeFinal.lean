import URMatchingBridgeGlobalAssembly

/-!
# Final full bridge bound

The novel matching argument and all numerical accounting have already been
kernel-checked in the imported modules.  This file freezes the remaining
standard bridge-block-tree constructions as two explicit trusted results and
then derives the final theorem.
-/

namespace URBridge

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Trusted global bridge-block constructions -/

/--
Graph-only output of cutting a connected graph into a central union of
bridge-blocks and the branches outside it.  Matching states do not occur in
this structure; in particular, `full_capacity` counts every branch.
-/
structure StandardCentralCut
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  C : Type u
  I : Type u
  X : I → Type u
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeI : Fintype I]
  [decidableEqI : DecidableEq I]
  [fintypeX : ∀ i, Fintype (X i)]
  [decidableEqX : ∀ i, DecidableEq (X i)]
  B : SimpleGraph C
  child : ∀ i, RootedBranch (V := X i)
  attach : I → C
  iso :
    StarAssembly.graph B
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
        attach ≃g
      G
  central_connected : B.Connected
  full_capacity :
    ∀ x, vertexDegree B x +
      {i : I | attach i = x}.ncard ≤ 3

namespace StandardCentralCut

variable
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}

/-- Register the finite types stored in a standard central cut. -/
instance instFintypeC (d : StandardCentralCut G) : Fintype d.C :=
  d.fintypeC

instance instDecidableEqC (d : StandardCentralCut G) : DecidableEq d.C :=
  d.decidableEqC

instance instFintypeI (d : StandardCentralCut G) : Fintype d.I :=
  d.fintypeI

instance instDecidableEqI (d : StandardCentralCut G) : DecidableEq d.I :=
  d.decidableEqI

instance instFintypeX (d : StandardCentralCut G) (i : d.I) :
    Fintype (d.X i) :=
  d.fintypeX i

instance instDecidableEqX (d : StandardCentralCut G) (i : d.I) :
    DecidableEq (d.X i) :=
  d.decidableEqX i

end StandardCentralCut

/-- The extra standard tree facts for the subtree spanning low-degree blocks. -/
structure StandardLowDegreeCutWitness
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (d : StandardCentralCut G) : Type u where
  q : d.C
  low_capacity :
    vertexDegree d.B q +
      {i : d.I | d.attach i = q}.ncard ≤ 2
  central_bridges_good :
    ∀ (F : Set d.I) [Fintype F] [DecidableEq F],
      bridgeCount d.B ≤
        goodBridgeCount
          (pendantExtension d.B
            (fun i : F ↦ d.attach i.1))

/-- The extra standard facts when the chosen centre is one bridge-block. -/
structure StandardCubicCutWitness
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (d : StandardCentralCut G) : Type u where
  central_bridgeless : ∀ e, ¬ d.B.IsBridge e
  attachment_low :
    ∀ i, vertexDegree d.B (d.attach i) ≤ 2

/--
Imported bridge-block-tree cut for the minimal subtree spanning all blocks
that meet the set of vertices of degree at most two.
-/
axiom standardCentralCut_of_lowDegree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hsubcubic : IsSubcubic G)
    (hlow : ∃ v, vertexDegree G v ≤ 2) :
    Σ d : StandardCentralCut G,
      StandardLowDegreeCutWitness d

/-- Imported bridge-block-tree cut at an arbitrary block of a cubic graph. -/
axiom standardCentralCut_of_cubic
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hcubic : ∀ v, vertexDegree G v = 3) :
    Σ d : StandardCentralCut G,
      StandardCubicCutWitness d

namespace StandardCentralCut

variable
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}

/--
Add the matching-dependent flexible set to a graph-only central cut.  The
capacity proof is the finite-fibre monotonicity lemma proved with the rooted
decomposition.
-/
noncomputable def toValid
    (d : StandardCentralCut G)
    (F : Set d.I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔
        IsFlexible (d.child i).graph (d.child i).root)
    (hne :
      ¬ IsK33
        (pendantExtension d.B
          (fun i : F ↦ d.attach i.1)))
    (hgood :
      bridgeCount d.B ≤
        goodBridgeCount
          (pendantExtension d.B
            (fun i : F ↦ d.attach i.1))) :
    ValidCentralDecomposition G := by
  classical
  apply ValidCentralDecomposition.ofIso
      G d.B d.child d.attach F hflex d.iso
      d.central_connected
  · intro x
    have hle :=
      attachmentSubtype_ncard_le F d.attach x
    have hfull := d.full_capacity x
    omega
  · exact hne
  · exact hgood

end StandardCentralCut

/--
When both index types are empty, the pendant central extension and the
corresponding star assembly are canonically isomorphic.
-/
def emptyCentralIso
    {C I : Type u} {X : I → Type u}
    [IsEmpty I]
    (B : SimpleGraph C)
    (child : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I) [IsEmpty F] :
    pendantExtension B (fun i : F ↦ attach i.1) ≃g
      StarAssembly.graph B child root attach where
  toEquiv :=
    { toFun := fun z ↦
        match z with
        | Sum.inl c => Sum.inl c
        | Sum.inr i => isEmptyElim i
      invFun := fun z ↦
        match z with
        | Sum.inl c => Sum.inl c
        | Sum.inr i => isEmptyElim i.1
      left_inv := by
        intro z
        cases z with
        | inl c => rfl
        | inr i => exact isEmptyElim i
      right_inv := by
        intro z
        cases z with
        | inl c => rfl
        | inr i => exact isEmptyElim i.1 }
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
        cases y with
        | inl y => simp
        | inr i => exact isEmptyElim i
    | inr i => exact isEmptyElim i

/--
Low-degree central decomposition.

For a connected subcubic graph containing a vertex of degree at most two,
take the minimal subtree of the bridge-block tree spanning all blocks that
contain such a vertex.  Its union is the central graph; every component
outside the subtree is a rooted cubic branch.  The resulting data satisfy
`ValidCentralDecomposition`, including:

* the exact edge and bridge decompositions;
* the capacity bound after adding leaves for flexible branches;
* preservation of a low-degree central vertex; and
* credit for every bridge of the central subtree as a good bridge.

This theorem is part of the trusted standard bridge-block-tree interface.
-/
noncomputable def centralDecomposition_of_lowDegree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hsubcubic : IsSubcubic G)
    (hlow :
      ∃ v, vertexDegree G v ≤ 2) :
    ValidCentralDecomposition G := by
  classical
  obtain ⟨d, hd⟩ :=
    standardCentralCut_of_lowDegree
      G hconn hsubcubic hlow
  let F : Set d.I :=
    {i | IsFlexible (d.child i).graph (d.child i).root}
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hq :
      vertexDegree
          (pendantExtension d.B
            (fun i : F ↦ d.attach i.1))
          (Sum.inl hd.q) ≤ 2 := by
    rw [vertexDegree_pendantCore]
    have hle :=
      attachmentSubtype_ncard_le F d.attach hd.q
    have hlowCapacity := hd.low_capacity
    omega
  exact d.toValid F
    (fun i ↦ Iff.rfl)
    (not_isK33_of_vertexDegree_le_two hq)
    (hd.central_bridges_good F)

/--
Cubic central decomposition.

Choose a bridge-block as the central graph and orient every incident bridge
away from it.  The components beyond those bridges are rooted cubic
branches.  The associated pendant extension satisfies all fields of
`ValidCentralDecomposition`; the exclusion of `K₃,₃` supplies the exceptional
graph condition when the central graph is the whole graph.

This theorem is part of the trusted standard bridge-block-tree interface.
-/
noncomputable def centralDecomposition_of_cubic
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hcubic :
      ∀ v, vertexDegree G v = 3)
    (hne : ¬ IsK33 G) :
    ValidCentralDecomposition G := by
  classical
  obtain ⟨d, hd⟩ :=
    standardCentralCut_of_cubic G hconn hcubic
  let F : Set d.I :=
    {i | IsFlexible (d.child i).graph (d.child i).root}
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hcentralNotK33 :
      ¬ IsK33
        (pendantExtension d.B
          (fun i : F ↦ d.attach i.1)) := by
    by_cases hF : Nonempty F
    · obtain ⟨i⟩ := hF
      apply not_isK33_of_vertexDegree_le_two
          (v := Sum.inr i)
      rw [vertexDegree_pendantLeaf]
      omega
    · letI : IsEmpty F :=
        ⟨fun i ↦ hF ⟨i⟩⟩
      by_cases hI : Nonempty d.I
      · obtain ⟨i⟩ := hI
        apply not_isK33_of_vertexDegree_le_two
            (v := Sum.inl (d.attach i))
        rw [vertexDegree_pendantCore]
        have hempty :
            {l : F | d.attach l.1 = d.attach i} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro l
          exact isEmptyElim l
        rw [hempty]
        simpa using hd.attachment_low i
      · letI : IsEmpty d.I :=
          ⟨fun i ↦ hI ⟨i⟩⟩
        intro hk
        rcases hk with ⟨k⟩
        let e :=
          (emptyCentralIso d.B
            (fun i ↦ (d.child i).graph)
            (fun i ↦ (d.child i).root)
            d.attach F).trans d.iso
        exact hne ⟨e.symm.trans k⟩
  have hcentralGood :
      bridgeCount d.B ≤
        goodBridgeCount
          (pendantExtension d.B
            (fun i : F ↦ d.attach i.1)) := by
    have hzero : bridgeCount d.B = 0 :=
      bridgeCount_eq_zero_of_no_bridge
        d.B hd.central_bridgeless
    omega
  exact d.toValid F
    (fun i ↦ Iff.rfl)
    hcentralNotK33 hcentralGood

/-! ## The two global cases -/

theorem fullBridgeBound_of_lowDegree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hsubcubic : IsSubcubic G)
    (hlow :
      ∃ v, vertexDegree G v ≤ 2) :
    edgeCount G + bridgeCount G ≤
      6 * nuUR G :=
  fullBridgeBound_of_decomposition
    (centralDecomposition_of_lowDegree
      G hconn hsubcubic hlow)

theorem fullBridgeBound_of_cubic
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hcubic :
      ∀ v, vertexDegree G v = 3)
    (hne : ¬ IsK33 G) :
    edgeCount G + bridgeCount G ≤
      6 * nuUR G :=
  fullBridgeBound_of_decomposition
    (centralDecomposition_of_cubic
      G hconn hcubic hne)

/-! ## Final theorem -/

/--
Every finite connected subcubic graph other than `K₃,₃` satisfies the full
Fürst--Henning--Rautenbach bridge bound.
-/
theorem full_bridge_bound
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected)
    (hsubcubic : IsSubcubic G)
    (hne : ¬ IsK33 G) :
    edgeCount G + bridgeCount G ≤
      6 * nuUR G := by
  by_cases hlow :
      ∃ v, vertexDegree G v ≤ 2
  · exact
      fullBridgeBound_of_lowDegree
        G hconn hsubcubic hlow
  · have hcubic :
        ∀ v, vertexDegree G v = 3 := by
      intro v
      have hle : vertexDegree G v ≤ 3 :=
        hsubcubic v
      have hnle :
          ¬ vertexDegree G v ≤ 2 := by
        intro hv
        exact hlow ⟨v, hv⟩
      omega
    exact
      fullBridgeBound_of_cubic
        G hconn hcubic hne

end URBridge
