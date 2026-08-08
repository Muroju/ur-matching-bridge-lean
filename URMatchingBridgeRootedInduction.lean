import URMatchingBridgeAccounting

/-!
# Rooted bridge-block induction

This module packages the three previously verified local cases into the
rooted-branch bound.  The bridge-block decomposition itself is isolated in
one explicit trusted interface, so that the new proof depends only on the
standard decomposition theorem and the already imported FHR bound.
-/

open scoped symmDiff

namespace URBridge

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Isomorphism transport -/

/--
Bridge count is invariant under graph isomorphism.

This is part of the trusted standard graph-theoretic interface.
-/
axiom bridgeCount_iso
    {W : Type u} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    bridgeCount H = bridgeCount G

/--
The root-avoiding uniquely restricted matching number is invariant under a
root-preserving graph isomorphism.
-/
theorem cUR_iso
    {W : Type u}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) :
    cUR H (e r) = cUR G r := by
  apply Nat.le_antisymm
  · obtain ⟨M, hM⟩ :=
      exists_rootAvoidingURMatching_card_eq_cUR
        H (e r)
    let N : RootAvoidingURMatching G r := by
      refine
        ⟨⟨M.1.1.map e.symm.toHom,
            M.1.2.map_embedding e.symm.toEmbedding⟩,
          ?_⟩
      intro hr
      change
        r ∈ (M.1.1.map e.symm.toHom).verts at hr
      obtain ⟨v, hv, hvr⟩ := hr
      apply M.2
      have hvroot : v = e r := by
        calc
          v = e (e.symm v) := (e.apply_symm_apply v).symm
          _ = e r := congrArg e hvr
      simpa [hvroot] using hv
    have hcard : N.card = M.card := by
      exact
        M.1.card_map_embedding e.symm.toEmbedding
    calc
      cUR H (e r) = M.card := hM.symm
      _ = N.card := hcard.symm
      _ ≤ cUR G r := N.card_le_cUR
  · obtain ⟨M, hM⟩ :=
      exists_rootAvoidingURMatching_card_eq_cUR G r
    let N : RootAvoidingURMatching H (e r) := by
      refine
        ⟨⟨M.1.1.map e.toHom,
            M.1.2.map_embedding e.toEmbedding⟩,
          ?_⟩
      intro hr
      change
        e r ∈ (M.1.1.map e.toHom).verts at hr
      obtain ⟨v, hv, hvr⟩ := hr
      apply M.2
      have hvroot : v = r :=
        e.injective hvr
      simpa [hvroot] using hv
    have hcard : N.card = M.card := by
      exact M.1.card_map_embedding e.toEmbedding
    calc
      cUR G r = M.card := hM.symm
      _ = N.card := hcard.symm
      _ ≤ cUR H (e r) := N.card_le_cUR

theorem isFlexible_iso
    {W : Type u}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) :
    IsFlexible H (e r) ↔ IsFlexible G r := by
  unfold IsFlexible
  rw [nuUR_iso e, cUR_iso e r]

theorem isRigid_iso
    {W : Type u}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) :
    IsRigid H (e r) ↔ IsRigid G r := by
  unfold IsRigid
  rw [nuUR_iso e, cUR_iso e r]

/-! ## The induction predicate -/

/-- The two sharp rooted-state inequalities for an arbitrary rooted graph. -/
def RootedGraphBound
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : Prop :=
  (IsFlexible G r →
      edgeCount G + bridgeCount G + 2 ≤
        6 * nuUR G) ∧
    (IsRigid G r →
      edgeCount G + bridgeCount G + 2 + 3 ≤
        6 * nuUR G)

def RootedBranchBound
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) : Prop :=
  (IsFlexible R.graph R.root →
      R.weight ≤ 6 * R.a) ∧
    (IsRigid R.graph R.root →
      R.weight + 3 ≤ 6 * R.a)

/-- Transport the paired rooted inequalities across a graph isomorphism. -/
theorem rootedGraphBound_iso
    {W : Type u}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V)
    (h : RootedGraphBound G r) :
    RootedGraphBound H (e r) := by
  constructor
  · intro hflex
    have hflexG : IsFlexible G r :=
      (isFlexible_iso e r).mp hflex
    have hbound := h.1 hflexG
    simpa [RootedGraphBound,
      edgeCount_iso e, bridgeCount_iso e,
      nuUR_iso e] using hbound
  · intro hrigid
    have hrigidG : IsRigid G r :=
      (isRigid_iso e r).mp hrigid
    have hbound := h.2 hrigidG
    simpa [RootedGraphBound,
      edgeCount_iso e, bridgeCount_iso e,
      nuUR_iso e] using hbound

/-- Convert a local exact-state conclusion into the paired implication form. -/
theorem rootedGraphBound_of_state_result
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V}
    (h :
      (IsFlexible G r ∧
          edgeCount G + bridgeCount G + 2 ≤
            6 * nuUR G) ∨
        (IsRigid G r ∧
          edgeCount G + bridgeCount G + 2 + 3 ≤
            6 * nuUR G)) :
    RootedGraphBound G r := by
  rcases h with ⟨hflex, hbound⟩ | ⟨hrigid, hbound⟩
  · constructor
    · intro _
      exact hbound
    · intro hrigid'
      exact
        (not_isFlexible_and_isRigid G r
          ⟨hflex, hrigid'⟩).elim
  · constructor
    · intro hflex'
      exact
        (not_isFlexible_and_isRigid G r
          ⟨hflex', hrigid⟩).elim
    · intro _
      exact hbound

/-- Transfer a canonical assembly result back to the original branch. -/
theorem rootedBranchBound_of_iso
    {W : Type u}
    [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (R : RootedBranch (V := W))
    {G : SimpleGraph V} {r : V}
    (e : G ≃g R.graph)
    (hroot : e r = R.root)
    (h : RootedGraphBound G r) :
    RootedBranchBound R := by
  have hmapped :
      RootedGraphBound R.graph (e r) :=
    rootedGraphBound_iso e r h
  simpa [RootedGraphBound, RootedBranchBound,
    RootedBranch.weight, RootedBranch.a,
    hroot] using hmapped

/-! ## Trusted bridge-block decomposition interface -/

structure SingletonRootDecomposition
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) where
  X : Fin 2 → Type u
  [fintypeX : ∀ i, Fintype (X i)]
  [decidableEqX : ∀ i, DecidableEq (X i)]
  child : ∀ i, RootedBranch (V := X i)
  iso :
    StarAssembly.singletonRootGraph
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root) ≃g
      R.graph
  map_root : iso (Sum.inl ()) = R.root
  child_lt :
    ∀ i, bridgeCount (child i).graph <
      bridgeCount R.graph

structure NontrivialRootDecomposition
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) where
  C : Type u
  I : Type u
  X : I → Type u
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeI : Fintype I]
  [decidableEqI : DecidableEq I]
  [nonemptyI : Nonempty I]
  [fintypeX : ∀ i, Fintype (X i)]
  [decidableEqX : ∀ i, DecidableEq (X i)]
  H : SimpleGraph C
  r : C
  child : ∀ i, RootedBranch (V := X i)
  attach : I → C
  F : Set I
  flexible_children :
    ∀ i, i ∈ F ↔
      IsFlexible (child i).graph (child i).root
  core_connected : H.Connected
  root_degree : vertexDegree H r = 2
  core_bridgeless : ∀ e, ¬ H.IsBridge e
  avoids_root :
    ∀ i : F, attach i.1 ≠ r
  capacity :
    ∀ x, vertexDegree H x +
      {i : F | attach i.1 = x}.ncard ≤ 3
  iso :
    StarAssembly.graph H
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
        attach ≃g
      R.graph
  map_root : iso (Sum.inl r) = R.root
  child_lt :
    ∀ i, bridgeCount (child i).graph <
      bridgeCount R.graph

inductive RootedBranchDecomposition
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) : Type (u + 1) where
  | bridgeFree
      (no_bridge : ∀ e, ¬ R.graph.IsBridge e)
  | singletonRoot
      (data : SingletonRootDecomposition R)
  | nontrivialRoot
      (data : NontrivialRootDecomposition R)

/--
The graph-theoretic output of cutting a rooted branch at its root
bridge-block.  Unlike `NontrivialRootDecomposition`, this structure does not
mention flexible branches or matching states: it records the stronger raw
capacity bound for *all* outgoing branches.
-/
structure StandardNontrivialRootBlockCut
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) where
  C : Type u
  I : Type u
  X : I → Type u
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeI : Fintype I]
  [decidableEqI : DecidableEq I]
  [nonemptyI : Nonempty I]
  [fintypeX : ∀ i, Fintype (X i)]
  [decidableEqX : ∀ i, DecidableEq (X i)]
  H : SimpleGraph C
  r : C
  child : ∀ i, RootedBranch (V := X i)
  attach : I → C
  core_connected : H.Connected
  root_degree : vertexDegree H r = 2
  core_bridgeless : ∀ e, ¬ H.IsBridge e
  avoids_root : ∀ i, attach i ≠ r
  full_capacity :
    ∀ x, vertexDegree H x +
      {i : I | attach i = x}.ncard ≤ 3
  iso :
    StarAssembly.graph H
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
        attach ≃g
      R.graph
  map_root : iso (Sum.inl r) = R.root
  child_lt :
    ∀ i, bridgeCount (child i).graph <
      bridgeCount R.graph

/--
The standard root-block cut, before any matching-dependent classification is
performed.  This is the precise imported bridge-block-tree fact used by the
rooted induction.
-/
inductive StandardRootBlockCut
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) : Type (u + 1) where
  | bridgeFree
      (no_bridge : ∀ e, ¬ R.graph.IsBridge e)
  | singletonRoot
      (data : SingletonRootDecomposition R)
  | nontrivialRoot
      (data : StandardNontrivialRootBlockCut R)

/-- Imported standard bridge-block-tree cut at the block containing the root. -/
axiom standard_rootBlockCut
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) :
    StandardRootBlockCut R

/-- Restricting an attachment index to a subset cannot increase its fibre. -/
theorem attachmentSubtype_ncard_le
    {I C : Type*} [Finite I]
    (F : Set I) (attach : I → C) (x : C) :
    {i : F | attach i.1 = x}.ncard ≤
      {i : I | attach i = x}.ncard := by
  apply Set.ncard_le_ncard_of_injOn
      (fun i : F ↦ i.1)
  · intro i hi
    exact hi
  · exact Set.injOn_of_injective
      Subtype.val_injective

/--
Every rooted cubic branch has exactly one of the three bridge-block forms
used in Lemma 3.1.  The matching-dependent flexible set and its capacity
bound are derived here from the graph-only standard root-block cut.
-/
noncomputable def rootedBranch_decomposition
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) :
    RootedBranchDecomposition R := by
  classical
  rcases standard_rootBlockCut R with hfree | d | d
  · exact .bridgeFree hfree
  · exact .singletonRoot d
  · letI : Fintype d.C := d.fintypeC
    letI : DecidableEq d.C := d.decidableEqC
    letI : Fintype d.I := d.fintypeI
    letI : DecidableEq d.I := d.decidableEqI
    letI : Nonempty d.I := d.nonemptyI
    letI : ∀ i, Fintype (d.X i) := d.fintypeX
    letI : ∀ i, DecidableEq (d.X i) := d.decidableEqX
    let F : Set d.I :=
      {i | IsFlexible (d.child i).graph (d.child i).root}
    refine .nontrivialRoot
      { C := d.C
        I := d.I
        X := d.X
        H := d.H
        r := d.r
        child := d.child
        attach := d.attach
        F := F
        flexible_children := ?_
        core_connected := d.core_connected
        root_degree := d.root_degree
        core_bridgeless := d.core_bridgeless
        avoids_root := ?_
        capacity := ?_
        iso := d.iso
        map_root := d.map_root
        child_lt := d.child_lt }
    · intro i
      rfl
    · intro i
      exact d.avoids_root i.1
    · intro x
      have hle :=
        attachmentSubtype_ncard_le F d.attach x
      have hfull := d.full_capacity x
      omega

/-! ## Assembly of the three local cases -/

private theorem rootedBranch_bound_at_bridgeCount
    (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (R : RootedBranch (V := V)),
      bridgeCount R.graph = n →
      RootedBranchBound R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro V instFintype instDecidableEq R hcount
      rcases rootedBranch_decomposition R with
        hbridgeFree | d | d
      · unfold RootedBranchBound
        exact
          ⟨R.bridgeFree_flexible_bound hbridgeFree,
            R.bridgeFree_rigid_bound hbridgeFree⟩
      · letI : ∀ i, Fintype (d.X i) :=
          d.fintypeX
        letI : ∀ i, DecidableEq (d.X i) :=
          d.decidableEqX
        have hIH :
            ∀ i, RootedBranchBound (d.child i) := by
          intro i
          exact
            ih (bridgeCount (d.child i).graph)
              (by simpa [hcount] using d.child_lt i)
              (d.child i) rfl
        have hlocal :=
          StarAssembly.singletonRoot_case_complete
            d.child hIH
        have hcanonical :
            RootedGraphBound
              (StarAssembly.singletonRootGraph
                (fun i ↦ (d.child i).graph)
                (fun i ↦ (d.child i).root))
              (Sum.inl ()) :=
          rootedGraphBound_of_state_result hlocal
        exact
          rootedBranchBound_of_iso R d.iso
            d.map_root hcanonical
      · letI : Fintype d.C := d.fintypeC
        letI : DecidableEq d.C := d.decidableEqC
        letI : Fintype d.I := d.fintypeI
        letI : DecidableEq d.I := d.decidableEqI
        letI : Nonempty d.I := d.nonemptyI
        letI : ∀ i, Fintype (d.X i) :=
          d.fintypeX
        letI : ∀ i, DecidableEq (d.X i) :=
          d.decidableEqX
        letI : Fintype d.F :=
          Fintype.ofFinite d.F
        letI : DecidableEq d.F :=
          Classical.decEq d.F
        have hIH :
            ∀ i, RootedBranchBound (d.child i) := by
          intro i
          exact
            ih (bridgeCount (d.child i).graph)
              (by simpa [hcount] using d.child_lt i)
              (d.child i) rfl
        have hlocal :=
          StarAssembly.nontrivialRoot_case_complete
            d.H d.r d.child d.attach d.F
            d.flexible_children d.core_connected
            d.root_degree d.core_bridgeless
            d.avoids_root d.capacity hIH
        have hcanonical :
            RootedGraphBound
              (StarAssembly.graph d.H
                (fun i ↦ (d.child i).graph)
                (fun i ↦ (d.child i).root)
                d.attach)
              (Sum.inl d.r) := by
          simpa [RootedGraphBound] using hlocal
        exact
          rootedBranchBound_of_iso R d.iso
            d.map_root hcanonical

/--
Lemma 3.1 in subtraction-free form.  The rigid conclusion is written as
`w(R)+3 ≤ 6a(R)`, which is the form consumed by the parent arithmetic.
-/
theorem rootedBranch_bound_sharp
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) :
    (IsFlexible R.graph R.root →
        R.weight ≤ 6 * R.a) ∧
      (IsRigid R.graph R.root →
        R.weight + 3 ≤ 6 * R.a) :=
  rootedBranch_bound_at_bridgeCount
    (bridgeCount R.graph) R rfl

/--
Lemma 3.1 in the paper's subtraction notation.
-/
theorem rootedBranch_bound
    [Fintype V] [DecidableEq V]
    (R : RootedBranch (V := V)) :
    (IsFlexible R.graph R.root →
        R.weight ≤ 6 * R.a) ∧
      (IsRigid R.graph R.root →
        R.weight ≤ 6 * R.a - 3) := by
  have h := rootedBranch_bound_sharp R
  constructor
  · exact h.1
  · intro hrigid
    have hsharp := h.2 hrigid
    omega

end URBridge
