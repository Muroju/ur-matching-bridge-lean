import URMatchingBridgeFormalCore

/-!
# Concrete bridge-block matching compression

This companion module implements the previously abstract matching maps for
the canonical decomposition `StarAssembly.graph`.

In particular it kernel-checks:

* concrete gluing of core and branch matchings across attachment bridges;
* preservation of uniquely restrictedness under that gluing;
* exact edge-cardinality decompositions;
* both directions of equation (2), including the root-avoiding `J-r` form;
* the concrete lifting used in equation (6).

It intentionally imports the structural core so the trusted boundary remains
visible: `fhr_good_bridge_bound` is the only mathematical axiom in that core.
-/

open scoped symmDiff

namespace URBridge.StarAssembly

open SimpleGraph

universe u v w

variable {C : Type u} {I : Type v} {X : I → Type w}

def coreGraphEmbedding
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C) :
    H ↪g graph H R root attach where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro x y
    simp

def branchGraphEmbedding
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) :
    R i ↪g graph H R root attach where
  toFun := fun x ↦ Sum.inr ⟨i, x⟩
  inj' := by
    intro x y h
    simpa using h
  map_rel_iff' := by
    intro x y
    simp

def corePart
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : H.Subgraph) :
    (graph H R root attach).Subgraph :=
  M.map (coreGraphEmbedding H R root attach).toHom

def branchPart
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I)
    (M : (R i).Subgraph) :
    (graph H R root attach).Subgraph :=
  M.map (branchGraphEmbedding H R root attach i).toHom

theorem corePart_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    {M : H.Subgraph} (hM : M.IsMatching) :
    (corePart H R root attach M).IsMatching :=
  hM.map
    (coreGraphEmbedding H R root attach).toHom
    Sum.inl_injective

theorem branchPart_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I)
    {M : (R i).Subgraph} (hM : M.IsMatching) :
    (branchPart H R root attach i M).IsMatching :=
  hM.map
    (branchGraphEmbedding H R root attach i).toHom
    (branchGraphEmbedding H R root attach i).injective

theorem corePart_isUR
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    {M : H.Subgraph} (hM : IsUniquelyRestricted M) :
    IsUniquelyRestricted
      (corePart H R root attach M) :=
  hM.map_embedding
    (coreGraphEmbedding H R root attach)

theorem branchPart_isUR
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I)
    {M : (R i).Subgraph}
    (hM : IsUniquelyRestricted M) :
    IsUniquelyRestricted
      (branchPart H R root attach i M) :=
  hM.map_embedding
    (branchGraphEmbedding H R root attach i)

@[simp]
theorem corePart_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : H.Subgraph) (u v : C) :
    (corePart H R root attach M).Adj
        (Sum.inl u) (Sum.inl v) ↔
      M.Adj u v := by
  simp [corePart, coreGraphEmbedding]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hxu : x = u := Sum.inl.inj hx
    have hyv : y = v := Sum.inl.inj hy
    simpa [hxu, hyv] using hxy
  · intro huv
    exact ⟨u, v, huv, rfl, rfl⟩

@[simp]
theorem branchPart_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) (M : (R i).Subgraph)
    (u v : X i) :
    (branchPart H R root attach i M).Adj
        (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩) ↔
      M.Adj u v := by
  simp [branchPart, branchGraphEmbedding]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hxu : x = u := by simpa using hx
    have hyv : y = v := by simpa using hy
    simpa [hxu, hyv] using hxy
  · intro huv
    exact ⟨u, v, huv, rfl, rfl⟩

def branchUnion
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : ∀ i, (R i).Subgraph) :
    (graph H R root attach).Subgraph :=
  ⨆ i, branchPart H R root attach i (M i)

def localUnion
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph) :
    (graph H R root attach).Subgraph :=
  corePart H R root attach M₀ ⊔
    branchUnion H R root attach M

theorem branchUnion_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : ∀ i, (R i).Subgraph)
    (hM : ∀ i, (M i).IsMatching) :
    (branchUnion H R root attach M).IsMatching := by
  apply Subgraph.IsMatching.iSup
  · intro i
    exact branchPart_isMatching
      H R root attach i (hM i)
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hiz :
        z ∈ (branchPart H R root attach i (M i)).verts := by
      rw [← (branchPart_isMatching
        H R root attach i (hM i)).support_eq_verts]
      exact hzi
    have hjz :
        z ∈ (branchPart H R root attach j (M j)).verts := by
      rw [← (branchPart_isMatching
        H R root attach j (hM j)).support_eq_verts]
      exact hzj
    obtain ⟨x, -, hxz⟩ := hiz
    obtain ⟨y, -, hyz⟩ := hjz
    have hsigma :
        (Sigma.mk i x : Σ k, X k) =
          Sigma.mk j y := by
      exact Sum.inr.inj (hxz.trans hyz.symm)
    exact hij (congrArg Sigma.fst hsigma)

theorem localUnion_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching) :
    (localUnion H R root attach M₀ M).IsMatching := by
  apply (corePart_isMatching H R root attach hM₀).sup
    (branchUnion_isMatching H R root attach M hM)
  rw [Set.disjoint_left]
  intro z hz₀ hz
  have hz₀v :
      z ∈ (corePart H R root attach M₀).verts := by
    rw [← (corePart_isMatching
      H R root attach hM₀).support_eq_verts]
    exact hz₀
  obtain ⟨c, -, hcz⟩ := hz₀v
  have hzv :
      z ∈ (branchUnion H R root attach M).verts := by
    rw [← (branchUnion_isMatching
      H R root attach M hM).support_eq_verts]
    exact hz
  change z ∈ (⨆ i,
    branchPart H R root attach i (M i)).verts at hzv
  rw [Subgraph.verts_iSup] at hzv
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzv
  obtain ⟨x, -, hxz⟩ := hzi
  cases hcz.trans hxz.symm

def attachmentPart
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) :
    (graph H R root attach).Subgraph :=
  (graph H R root attach).subgraphOfAdj
    ((graph_core_branch_adj H R root attach
      (attach i) i (root i)).2 ⟨rfl, rfl⟩)

def attachmentUnion
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (use : Set I) :
    (graph H R root attach).Subgraph :=
  ⨆ i : use, attachmentPart H R root attach i.1

theorem attachmentUnion_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (use : Set I)
    (hattach : Set.InjOn attach use) :
    (attachmentUnion H R root attach use).IsMatching := by
  apply Subgraph.IsMatching.iSup
  · intro i
    unfold attachmentPart
    exact Subgraph.IsMatching.subgraphOfAdj _
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [attachmentPart,
      support_subgraphOfAdj] at hzi hzj
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hzi hzj
    rcases hzi with hzi | hzi <;>
      rcases hzj with hzj | hzj
    · have ha : attach i.1 = attach j.1 :=
        Sum.inl.inj (hzi.symm.trans hzj)
      have hijv : i.1 = j.1 :=
        hattach i.2 j.2 ha
      exact hij (Subtype.ext hijv)
    · cases hzi.symm.trans hzj
    · cases hzi.symm.trans hzj
    · have hs :
        (Sigma.mk i.1 (root i.1) : Σ k, X k) =
            Sigma.mk j.1 (root j.1) :=
        Sum.inr.inj (hzi.symm.trans hzj)
      have hijv : i.1 = j.1 :=
        congrArg Sigma.fst hs
      exact hij (Subtype.ext hijv)

@[simp]
theorem mem_verts_corePart
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : H.Subgraph) (c : C) :
    Sum.inl c ∈
        (corePart H R root attach M).verts ↔
      c ∈ M.verts := by
  simp [corePart, coreGraphEmbedding]

@[simp]
theorem mem_verts_branchPart
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) (M : (R i).Subgraph) (x : X i) :
    Sum.inr ⟨i, x⟩ ∈
        (branchPart H R root attach i M).verts ↔
      x ∈ M.verts := by
  simp [branchPart, branchGraphEmbedding]

@[simp]
theorem mem_verts_localUnion_core
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (c : C) :
    Sum.inl c ∈
        (localUnion H R root attach M₀ M).verts ↔
      c ∈ M₀.verts := by
  simp [localUnion, branchUnion, branchPart,
    branchGraphEmbedding]

@[simp]
theorem mem_verts_localUnion_branch
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (i : I) (x : X i) :
    Sum.inr ⟨i, x⟩ ∈
        (localUnion H R root attach M₀ M).verts ↔
      x ∈ (M i).verts := by
  simp [localUnion, branchUnion, corePart,
    coreGraphEmbedding, branchPart,
    branchGraphEmbedding]
  constructor
  · rintro ⟨j, y, hy, hj, hxy⟩
    subst j
    cases hxy
    exact hy
  · intro hx
    exact ⟨i, x, hx, rfl, HEq.rfl⟩

theorem mem_verts_attachmentUnion_iff
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (use : Set I)
    (z : C ⊕ (Σ i, X i)) :
    z ∈ (attachmentUnion H R root attach use).verts ↔
      ∃ i, i ∈ use ∧
        (z = Sum.inl (attach i) ∨
          z = Sum.inr ⟨i, root i⟩) := by
  simp [attachmentUnion, attachmentPart,
    Subgraph.verts_iSup, subgraphOfAdj_verts]

def gluedSubgraph
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I) :
    (graph H R root attach).Subgraph :=
  localUnion H R root attach M₀ M ⊔
    attachmentUnion H R root attach use

theorem gluedSubgraph_isMatching
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts) :
    (gluedSubgraph H R root attach
      M₀ M use).IsMatching := by
  apply (localUnion_isMatching
    H R root attach M₀ M hM₀ hM).sup
      (attachmentUnion_isMatching
        H R root attach use hattach)
  rw [Set.disjoint_left]
  intro z hzlocal hzattach
  have hzlocalv :
      z ∈ (localUnion H R root attach M₀ M).verts := by
    rw [← (localUnion_isMatching
      H R root attach M₀ M hM₀ hM).support_eq_verts]
    exact hzlocal
  have hzattachv :
      z ∈ (attachmentUnion
        H R root attach use).verts := by
    rw [← (attachmentUnion_isMatching
      H R root attach use hattach).support_eq_verts]
    exact hzattach
  rw [mem_verts_attachmentUnion_iff] at hzattachv
  obtain ⟨i, hi, hz | hz⟩ := hzattachv
  · subst z
    exact hcoreFree i hi
      ((mem_verts_localUnion_core
        H R root attach M₀ M (attach i)).mp
        hzlocalv)
  · subst z
    exact hrootFree i hi
      ((mem_verts_localUnion_branch
        H R root attach M₀ M i (root i)).mp
        hzlocalv)

@[simp]
theorem gluedSubgraph_core_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (u v : C) :
    (gluedSubgraph H R root attach M₀ M use).Adj
        (Sum.inl u) (Sum.inl v) ↔
      M₀.Adj u v := by
  simp [gluedSubgraph, localUnion, branchUnion,
    corePart, coreGraphEmbedding, branchPart,
    branchGraphEmbedding, attachmentUnion,
    attachmentPart, subgraphOfAdj_adj]
  constructor
  · rintro (⟨x, y, hxy, hx, hy⟩ |
      ⟨i, x, y, -, hx, -⟩)
    · have hxu : x = u := Sum.inl.inj hx
      have hyv : y = v := Sum.inl.inj hy
      simpa [hxu, hyv] using hxy
    · cases hx
  · intro huv
    exact Or.inl ⟨u, v, huv, rfl, rfl⟩

@[simp]
theorem gluedSubgraph_branch_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (i : I) (u v : X i) :
    (gluedSubgraph H R root attach M₀ M use).Adj
        (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩) ↔
      (M i).Adj u v := by
  simp [gluedSubgraph, localUnion, branchUnion,
    corePart, coreGraphEmbedding, branchPart,
    branchGraphEmbedding, attachmentUnion,
    attachmentPart, subgraphOfAdj_adj]
  constructor
  · rintro (⟨c, d, -, hc, -⟩ |
      ⟨j, x, y, hxy, hx, hy⟩)
    · cases hc
    · have hsx :
          (Sigma.mk j x : Σ k, X k) =
            Sigma.mk i u :=
        Sum.inr.inj hx
      have hsy :
          (Sigma.mk j y : Σ k, X k) =
            Sigma.mk i v :=
        Sum.inr.inj hy
      have hji : j = i :=
        congrArg Sigma.fst hsx
      subst j
      have hxu : x = u := by simpa using hsx
      have hyv : y = v := by simpa using hsy
      simpa [hxu, hyv] using hxy
  · intro huv
    exact Or.inr ⟨i, u, v, huv, rfl, rfl⟩

@[simp]
theorem gluedSubgraph_core_branch_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (u : C) (i : I) (v : X i) :
    (gluedSubgraph H R root attach M₀ M use).Adj
        (Sum.inl u) (Sum.inr ⟨i, v⟩) ↔
      i ∈ use ∧ u = attach i ∧ v = root i := by
  simp [gluedSubgraph, localUnion, branchUnion,
    corePart, coreGraphEmbedding, branchPart,
    branchGraphEmbedding, attachmentUnion,
    attachmentPart, subgraphOfAdj_adj]
  constructor
  · rintro ((hcore | ⟨j, hbranch⟩) |
      ⟨hu, hi, hv⟩)
    · rcases hcore with ⟨x, y, -, -, hy⟩
      cases hy
    · rcases hbranch with ⟨x, y, -, hx, -⟩
      cases hx
    · exact ⟨hi, hu.symm, hv.symm⟩
  · rintro ⟨hi, hu, hv⟩
    exact Or.inr ⟨hu.symm, hi, hv.symm⟩

@[simp]
theorem gluedSubgraph_branch_core_adj
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (i : I) (v : X i) (u : C) :
    (gluedSubgraph H R root attach M₀ M use).Adj
        (Sum.inr ⟨i, v⟩) (Sum.inl u) ↔
      i ∈ use ∧ u = attach i ∧ v = root i := by
  rw [(gluedSubgraph H R root attach
    M₀ M use).adj_comm]
  exact gluedSubgraph_core_branch_adj
    H R root attach M₀ M use u i v

def partLabel :
    C ⊕ (Σ i, X i) → Option I
  | Sum.inl _ => none
  | Sum.inr z => some z.1

theorem cross_part_isBridge
    [DecidableEq I]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    {x y : C ⊕ (Σ i, X i)}
    (hxy : (graph H R root attach).Adj x y)
    (hpart : partLabel x ≠ partLabel y) :
    (graph H R root attach).IsBridge s(x, y) := by
  cases hx : x with
  | inl c =>
      cases hy : y with
      | inl d =>
          exact (hpart (by simp [partLabel, hx, hy])).elim
      | inr z =>
          obtain ⟨i, z⟩ := z
          have hz :
              c = attach i ∧ z = root i := by
            simpa [hx, hy] using hxy
          rcases hz with ⟨rfl, rfl⟩
          exact attachment_isBridge H R root attach i
  | inr z =>
      obtain ⟨i, z⟩ := z
      cases hy : y with
      | inl c =>
          have hz :
              c = attach i ∧ z = root i := by
            simpa [hx, hy] using hxy
          rcases hz with ⟨rfl, rfl⟩
          simpa [Sym2.eq_swap] using
            attachment_isBridge H R root attach i
      | inr t =>
          obtain ⟨j, t⟩ := t
          by_cases hij : i = j
          · subst j
            exact (hpart (by
              simp [partLabel, hx, hy])).elim
          · exact
              (graph_distinct_branch_not_adj
                H R root attach hij z t
                (by simpa [hx, hy] using hxy)).elim

theorem withinPart_glued_none_eq_corePart
    [DecidableEq I]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts) :
    withinPart
        (gluedSubgraph H R root attach M₀ M use)
        partLabel none =
      corePart H R root attach M₀ := by
  let K :=
    gluedSubgraph H R root attach M₀ M use
  have hK : K.IsMatching :=
    gluedSubgraph_isMatching H R root attach
      M₀ M use hM₀ hM hattach hcoreFree hrootFree
  have hW :
      (withinPart K partLabel none).IsMatching :=
    isMatching_withinPart hK partLabel none
  have hC :
      (corePart H R root attach M₀).IsMatching :=
    corePart_isMatching H R root attach hM₀
  have hAdj :
      ∀ z w,
        (withinPart K partLabel none).Adj z w ↔
          (corePart H R root attach M₀).Adj z w := by
    intro z w
    rw [adj_withinPart]
    cases z with
    | inl c =>
        cases w with
        | inl d =>
            simp [partLabel, K]
        | inr t =>
            simp [partLabel, corePart,
              coreGraphEmbedding]
            rintro ⟨a, b, -, -, hb⟩
            cases hb
    | inr t =>
        cases w with
        | inl d =>
            simp [partLabel, corePart,
              coreGraphEmbedding]
            rintro ⟨a, b, -, ha, -⟩
            cases ha
        | inr s =>
            simp [partLabel, corePart,
              coreGraphEmbedding]
            rintro ⟨a, b, -, ha, -⟩
            cases ha
  ext z w
  · rw [← hW.support_eq_verts,
      ← hC.support_eq_verts]
    constructor
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mp hzy⟩
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mpr hzy⟩
  · exact hAdj z w

theorem withinPart_glued_some_eq_branchPart
    [DecidableEq I]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts)
    (i : I) :
    withinPart
        (gluedSubgraph H R root attach M₀ M use)
        partLabel (some i) =
      branchPart H R root attach i (M i) := by
  let K :=
    gluedSubgraph H R root attach M₀ M use
  have hK : K.IsMatching :=
    gluedSubgraph_isMatching H R root attach
      M₀ M use hM₀ hM hattach hcoreFree hrootFree
  have hW :
      (withinPart K partLabel (some i)).IsMatching :=
    isMatching_withinPart hK partLabel (some i)
  have hB :
      (branchPart H R root attach i (M i)).IsMatching :=
    branchPart_isMatching H R root attach i (hM i)
  have hAdj :
      ∀ z w,
        (withinPart K partLabel (some i)).Adj z w ↔
          (branchPart H R root attach i (M i)).Adj z w := by
    intro z w
    rw [adj_withinPart]
    constructor
    · rintro ⟨hz, hw, hzw⟩
      cases hzdef : z with
      | inl c =>
          simp [partLabel, hzdef] at hz
      | inr s =>
          obtain ⟨j, x⟩ := s
          have hji : j = i := by
            simpa [partLabel, hzdef] using hz
          subst j
          cases hwdef : w with
          | inl c =>
              simp [partLabel, hwdef] at hw
          | inr t =>
              obtain ⟨j, y⟩ := t
              have hji : j = i := by
                simpa [partLabel, hwdef] using hw
              subst j
              have hxy :
                  (M i).Adj x y :=
                (gluedSubgraph_branch_adj
                  H R root attach M₀ M use i x y).mp
                  (by simpa [K, hzdef, hwdef] using hzw)
              exact
                (branchPart_adj
                  H R root attach i (M i) x y).2 hxy
    · intro hzw
      change Relation.Map (M i).Adj
        (fun x ↦ Sum.inr ⟨i, x⟩)
        (fun x ↦ Sum.inr ⟨i, x⟩) z w at hzw
      obtain ⟨x, y, hxy, rfl, rfl⟩ := hzw
      refine ⟨by simp [partLabel],
        by simp [partLabel], ?_⟩
      exact
        (gluedSubgraph_branch_adj
          H R root attach M₀ M use i x y).2 hxy
  ext z w
  · rw [← hW.support_eq_verts,
      ← hB.support_eq_verts]
    constructor
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mp hzy⟩
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mpr hzy⟩
  · exact hAdj z w

/--
Concrete bridge gluing: locally UR matchings plus a matching family of
attachment bridges form a UR matching of the canonical assembly.
-/
theorem gluedSubgraph_isUR
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    [DecidableEq I]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : IsUniquelyRestricted M₀)
    (hM : ∀ i, IsUniquelyRestricted (M i))
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts) :
    IsUniquelyRestricted
      (gluedSubgraph H R root attach M₀ M use) := by
  have hmatch :=
    gluedSubgraph_isMatching H R root attach
      M₀ M use hM₀.1 (fun i ↦ (hM i).1)
      hattach hcoreFree hrootFree
  apply isUR_of_bridge_partition
    partLabel hmatch
  · intro u v huv hpart
    exact cross_part_isBridge
      H R root attach huv hpart
  · intro o
    cases o with
    | none =>
        rw [withinPart_glued_none_eq_corePart
          H R root attach M₀ M use
          hM₀.1 (fun i ↦ (hM i).1)
          hattach hcoreFree hrootFree]
        exact corePart_isUR H R root attach hM₀
    | some i =>
        rw [withinPart_glued_some_eq_branchPart
          H R root attach M₀ M use
          hM₀.1 (fun i ↦ (hM i).1)
          hattach hcoreFree hrootFree i]
        exact branchPart_isUR H R root attach i (hM i)

theorem edgeSet_disjoint_of_support_disjoint
    {Y : Type*} {G : SimpleGraph Y}
    {A B : G.Subgraph}
    (h : Disjoint A.support B.support) :
    Disjoint A.edgeSet B.edgeSet := by
  rw [Set.disjoint_left] at h ⊢
  intro e heA heB
  induction e using Sym2.inductionOn with
  | _ u v =>
      rw [Subgraph.mem_edgeSet] at heA heB
      exact h ⟨v, heA⟩ ⟨v, heB⟩

theorem edgeNcard_corePart
    [Finite C] [Finite I] [∀ i, Finite (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : H.Subgraph) :
    (corePart H R root attach M).edgeSet.ncard =
      M.edgeSet.ncard := by
  rw [corePart, Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    (coreGraphEmbedding H R root attach).toEmbedding.sym2Map.injective

theorem edgeNcard_branchPart
    [Finite C] [Finite I] [∀ i, Finite (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (i : I) (M : (R i).Subgraph) :
    (branchPart H R root attach i M).edgeSet.ncard =
      M.edgeSet.ncard := by
  rw [branchPart, Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    (branchGraphEmbedding
      H R root attach i).toEmbedding.sym2Map.injective

theorem branchPart_support_disjoint
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : ∀ i, (R i).Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    {i j : I} (hij : i ≠ j) :
    Disjoint
      (branchPart H R root attach i (M i)).support
      (branchPart H R root attach j (M j)).support := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hiz :
      z ∈ (branchPart H R root attach i (M i)).verts := by
    rw [← (branchPart_isMatching
      H R root attach i (hM i)).support_eq_verts]
    exact hzi
  have hjz :
      z ∈ (branchPart H R root attach j (M j)).verts := by
    rw [← (branchPart_isMatching
      H R root attach j (hM j)).support_eq_verts]
    exact hzj
  obtain ⟨x, -, hxz⟩ := hiz
  obtain ⟨y, -, hyz⟩ := hjz
  have hsigma :
      (Sigma.mk i x : Σ k, X k) =
        Sigma.mk j y :=
    Sum.inr.inj (hxz.trans hyz.symm)
  exact hij (congrArg Sigma.fst hsigma)

theorem edgeNcard_branchUnion
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M : ∀ i, (R i).Subgraph)
    (hM : ∀ i, (M i).IsMatching) :
    (branchUnion H R root attach M).edgeSet.ncard =
      ∑ i, (M i).edgeSet.ncard := by
  classical
  rw [branchUnion, Subgraph.edgeSet_iSup]
  have hdisj :
      Pairwise (fun i j =>
        Disjoint
          (branchPart H R root attach
            i (M i)).edgeSet
          (branchPart H R root attach
            j (M j)).edgeSet) := by
    intro i j hij
    exact edgeSet_disjoint_of_support_disjoint
      (branchPart_support_disjoint
        H R root attach M hM hij)
  rw [Set.ncard_iUnion_of_finite
    (fun i => Set.toFinite _) hdisj]
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact edgeNcard_branchPart H R root attach i (M i)

theorem corePart_branchUnion_support_disjoint
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching) :
    Disjoint
      (corePart H R root attach M₀).support
      (branchUnion H R root attach M).support := by
  rw [Set.disjoint_left]
  intro z hz₀ hz
  have hz₀v :
      z ∈ (corePart H R root attach M₀).verts := by
    rw [← (corePart_isMatching
      H R root attach hM₀).support_eq_verts]
    exact hz₀
  obtain ⟨c, -, hcz⟩ := hz₀v
  have hzv :
      z ∈ (branchUnion H R root attach M).verts := by
    rw [← (branchUnion_isMatching
      H R root attach M hM).support_eq_verts]
    exact hz
  change z ∈ (⨆ i,
    branchPart H R root attach i (M i)).verts at hzv
  rw [Subgraph.verts_iSup] at hzv
  obtain ⟨i, x, -, hxz⟩ := Set.mem_iUnion.mp hzv
  cases hcz.trans hxz.symm

theorem edgeNcard_localUnion
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching) :
    (localUnion H R root attach M₀ M).edgeSet.ncard =
      M₀.edgeSet.ncard +
        ∑ i, (M i).edgeSet.ncard := by
  rw [localUnion, Subgraph.edgeSet_sup]
  rw [Set.ncard_union_eq
    (edgeSet_disjoint_of_support_disjoint
      (corePart_branchUnion_support_disjoint
        H R root attach M₀ M hM₀ hM))]
  rw [edgeNcard_corePart,
    edgeNcard_branchUnion H R root attach M hM]

theorem attachmentEdgeMap_injective
    (root : ∀ i, X i) (attach : I → C) :
    Function.Injective
      (fun i : I ↦
        (s((Sum.inl (attach i) :
            C ⊕ (Σ k, X k)),
          Sum.inr ⟨i, root i⟩) :
          Sym2 (C ⊕ (Σ k, X k)))) := by
  intro i j h
  simp only [Sym2.eq_iff] at h
  rcases h with h | h
  · have hs :
        (Sigma.mk i (root i) : Σ k, X k) =
          Sigma.mk j (root j) :=
      Sum.inr.inj h.2
    exact congrArg Sigma.fst hs
  · cases h.1

theorem edgeNcard_attachmentUnion
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (use : Set I) :
    (attachmentUnion H R root attach use).edgeSet.ncard =
      use.ncard := by
  classical
  have hset :
      (attachmentUnion H R root attach use).edgeSet =
        (fun i : use ↦
          s(Sum.inl (attach i.1),
            Sum.inr ⟨i.1, root i.1⟩)) ''
          Set.univ := by
    ext e
    simp [attachmentUnion, attachmentPart,
      Subgraph.edgeSet_iSup]
  rw [hset, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ]
    exact Nat.card_coe_set_eq use
  · intro i j h
    apply Subtype.ext
    exact attachmentEdgeMap_injective root attach h

theorem local_attachment_support_disjoint
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts) :
    Disjoint
      (localUnion H R root attach M₀ M).support
      (attachmentUnion H R root attach use).support := by
  rw [Set.disjoint_left]
  intro z hzlocal hzattach
  have hzlocalv :
      z ∈ (localUnion H R root attach M₀ M).verts := by
    rw [← (localUnion_isMatching
      H R root attach M₀ M hM₀ hM).support_eq_verts]
    exact hzlocal
  have hzattachv :
      z ∈ (attachmentUnion
        H R root attach use).verts := by
    rw [← (attachmentUnion_isMatching
      H R root attach use hattach).support_eq_verts]
    exact hzattach
  rw [mem_verts_attachmentUnion_iff] at hzattachv
  obtain ⟨i, hi, hz | hz⟩ := hzattachv
  · subst z
    exact hcoreFree i hi
      ((mem_verts_localUnion_core
        H R root attach M₀ M (attach i)).mp
        hzlocalv)
  · subst z
    exact hrootFree i hi
      ((mem_verts_localUnion_branch
        H R root attach M₀ M i (root i)).mp
        hzlocalv)

/-- Exact edge count of the concrete glued matching. -/
theorem edgeNcard_gluedSubgraph
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts) :
    (gluedSubgraph H R root attach
      M₀ M use).edgeSet.ncard =
      M₀.edgeSet.ncard +
        ∑ i, (M i).edgeSet.ncard +
          use.ncard := by
  rw [gluedSubgraph, Subgraph.edgeSet_sup]
  rw [Set.ncard_union_eq
    (edgeSet_disjoint_of_support_disjoint
      (local_attachment_support_disjoint
        H R root attach M₀ M use hM₀ hM
        hattach hcoreFree hrootFree))]
  rw [edgeNcard_localUnion H R root attach
    M₀ M hM₀ hM]
  rw [edgeNcard_attachmentUnion]

def pendantCoreEmbedding
    {L : Type*} (H : SimpleGraph C) (a : L → C) :
    H ↪g pendantExtension H a where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro x y
    simp

def pendantPartLabel {L : Type*} :
    C ⊕ L → Option L
  | Sum.inl _ => none
  | Sum.inr l => some l

def pendantCoreWithin
    {L : Type*} {H : SimpleGraph C} {a : L → C}
    (N : (pendantExtension H a).Subgraph) :
    (pendantExtension H a).Subgraph :=
  withinPart N pendantPartLabel none

def pendantCoreURMatching
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a)) :
    URMatching H := by
  let W := pendantCoreWithin N.1
  let f := pendantCoreEmbedding H a
  have hWur : IsUniquelyRestricted W :=
    isUR_withinPart N.2 pendantPartLabel none
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        pendantPartLabel z = none :=
      (mem_verts_withinPart N.1
        pendantPartLabel none z).mp hz |>.1
    cases z with
    | inl c =>
        exact ⟨c, rfl⟩
    | inr l =>
        simp [pendantPartLabel] at hzpart
  exact
    ⟨W.comap f.toHom,
      hWur.comap_embedding f hrange⟩

def selectedPendant
    {L : Type*} {H : SimpleGraph C} {a : L → C}
    (N : (pendantExtension H a).Subgraph) :
    Set L :=
  {l | N.Adj (Sum.inl (a l)) (Sum.inr l)}

theorem edgeNcard_map_embedding
    {Y Z : Type*} [Finite Y] [Finite Z]
    {G : SimpleGraph Y} {K : SimpleGraph Z}
    (M : G.Subgraph) (f : G ↪g K) :
    (M.map f.toHom).edgeSet.ncard =
      M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    f.toEmbedding.sym2Map.injective

theorem pendantCoreURMatching_card_eq_within
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a)) :
    (pendantCoreURMatching N).card =
      (pendantCoreWithin N.1).edgeSet.ncard := by
  let W := pendantCoreWithin N.1
  let f := pendantCoreEmbedding H a
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        pendantPartLabel z = none :=
      (mem_verts_withinPart N.1
        pendantPartLabel none z).mp hz |>.1
    cases z with
    | inl c =>
        exact ⟨c, rfl⟩
    | inr l =>
        simp [pendantPartLabel] at hzpart
  have hmap :
      (W.comap f.toHom).map f.toHom = W :=
    URBridge.Subgraph.map_comap_embedding_eq
      W f hrange
  change (W.comap f.toHom).edgeSet.ncard =
    W.edgeSet.ncard
  calc
    (W.comap f.toHom).edgeSet.ncard =
        ((W.comap f.toHom).map
          f.toHom).edgeSet.ncard := by
      symm
      exact edgeNcard_map_embedding
        (W.comap f.toHom) f
    _ = W.edgeSet.ncard := by rw [hmap]

theorem pendantMatching_edgeSet_decomposition
    {L : Type*}
    [Fintype C] [Fintype L]
    {H : SimpleGraph C} {a : L → C}
    (N : (pendantExtension H a).Subgraph) :
    N.edgeSet =
      (pendantCoreWithin N).edgeSet ∪
        ((fun l ↦
          s(Sum.inl (a l), Sum.inr l)) ''
          selectedPendant N) := by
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
                rw [Subgraph.mem_edgeSet]
                change
                  (withinPart N pendantPartLabel none).Adj
                    (Sum.inl u) (Sum.inl v)
                rw [adj_withinPart]
                exact ⟨rfl, rfl, huv⟩
              · rintro (hcore | ⟨l, -, heq⟩)
                · rw [Subgraph.mem_edgeSet] at hcore
                  change
                    (withinPart N pendantPartLabel none).Adj
                      (Sum.inl u) (Sum.inl v) at hcore
                  rw [adj_withinPart] at hcore
                  exact hcore.2.2
                · simp at heq
          | inr l =>
              constructor
              · intro hul
                right
                have hambient :=
                  N.adj_sub hul
                have hu : u = a l := by
                  simpa using hambient
                refine ⟨l, ?_, ?_⟩
                · simpa [selectedPendant, hu] using hul
                · simp [hu]
              · rintro (hcore | ⟨k, hk, heq⟩)
                · rw [Subgraph.mem_edgeSet] at hcore
                  change
                    (withinPart N pendantPartLabel none).Adj
                      (Sum.inl u) (Sum.inr l) at hcore
                  rw [adj_withinPart] at hcore
                  simp [pendantPartLabel] at hcore
                · simp only [Sym2.eq_iff] at heq
                  rcases heq with h | h
                  · have hu : a k = u :=
                      Sum.inl.inj h.1
                    have hkl : k = l :=
                      Sum.inr.inj h.2
                    subst k
                    simpa [selectedPendant, hu] using hk
                  · cases h.1
      | inr l =>
          cases y with
          | inl u =>
              constructor
              · intro hlu
                right
                have hambient :=
                  N.adj_sub hlu
                have hu : u = a l := by
                  simpa using hambient
                refine ⟨l, ?_, ?_⟩
                · simpa [selectedPendant, hu] using hlu.symm
                · simp [hu]
              · rintro (hcore | ⟨k, hk, heq⟩)
                · rw [Subgraph.mem_edgeSet] at hcore
                  change
                    (withinPart N pendantPartLabel none).Adj
                      (Sum.inr l) (Sum.inl u) at hcore
                  rw [adj_withinPart] at hcore
                  simp [pendantPartLabel] at hcore
                · simp only [Sym2.eq_iff] at heq
                  rcases heq with h | h
                  · cases h.1
                  · have hu : a k = u :=
                      Sum.inl.inj h.1
                    have hkl : k = l :=
                      Sum.inr.inj h.2
                    subst k
                    simpa [selectedPendant, hu] using hk.symm
          | inr k =>
              constructor
              · intro hlk
                have := N.adj_sub hlk
                exact this.elim
              · rintro (hcore | ⟨j, -, heq⟩)
                · rw [Subgraph.mem_edgeSet] at hcore
                  change
                    (withinPart N pendantPartLabel none).Adj
                      (Sum.inr l) (Sum.inr k) at hcore
                  rw [adj_withinPart] at hcore
                  exact (N.adj_sub hcore.2.2).elim
                · simp at heq

theorem pendantCore_edgeSet_disjoint_selected
    {L : Type*}
    [Fintype C] [Fintype L]
    {H : SimpleGraph C} {a : L → C}
    (N : (pendantExtension H a).Subgraph) :
    Disjoint
      (pendantCoreWithin N).edgeSet
      ((fun l ↦
        s(Sum.inl (a l), Sum.inr l)) ''
        selectedPendant N) := by
  rw [Set.disjoint_left]
  intro e hecore hependant
  obtain ⟨l, -, rfl⟩ := hependant
  rw [Subgraph.mem_edgeSet] at hecore
  change
    (withinPart N pendantPartLabel none).Adj
      (Sum.inl (a l)) (Sum.inr l) at hecore
  rw [adj_withinPart] at hecore
  simp [pendantPartLabel] at hecore

/-- Every pendant matching splits exactly into core edges and selected leaves. -/
theorem pendantURMatching_card_decomposition
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a)) :
    N.card =
      (pendantCoreURMatching N).card +
        (selectedPendant N.1).ncard := by
  change N.1.edgeSet.ncard = _
  rw [pendantMatching_edgeSet_decomposition N.1]
  rw [Set.ncard_union_eq
    (pendantCore_edgeSet_disjoint_selected N.1)]
  rw [Set.ncard_image_of_injective _
    (pendantEdgeMap_injective a)]
  rw [pendantCoreURMatching_card_eq_within N]

noncomputable def maximumURMatching
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph Y) :
    URMatching G :=
  Classical.choose (exists_URMatching_card_eq_nuUR G)

theorem maximumURMatching_card
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph Y) :
    (maximumURMatching G).card = nuUR G :=
  Classical.choose_spec
    (exists_URMatching_card_eq_nuUR G)

noncomputable def maximumRootAvoidingURMatching
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph Y) (r : Y) :
    RootAvoidingURMatching G r :=
  Classical.choose
    (exists_rootAvoidingURMatching_card_eq_cUR G r)

theorem maximumRootAvoidingURMatching_card
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph Y) (r : Y) :
    (maximumRootAvoidingURMatching G r).card =
      cUR G r :=
  Classical.choose_spec
    (exists_rootAvoidingURMatching_card_eq_cUR G r)

theorem pendantCore_free_of_selected
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a))
    {l : L} (hl : l ∈ selectedPendant N.1) :
    a l ∉ (pendantCoreURMatching N).1.verts := by
  intro ha
  let W := pendantCoreWithin N.1
  change Sum.inl (a l) ∈ W.verts at ha
  obtain ⟨-, z, hzpart, hNz⟩ :=
    (mem_verts_withinPart N.1
      pendantPartLabel none
      (Sum.inl (a l))).mp ha
  have hzl :
      z = Sum.inr l :=
    N.2.1.eq_of_adj_left hNz hl
  subst z
  simp [pendantPartLabel] at hzpart

def liftedUse
    {F : Set I}
    {H : SimpleGraph C}
    {a : F → C}
    (N : (pendantExtension H a).Subgraph) :
    Set I :=
  Subtype.val '' selectedPendant N

theorem liftedUse_subset
    {F : Set I}
    {H : SimpleGraph C}
    {a : F → C}
    (N : (pendantExtension H a).Subgraph) :
    liftedUse N ⊆ F := by
  rintro i ⟨l, -, rfl⟩
  exact l.2

theorem liftedUse_ncard
    [Fintype I]
    {F : Set I}
    {H : SimpleGraph C}
    {a : F → C}
    (N : (pendantExtension H a).Subgraph) :
    (liftedUse N).ncard =
      (selectedPendant N).ncard := by
  unfold liftedUse
  exact Set.ncard_image_of_injective _
    Subtype.val_injective

theorem liftedUse_attach_injOn
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    {F : Set I}
    [Fintype F] [DecidableEq F]
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1))) :
    Set.InjOn attach (liftedUse N.1) := by
  intro i hi j hj hij
  obtain ⟨li, hli, rfl⟩ := hi
  obtain ⟨lj, hlj, rfl⟩ := hj
  change
    N.1.Adj
      (Sum.inl (attach li.1)) (Sum.inr li) at hli
  change
    N.1.Adj
      (Sum.inl (attach lj.1)) (Sum.inr lj) at hlj
  have hli' :
      N.1.Adj
        (Sum.inl (attach lj.1)) (Sum.inr li) := by
    simpa [hij] using hli
  have hleaf :
      (Sum.inr li : C ⊕ F) = Sum.inr lj :=
    N.2.1.eq_of_adj_left
      hli' hlj
  exact congrArg Subtype.val (Sum.inr.inj hleaf)

noncomputable def liftedBranchMatching
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    {F : Set I}
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (i : I) :
    URMatching (R i) := by
  classical
  exact
    if hi : i ∈ liftedUse N.1 then
      (maximumRootAvoidingURMatching
        (R i) (root i)).1
    else
      maximumURMatching (R i)

theorem liftedBranchMatching_root_free
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    {F : Set I}
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (i : I) (hi : i ∈ liftedUse N.1) :
    root i ∉ (liftedBranchMatching
      R root N i).1.verts := by
  classical
  rw [liftedBranchMatching, dif_pos hi]
  exact
    (maximumRootAvoidingURMatching
      (R i) (root i)).2

theorem liftedBranchMatching_card
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    {F : Set I}
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (i : I) :
    (liftedBranchMatching R root N i).card =
      nuUR (R i) := by
  classical
  by_cases hi : i ∈ liftedUse N.1
  · have hiF : i ∈ F :=
      liftedUse_subset N.1 hi
    have hstate : IsFlexible (R i) (root i) :=
      (hflex i).mp hiF
    rw [liftedBranchMatching, dif_pos hi]
    change
      (maximumRootAvoidingURMatching
        (R i) (root i)).card = nuUR (R i)
    rw [maximumRootAvoidingURMatching_card]
    exact hstate.symm
  · rw [liftedBranchMatching, dif_neg hi]
    exact maximumURMatching_card (R i)

theorem liftedUse_core_free
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    {F : Set I}
    [Fintype F] [DecidableEq F]
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (i : I) (hi : i ∈ liftedUse N.1) :
    attach i ∉ (pendantCoreURMatching N).1.verts := by
  classical
  obtain ⟨l, hl, rfl⟩ := hi
  exact pendantCore_free_of_selected N hl

noncomputable def starLift
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1))) :
    URMatching (graph H R root attach) := by
  classical
  let M₀ := pendantCoreURMatching N
  let MB : ∀ i, URMatching (R i) :=
    liftedBranchMatching R root N
  let use := liftedUse N.1
  refine
    ⟨gluedSubgraph H R root attach
      M₀.1 (fun i ↦ (MB i).1) use, ?_⟩
  apply gluedSubgraph_isUR
  · exact M₀.2
  · intro i
    exact (MB i).2
  · exact liftedUse_attach_injOn N
  · intro i hi
    exact liftedUse_core_free N i hi
  · intro i hi
    exact liftedBranchMatching_root_free
      R root N i hi

theorem starLift_card
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1))) :
    (starLift H R root attach F N).card =
      (∑ i, nuUR (R i)) + N.card := by
  classical
  let M₀ := pendantCoreURMatching N
  let MB : ∀ i, URMatching (R i) :=
    liftedBranchMatching R root N
  let use := liftedUse N.1
  have hcount :=
    edgeNcard_gluedSubgraph H R root attach
      M₀.1 (fun i ↦ (MB i).1) use
      M₀.2.1 (fun i ↦ (MB i).2.1)
      (liftedUse_attach_injOn N)
      (fun i hi ↦ liftedUse_core_free N i hi)
      (fun i hi ↦
        liftedBranchMatching_root_free
          R root N i hi)
  have hbranches :
      (∑ i, (MB i).card) =
        ∑ i, nuUR (R i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact liftedBranchMatching_card
      R root hflex N i
  have huse :
      use.ncard =
        (selectedPendant N.1).ncard :=
    liftedUse_ncard N.1
  have hpendant :=
    pendantURMatching_card_decomposition N
  change
    (gluedSubgraph H R root attach
      M₀.1 (fun i ↦ (MB i).1) use).edgeSet.ncard =
      (∑ i, nuUR (R i)) + N.card
  change
    (gluedSubgraph H R root attach
      M₀.1 (fun i ↦ (MB i).1) use).edgeSet.ncard =
      _ at hcount
  rw [hcount]
  change
    M₀.card + (∑ i, (MB i).card) + use.ncard =
      (∑ i, nuUR (R i)) + N.card
  rw [hbranches, huse]
  rw [hpendant]
  simp only [M₀]
  omega

noncomputable def starURLift
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i)) :
    URLift
      (graph H R root attach)
      (pendantExtension H
        (fun i : F ↦ attach i.1)) where
  branchContribution := ∑ i, nuUR (R i)
  lift := starLift H R root attach F
  card_bound := by
    intro N
    rw [starLift_card H R root attach F hflex N]

def starCoreURMatching
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    URMatching H := by
  let W := withinPart M.1 partLabel none
  let f := coreGraphEmbedding H R root attach
  have hWur : IsUniquelyRestricted W :=
    isUR_withinPart M.2 partLabel none
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        partLabel z = none :=
      (mem_verts_withinPart M.1
        partLabel none z).mp hz |>.1
    cases z with
    | inl c =>
        exact ⟨c, rfl⟩
    | inr z =>
        simp [partLabel] at hzpart
  exact
    ⟨W.comap f.toHom,
      hWur.comap_embedding f hrange⟩

def starBranchURMatching
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) :
    URMatching (R i) := by
  let W := withinPart M.1 partLabel (some i)
  let f := branchGraphEmbedding H R root attach i
  have hWur : IsUniquelyRestricted W :=
    isUR_withinPart M.2 partLabel (some i)
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        partLabel z = some i :=
      (mem_verts_withinPart M.1
        partLabel (some i) z).mp hz |>.1
    cases z with
    | inl c =>
        simp [partLabel] at hzpart
    | inr z =>
        obtain ⟨j, x⟩ := z
        have hji : j = i := by
          simpa [partLabel] using hzpart
        subst j
        exact ⟨x, rfl⟩
  exact
    ⟨W.comap f.toHom,
      hWur.comap_embedding f hrange⟩

def selectedAttachment
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : (graph H R root attach).Subgraph) :
    Set I :=
  {i | M.Adj
    (Sum.inl (attach i))
    (Sum.inr ⟨i, root i⟩)}

theorem selectedAttachment_attach_injOn
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    Set.InjOn attach (selectedAttachment M.1) := by
  intro i hi j hj hij
  change M.1.Adj
    (Sum.inl (attach i))
    (Sum.inr ⟨i, root i⟩) at hi
  change M.1.Adj
    (Sum.inl (attach j))
    (Sum.inr ⟨j, root j⟩) at hj
  have hi' :
      M.1.Adj
        (Sum.inl (attach j))
        (Sum.inr ⟨i, root i⟩) := by
    simpa [hij] using hi
  have hroot :
      (Sum.inr ⟨i, root i⟩ :
        C ⊕ (Σ k, X k)) =
        Sum.inr ⟨j, root j⟩ :=
    M.2.1.eq_of_adj_left hi' hj
  have hs :
      (Sigma.mk i (root i) : Σ k, X k) =
        Sigma.mk j (root j) :=
    Sum.inr.inj hroot
  exact congrArg Sigma.fst hs

theorem starCore_free_of_selectedAttachment
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) (hi : i ∈ selectedAttachment M.1) :
    attach i ∉ (starCoreURMatching M).1.verts := by
  intro ha
  let W := withinPart M.1 partLabel none
  change Sum.inl (attach i) ∈ W.verts at ha
  obtain ⟨-, z, hzpart, hMz⟩ :=
    (mem_verts_withinPart M.1 partLabel none
      (Sum.inl (attach i))).mp ha
  have hzi :
      z = Sum.inr ⟨i, root i⟩ :=
    M.2.1.eq_of_adj_left hMz hi
  subst z
  simp [partLabel] at hzpart

theorem starBranch_free_of_selectedAttachment
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) (hi : i ∈ selectedAttachment M.1) :
    root i ∉ (starBranchURMatching M i).1.verts := by
  intro hr
  let W := withinPart M.1 partLabel (some i)
  change Sum.inr ⟨i, root i⟩ ∈ W.verts at hr
  obtain ⟨-, z, hzpart, hMz⟩ :=
    (mem_verts_withinPart M.1 partLabel (some i)
      (Sum.inr ⟨i, root i⟩)).mp hr
  have hza :
      z = Sum.inl (attach i) :=
    M.2.1.eq_of_adj_left hMz hi.symm
  subst z
  simp [partLabel] at hzpart

theorem starCoreURMatching_card_eq_within
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    (starCoreURMatching M).card =
      (withinPart M.1 partLabel none).edgeSet.ncard := by
  let W := withinPart M.1 partLabel none
  let f := coreGraphEmbedding H R root attach
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        partLabel z = none :=
      (mem_verts_withinPart M.1
        partLabel none z).mp hz |>.1
    cases z with
    | inl c =>
        exact ⟨c, rfl⟩
    | inr z =>
        simp [partLabel] at hzpart
  have hmap :
      (W.comap f.toHom).map f.toHom = W :=
    URBridge.Subgraph.map_comap_embedding_eq
      W f hrange
  change (W.comap f.toHom).edgeSet.ncard =
    W.edgeSet.ncard
  calc
    (W.comap f.toHom).edgeSet.ncard =
        ((W.comap f.toHom).map
          f.toHom).edgeSet.ncard := by
      symm
      exact edgeNcard_map_embedding
        (W.comap f.toHom) f
    _ = W.edgeSet.ncard := by rw [hmap]

theorem starBranchURMatching_card_eq_within
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) :
    (starBranchURMatching M i).card =
      (withinPart M.1 partLabel
        (some i)).edgeSet.ncard := by
  let W := withinPart M.1 partLabel (some i)
  let f := branchGraphEmbedding H R root attach i
  have hrange : W.verts ⊆ Set.range f := by
    intro z hz
    have hzpart :
        partLabel z = some i :=
      (mem_verts_withinPart M.1
        partLabel (some i) z).mp hz |>.1
    cases z with
    | inl c =>
        simp [partLabel] at hzpart
    | inr z =>
        obtain ⟨j, x⟩ := z
        have hji : j = i := by
          simpa [partLabel] using hzpart
        subst j
        exact ⟨x, rfl⟩
  have hmap :
      (W.comap f.toHom).map f.toHom = W :=
    URBridge.Subgraph.map_comap_embedding_eq
      W f hrange
  change (W.comap f.toHom).edgeSet.ncard =
    W.edgeSet.ncard
  calc
    (W.comap f.toHom).edgeSet.ncard =
        ((W.comap f.toHom).map
          f.toHom).edgeSet.ncard := by
      symm
      exact edgeNcard_map_embedding
        (W.comap f.toHom) f
    _ = W.edgeSet.ncard := by rw [hmap]

@[simp]
theorem starCoreURMatching_adj
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (c d : C) :
    (starCoreURMatching M).1.Adj c d ↔
      M.1.Adj (Sum.inl c) (Sum.inl d) := by
  simp [starCoreURMatching, adj_withinPart,
    partLabel]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact h
  · intro h
    exact
      ⟨(graph_core_adj H R root attach c d).mp
          (M.1.adj_sub h),
        rfl, rfl, h⟩

@[simp]
theorem starBranchURMatching_adj
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) (x y : X i) :
    (starBranchURMatching M i).1.Adj x y ↔
      M.1.Adj
        (Sum.inr ⟨i, x⟩)
        (Sum.inr ⟨i, y⟩) := by
  simp [starBranchURMatching, adj_withinPart,
    partLabel]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact h
  · intro h
    exact
      ⟨(graph_branch_adj H R root attach i x y).mp
          (M.1.adj_sub h),
        rfl, rfl, h⟩

def reconstructedSubgraph
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    (graph H R root attach).Subgraph :=
  gluedSubgraph H R root attach
    (starCoreURMatching M).1
    (fun i ↦ (starBranchURMatching M i).1)
    (selectedAttachment M.1)

theorem reconstructedSubgraph_eq
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    reconstructedSubgraph M = M.1 := by
  let K := reconstructedSubgraph M
  have hKmatch : K.IsMatching := by
    apply gluedSubgraph_isMatching
    · exact (starCoreURMatching M).2.1
    · intro i
      exact (starBranchURMatching M i).2.1
    · exact selectedAttachment_attach_injOn M
    · intro i hi
      exact starCore_free_of_selectedAttachment M i hi
    · intro i hi
      exact starBranch_free_of_selectedAttachment M i hi
  have hAdj :
      ∀ z w, K.Adj z w ↔ M.1.Adj z w := by
    intro z w
    cases hz : z with
    | inl c =>
        cases hw : w with
        | inl d =>
            rw [show K.Adj (Sum.inl c) (Sum.inl d) ↔
                (starCoreURMatching M).1.Adj c d by
              simpa [K, reconstructedSubgraph, hz, hw] using
                gluedSubgraph_core_adj H R root attach
                  (starCoreURMatching M).1
                  (fun i ↦ (starBranchURMatching M i).1)
                  (selectedAttachment M.1) c d]
            exact starCoreURMatching_adj M c d
        | inr t =>
            obtain ⟨i, x⟩ := t
            rw [show K.Adj (Sum.inl c)
                  (Sum.inr ⟨i, x⟩) ↔
                i ∈ selectedAttachment M.1 ∧
                  c = attach i ∧ x = root i by
              simpa [K, reconstructedSubgraph, hz, hw] using
                gluedSubgraph_core_branch_adj
                  H R root attach
                  (starCoreURMatching M).1
                  (fun j ↦ (starBranchURMatching M j).1)
                  (selectedAttachment M.1) c i x]
            constructor
            · rintro ⟨hi, rfl, rfl⟩
              exact hi
            · intro h
              have ha :=
                (graph_core_branch_adj
                  H R root attach c i x).mp
                  (M.1.adj_sub h)
              rcases ha with ⟨rfl, rfl⟩
              exact ⟨h, rfl, rfl⟩
    | inr s =>
        obtain ⟨i, x⟩ := s
        cases hw : w with
        | inl c =>
            rw [show K.Adj (Sum.inr ⟨i, x⟩)
                  (Sum.inl c) ↔
                i ∈ selectedAttachment M.1 ∧
                  c = attach i ∧ x = root i by
              simpa [K, reconstructedSubgraph, hz, hw] using
                gluedSubgraph_branch_core_adj
                  H R root attach
                  (starCoreURMatching M).1
                  (fun j ↦ (starBranchURMatching M j).1)
                  (selectedAttachment M.1) i x c]
            constructor
            · rintro ⟨hi, rfl, rfl⟩
              exact hi.symm
            · intro h
              have ha :=
                (graph_branch_core_adj
                  H R root attach i x c).mp
                  (M.1.adj_sub h)
              rcases ha with ⟨rfl, rfl⟩
              exact ⟨h.symm, rfl, rfl⟩
        | inr t =>
            obtain ⟨j, y⟩ := t
            by_cases hij : i = j
            · subst j
              rw [show K.Adj (Sum.inr ⟨i, x⟩)
                    (Sum.inr ⟨i, y⟩) ↔
                  (starBranchURMatching M i).1.Adj x y by
                simpa [K, reconstructedSubgraph, hz, hw] using
                  gluedSubgraph_branch_adj
                    H R root attach
                    (starCoreURMatching M).1
                    (fun j ↦ (starBranchURMatching M j).1)
                    (selectedAttachment M.1) i x y]
              exact starBranchURMatching_adj M i x y
            · constructor
              · intro h
                exact
                  (graph_distinct_branch_not_adj
                    H R root attach hij x y
                    (K.adj_sub h)).elim
              · intro h
                exact
                  (graph_distinct_branch_not_adj
                    H R root attach hij x y
                    (M.1.adj_sub h)).elim
  ext z w
  · rw [← hKmatch.support_eq_verts,
      ← M.2.1.support_eq_verts]
    constructor
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mp hzy⟩
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mpr hzy⟩
  · exact hAdj z w

theorem starMatching_card_decomposition
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach)) :
    M.card =
      (starCoreURMatching M).card +
        (∑ i, (starBranchURMatching M i).card) +
          (selectedAttachment M.1).ncard := by
  have hcount :=
    edgeNcard_gluedSubgraph H R root attach
      (starCoreURMatching M).1
      (fun i ↦ (starBranchURMatching M i).1)
      (selectedAttachment M.1)
      (starCoreURMatching M).2.1
      (fun i ↦ (starBranchURMatching M i).2.1)
      (selectedAttachment_attach_injOn M)
      (fun i hi ↦
        starCore_free_of_selectedAttachment M i hi)
      (fun i hi ↦
        starBranch_free_of_selectedAttachment M i hi)
  change
    (reconstructedSubgraph M).edgeSet.ncard =
      (starCoreURMatching M).card +
        (∑ i, (starBranchURMatching M i).card) +
          (selectedAttachment M.1).ncard at hcount
  rw [reconstructedSubgraph_eq M] at hcount
  exact hcount

theorem starBranchURMatching_card_le_cUR_of_selected
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (M : URMatching (graph H R root attach))
    (i : I) (hi : i ∈ selectedAttachment M.1) :
    (starBranchURMatching M i).card ≤
      cUR (R i) (root i) := by
  let B := starBranchURMatching M i
  let A : RootAvoidingURMatching (R i) (root i) :=
    ⟨B, starBranch_free_of_selectedAttachment M i hi⟩
  exact A.card_le_cUR

noncomputable def setIndicator
    {Y : Type*} (S : Set Y) (y : Y) : ℕ := by
  classical
  exact if y ∈ S then 1 else 0

theorem branch_charge_le
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (M : URMatching (graph H R root attach))
    (i : I) :
    (starBranchURMatching M i).card +
        setIndicator (selectedAttachment M.1) i ≤
      nuUR (R i) +
        setIndicator (selectedAttachment M.1 ∩ F) i := by
  classical
  by_cases hi : i ∈ selectedAttachment M.1
  · have hc :=
      starBranchURMatching_card_le_cUR_of_selected
        M i hi
    by_cases hiF : i ∈ F
    · have hstate : IsFlexible (R i) (root i) :=
        (hflex i).mp hiF
      simp [setIndicator, hi, hiF]
      unfold IsFlexible at hstate
      omega
    · have hnotflex :
          ¬ IsFlexible (R i) (root i) := by
        intro h
        exact hiF ((hflex i).mpr h)
      have hrigid : IsRigid (R i) (root i) :=
        (isFlexible_or_isRigid (R i) (root i)).resolve_left
          hnotflex
      simp [setIndicator, hi, hiF]
      unfold IsRigid at hrigid
      omega
  · have ha :=
      (starBranchURMatching M i).card_le_nuUR
    simp [setIndicator, hi]
    exact ha

theorem sum_indicator_eq_ncard
    [Fintype I] (S : Set I) :
    (∑ i, setIndicator S i) = S.ncard := by
  classical
  calc
    (∑ i, setIndicator S i) =
        (Finset.univ.filter (fun i ↦ i ∈ S)).card := by
      simp [setIndicator]
    _ = S.ncard := by
      rw [Set.ncard_eq_toFinset_card S]
      congr
      ext i
      constructor
      · intro hi
        apply ((Set.toFinite S).mem_toFinset
          (a := i)).2
        exact (Finset.mem_filter.mp hi).2
      · intro hi
        have hiS :=
          ((Set.toFinite S).mem_toFinset
            (a := i)).1 hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hiS⟩

theorem branch_charges_sum_le
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (M : URMatching (graph H R root attach)) :
    (∑ i, (starBranchURMatching M i).card) +
        (selectedAttachment M.1).ncard ≤
      (∑ i, nuUR (R i)) +
        (selectedAttachment M.1 ∩ F).ncard := by
  have hsum :
      ∑ i,
          ((starBranchURMatching M i).card +
            setIndicator (selectedAttachment M.1) i) ≤
        ∑ i,
          (nuUR (R i) +
            setIndicator
              (selectedAttachment M.1 ∩ F) i) :=
    Finset.sum_le_sum fun i _ ↦
      branch_charge_le F hflex M i
  rw [Finset.sum_add_distrib,
    Finset.sum_add_distrib,
    sum_indicator_eq_ncard,
    sum_indicator_eq_ncard] at hsum
  exact hsum

def pendantCorePart
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) :
    (pendantExtension H a).Subgraph :=
  M.map (pendantCoreEmbedding H a).toHom

def pendantLeafPart
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (l : L) :
    (pendantExtension H a).Subgraph :=
  (pendantExtension H a).subgraphOfAdj
    ((pendantExtension_inl_inr_adj
      H a (a l) l).2 rfl)

def pendantLeafUnion
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (use : Set L) :
    (pendantExtension H a).Subgraph :=
  ⨆ l : use, pendantLeafPart H a l.1

def pendantGluedSubgraph
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L) :
    (pendantExtension H a).Subgraph :=
  pendantCorePart H a M ⊔
    pendantLeafUnion H a use

theorem pendantCorePart_isMatching
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    {M : H.Subgraph} (hM : M.IsMatching) :
    (pendantCorePart H a M).IsMatching :=
  hM.map (pendantCoreEmbedding H a).toHom
    Sum.inl_injective

theorem pendantCorePart_isUR
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    {M : H.Subgraph} (hM : IsUniquelyRestricted M) :
    IsUniquelyRestricted (pendantCorePart H a M) :=
  hM.map_embedding (pendantCoreEmbedding H a)

@[simp]
theorem pendantCorePart_adj
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (u v : C) :
    (pendantCorePart H a M).Adj
        (Sum.inl u) (Sum.inl v) ↔
      M.Adj u v := by
  simp [pendantCorePart, pendantCoreEmbedding]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hxu : x = u := Sum.inl.inj hx
    have hyv : y = v := Sum.inl.inj hy
    simpa [hxu, hyv] using hxy
  · intro huv
    exact ⟨u, v, huv, rfl, rfl⟩

theorem pendantLeafUnion_isMatching
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (use : Set L)
    (ha : Set.InjOn a use) :
    (pendantLeafUnion H a use).IsMatching := by
  apply Subgraph.IsMatching.iSup
  · intro l
    exact Subgraph.IsMatching.subgraphOfAdj _
  · intro l k hlk
    rw [Set.disjoint_left]
    intro z hzl hzk
    rw [pendantLeafPart,
      support_subgraphOfAdj] at hzl hzk
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hzl hzk
    rcases hzl with hzl | hzl <;>
      rcases hzk with hzk | hzk
    · have hval : a l.1 = a k.1 :=
        Sum.inl.inj (hzl.symm.trans hzk)
      exact hlk (Subtype.ext
        (ha l.2 k.2 hval))
    · cases hzl.symm.trans hzk
    · cases hzl.symm.trans hzk
    · have hval : l.1 = k.1 :=
        Sum.inr.inj (hzl.symm.trans hzk)
      exact hlk (Subtype.ext hval)

theorem pendantCore_leaf_support_disjoint
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : M.IsMatching)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts) :
    Disjoint
      (pendantCorePart H a M).support
      (pendantLeafUnion H a use).support := by
  rw [Set.disjoint_left]
  intro z hzcore hzleaf
  have hzcorev :
      z ∈ (pendantCorePart H a M).verts := by
    rw [← (pendantCorePart_isMatching
      H a hM).support_eq_verts]
    exact hzcore
  obtain ⟨c, hc, hcz⟩ := hzcorev
  have hzleafv :
      z ∈ (pendantLeafUnion H a use).verts := by
    rw [← (pendantLeafUnion_isMatching
      H a use ha).support_eq_verts]
    exact hzleaf
  change z ∈ (⨆ l : use,
    pendantLeafPart H a l.1).verts at hzleafv
  rw [Subgraph.verts_iSup] at hzleafv
  obtain ⟨l, hzl⟩ := Set.mem_iUnion.mp hzleafv
  rw [pendantLeafPart,
    subgraphOfAdj_verts] at hzl
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at hzl
  rcases hzl with hzl | hzl
  · have hca : c = a l.1 :=
      Sum.inl.inj (hcz.trans hzl)
    subst c
    exact hfree l.1 l.2 hc
  · cases hcz.trans hzl

theorem pendantGluedSubgraph_isMatching
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : M.IsMatching)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts) :
    (pendantGluedSubgraph H a M use).IsMatching := by
  apply (pendantCorePart_isMatching H a hM).sup
    (pendantLeafUnion_isMatching H a use ha)
  exact pendantCore_leaf_support_disjoint
    H a M use hM ha hfree

@[simp]
theorem pendantGluedSubgraph_core_adj
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (u v : C) :
    (pendantGluedSubgraph H a M use).Adj
        (Sum.inl u) (Sum.inl v) ↔
      M.Adj u v := by
  simp [pendantGluedSubgraph, pendantCorePart,
    pendantCoreEmbedding, pendantLeafUnion,
    pendantLeafPart, subgraphOfAdj_adj, Relation.Map]

@[simp]
theorem pendantGluedSubgraph_core_leaf_adj
    {L : Type*}
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (u : C) (l : L) :
    (pendantGluedSubgraph H a M use).Adj
        (Sum.inl u) (Sum.inr l) ↔
      l ∈ use ∧ u = a l := by
  simp [pendantGluedSubgraph, pendantCorePart,
    pendantCoreEmbedding, pendantLeafUnion,
    pendantLeafPart, subgraphOfAdj_adj, Relation.Map,
    and_comm, eq_comm]

theorem pendant_cross_part_isBridge
    {L : Type*} [DecidableEq L]
    (H : SimpleGraph C) (a : L → C)
    {x y : C ⊕ L}
    (hxy : (pendantExtension H a).Adj x y)
    (hpart :
      pendantPartLabel x ≠ pendantPartLabel y) :
    (pendantExtension H a).IsBridge s(x, y) := by
  cases hx : x with
  | inl u =>
      cases hy : y with
      | inl v =>
          exact (hpart (by
            simp [pendantPartLabel, hx, hy])).elim
      | inr l =>
          have hu : u = a l := by
            simpa [hx, hy] using hxy
          subst u
          exact pendantExtension_isBridge H a l
  | inr l =>
      cases hy : y with
      | inl u =>
          have hu : u = a l := by
            simpa [hx, hy] using hxy
          subst u
          simpa [Sym2.eq_swap] using
            pendantExtension_isBridge H a l
      | inr k =>
          have hfalse : False := by
            simpa [hx, hy] using hxy
          exact hfalse.elim

theorem withinPart_pendantGlued_none_eq_corePart
    {L : Type*} [DecidableEq L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : M.IsMatching)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts) :
    withinPart
        (pendantGluedSubgraph H a M use)
        pendantPartLabel none =
      pendantCorePart H a M := by
  let K := pendantGluedSubgraph H a M use
  have hK : K.IsMatching :=
    pendantGluedSubgraph_isMatching
      H a M use hM ha hfree
  have hW :
      (withinPart K pendantPartLabel none).IsMatching :=
    isMatching_withinPart hK pendantPartLabel none
  have hC :
      (pendantCorePart H a M).IsMatching :=
    pendantCorePart_isMatching H a hM
  have hAdj :
      ∀ z w,
        (withinPart K pendantPartLabel none).Adj z w ↔
          (pendantCorePart H a M).Adj z w := by
    intro z w
    rw [adj_withinPart]
    cases z with
    | inl u =>
        cases w with
        | inl v =>
            simp [pendantPartLabel, K]
        | inr l =>
            simp [pendantPartLabel, pendantCorePart,
              pendantCoreEmbedding, Relation.Map]
    | inr l =>
        cases w with
        | inl u =>
            simp [pendantPartLabel, pendantCorePart,
              pendantCoreEmbedding, Relation.Map]
        | inr k =>
            simp [pendantPartLabel, pendantCorePart,
              pendantCoreEmbedding, Relation.Map]
  ext z w
  · rw [← hW.support_eq_verts,
      ← hC.support_eq_verts]
    constructor
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mp hzy⟩
    · rintro ⟨y, hzy⟩
      exact ⟨y, (hAdj z y).mpr hzy⟩
  · exact hAdj z w

theorem withinPart_pendantGlued_some_eq_bot
    {L : Type*} [DecidableEq L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (l : L) :
    withinPart
        (pendantGluedSubgraph H a M use)
        pendantPartLabel (some l) =
      ⊥ := by
  ext z w
  · constructor
    · rintro ⟨hz, y, hy, hzy⟩
      cases z with
      | inl u =>
          simp [pendantPartLabel] at hz
      | inr k =>
          have hkl : k = l := by
            simpa [pendantPartLabel] using hz
          subst k
          cases y with
          | inl u =>
              simp [pendantPartLabel] at hy
          | inr j =>
              have hjl : j = l := by
                simpa [pendantPartLabel] using hy
              subst j
              exact
                ((pendantExtension H a).loopless
                  (Sum.inr l)
                  ((pendantGluedSubgraph H a M use).adj_sub
                    hzy)).elim
    · simp
  · rw [adj_withinPart]
    constructor
    · rintro ⟨hz, hw, hzw⟩
      exact ((pendantExtension H a).loopless _
        ((pendantGluedSubgraph H a M use).adj_sub
          (by
            cases z with
            | inl u =>
                simp [pendantPartLabel] at hz
            | inr k =>
                have hkl : k = l := by
                  simpa [pendantPartLabel] using hz
                subst k
                cases w with
                | inl u =>
                    simp [pendantPartLabel] at hw
                | inr j =>
                    have hjl : j = l := by
                      simpa [pendantPartLabel] using hw
                    subst j
                    exact hzw))).elim
    · simp

theorem pendantGluedSubgraph_isUR
    {L : Type*}
    [Fintype C] [Fintype L] [DecidableEq L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : IsUniquelyRestricted M)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts) :
    IsUniquelyRestricted
      (pendantGluedSubgraph H a M use) := by
  have hmatch :=
    pendantGluedSubgraph_isMatching
      H a M use hM.1 ha hfree
  apply isUR_of_bridge_partition
    pendantPartLabel hmatch
  · intro u v huv hpart
    exact pendant_cross_part_isBridge
      H a huv hpart
  · intro o
    cases o with
    | none =>
        rw [withinPart_pendantGlued_none_eq_corePart
          H a M use hM.1 ha hfree]
        exact pendantCorePart_isUR H a hM
    | some l =>
        rw [withinPart_pendantGlued_some_eq_bot
          H a M use l]
        constructor
        · intro v hv
          simp at hv
        · intro N _ hverts
          ext v w
          · simpa using
              congrArg (fun s : Set (C ⊕ L) ↦ v ∈ s)
                hverts
          · constructor
            · intro hvw
              have hv : v ∈ N.verts :=
                N.edge_vert hvw
              rw [hverts] at hv
              simp at hv
            · simp

theorem edgeNcard_pendantCorePart
    {L : Type*} [Fintype C] [Fintype L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) :
    (pendantCorePart H a M).edgeSet.ncard =
      M.edgeSet.ncard := by
  exact edgeNcard_map_embedding M
    (pendantCoreEmbedding H a)

theorem edgeNcard_pendantLeafUnion
    {L : Type*} [Fintype C] [Fintype L]
    (H : SimpleGraph C) (a : L → C)
    (use : Set L) :
    (pendantLeafUnion H a use).edgeSet.ncard =
      use.ncard := by
  classical
  have hset :
      (pendantLeafUnion H a use).edgeSet =
        (fun l : use ↦
          s(Sum.inl (a l.1), Sum.inr l.1)) ''
          Set.univ := by
    ext e
    simp [pendantLeafUnion, pendantLeafPart,
      Subgraph.edgeSet_iSup]
  rw [hset, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ]
    exact Nat.card_coe_set_eq use
  · intro l k h
    apply Subtype.ext
    exact pendantEdgeMap_injective a h

theorem edgeNcard_pendantGluedSubgraph
    {L : Type*} [Fintype C] [Fintype L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : M.IsMatching)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts) :
    (pendantGluedSubgraph H a M use).edgeSet.ncard =
      M.edgeSet.ncard + use.ncard := by
  rw [pendantGluedSubgraph, Subgraph.edgeSet_sup]
  rw [Set.ncard_union_eq
    (edgeSet_disjoint_of_support_disjoint
      (pendantCore_leaf_support_disjoint
        H a M use hM ha hfree))]
  rw [edgeNcard_pendantCorePart,
    edgeNcard_pendantLeafUnion]

def selectedFlexible
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (M : (graph H R root attach).Subgraph) :
    Set F :=
  {i | i.1 ∈ selectedAttachment M}

theorem selectedFlexible_ncard
    [Finite I]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (M : (graph H R root attach).Subgraph) :
    (selectedFlexible F M).ncard =
      (selectedAttachment M ∩ F).ncard := by
  have himage :
      Subtype.val '' selectedFlexible F M =
        selectedAttachment M ∩ F := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.2⟩
    · rintro ⟨hi, hiF⟩
      exact ⟨⟨i, hiF⟩, hi, rfl⟩
  calc
    (selectedFlexible F M).ncard =
        (Subtype.val '' selectedFlexible F M).ncard := by
      symm
      exact Set.ncard_image_of_injective _
        Subtype.val_injective
    _ = (selectedAttachment M ∩ F).ncard := by
      rw [himage]

theorem selectedFlexible_attach_injOn
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (M : URMatching (graph H R root attach)) :
    Set.InjOn
      (fun i : F ↦ attach i.1)
      (selectedFlexible F M.1) := by
  intro i hi j hj hij
  apply Subtype.ext
  exact selectedAttachment_attach_injOn M hi hj hij

theorem selectedFlexible_core_free
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (M : URMatching (graph H R root attach))
    (i : F) (hi : i ∈ selectedFlexible F M.1) :
    attach i.1 ∉ (starCoreURMatching M).1.verts :=
  starCore_free_of_selectedAttachment M i.1 hi

def starEncode
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (M : URMatching (graph H R root attach)) :
    URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)) :=
  ⟨pendantGluedSubgraph H
      (fun i : F ↦ attach i.1)
      (starCoreURMatching M).1
      (selectedFlexible F M.1),
    pendantGluedSubgraph_isUR H
      (fun i : F ↦ attach i.1)
      (starCoreURMatching M).1
      (selectedFlexible F M.1)
      (starCoreURMatching M).2
      (selectedFlexible_attach_injOn F M)
      (selectedFlexible_core_free F M)⟩

theorem starEncode_card
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (M : URMatching (graph H R root attach)) :
    (starEncode H R root attach F M).card =
      (starCoreURMatching M).card +
        (selectedAttachment M.1 ∩ F).ncard := by
  change
    (pendantGluedSubgraph H
      (fun i : F ↦ attach i.1)
      (starCoreURMatching M).1
      (selectedFlexible F M.1)).edgeSet.ncard = _
  rw [edgeNcard_pendantGluedSubgraph H
    (fun i : F ↦ attach i.1)
    (starCoreURMatching M).1
    (selectedFlexible F M.1)
    (starCoreURMatching M).2.1
    (selectedFlexible_attach_injOn F M)
    (selectedFlexible_core_free F M)]
  exact congrArg
    ((starCoreURMatching M).card + ·)
    (selectedFlexible_ncard F M.1)

theorem starEncode_bound
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (M : URMatching (graph H R root attach)) :
    M.card ≤
      (∑ i, nuUR (R i)) +
        (starEncode H R root attach F M).card := by
  have hdecomp :=
    starMatching_card_decomposition M
  have hcharge :=
    branch_charges_sum_le F hflex M
  have hencode :=
    starEncode_card H R root attach F M
  omega

/--
Concrete realization of equation (2) for the canonical assembly.  The
forward map replaces precisely the selected flexible attachment bridges by
pendant edges.  The reverse map replaces each selected pendant edge by the
corresponding attachment bridge and uses a root-avoiding optimum inside that
branch.
-/
noncomputable def starURCompression
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i)) :
    URCompression
      (graph H R root attach)
      (pendantExtension H
        (fun i : F ↦ attach i.1)) where
  base := ∑ i, nuUR (R i)
  encode := starEncode H R root attach F
  decode := starLift H R root attach F
  encode_bound := starEncode_bound
    H R root attach F hflex
  decode_bound := by
    intro N
    rw [starLift_card
      H R root attach F hflex N]

/--
Equation (2), with both inequalities discharged by the concrete matching
maps above.
-/
theorem nuUR_starAssembly_eq
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i)) :
    nuUR (graph H R root attach) =
      (∑ i, nuUR (R i)) +
        nuUR
          (pendantExtension H
            (fun i : F ↦ attach i.1)) :=
  (starURCompression
    H R root attach F hflex).nuUR_eq

@[simp]
theorem pendantCoreURMatching_adj
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a))
    (u v : C) :
    (pendantCoreURMatching N).1.Adj u v ↔
      N.1.Adj (Sum.inl u) (Sum.inl v) := by
  simp [pendantCoreURMatching, pendantCoreWithin,
    adj_withinPart, pendantPartLabel]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact h
  · intro h
    exact
      ⟨(pendantExtension_inl_adj
          H a u v).mp (N.1.adj_sub h),
        rfl, rfl, h⟩

theorem pendantCoreURMatching_root_free
    {L : Type*}
    [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L]
    {H : SimpleGraph C} {a : L → C}
    (N : URMatching (pendantExtension H a))
    (r : C)
    (hr : Sum.inl r ∉ N.1.verts) :
    r ∉ (pendantCoreURMatching N).1.verts := by
  intro hroot
  obtain ⟨v, hrv, -⟩ :=
    (pendantCoreURMatching N).2.1 hroot
  exact hr (N.1.edge_vert
    ((pendantCoreURMatching_adj N r v).mp hrv))

theorem gluedSubgraph_coreVertex_free
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (M₀ : H.Subgraph)
    (M : ∀ i, (R i).Subgraph)
    (use : Set I)
    (hM₀ : M₀.IsMatching)
    (hM : ∀ i, (M i).IsMatching)
    (hattach : Set.InjOn attach use)
    (hcoreFree :
      ∀ i ∈ use, attach i ∉ M₀.verts)
    (hrootFree :
      ∀ i ∈ use, root i ∉ (M i).verts)
    (r : C)
    (hrcore : r ∉ M₀.verts)
    (hrattach : ∀ i ∈ use, attach i ≠ r) :
    Sum.inl r ∉
      (gluedSubgraph H R root attach
        M₀ M use).verts := by
  intro hr
  have hmatch :=
    gluedSubgraph_isMatching H R root attach
      M₀ M use hM₀ hM hattach hcoreFree hrootFree
  obtain ⟨z, hrz, -⟩ := hmatch hr
  cases z with
  | inl c =>
      have hrc : M₀.Adj r c :=
        (gluedSubgraph_core_adj
          H R root attach M₀ M use r c).mp hrz
      exact hrcore (M₀.edge_vert hrc)
  | inr z =>
      obtain ⟨i, x⟩ := z
      have hdata :=
        (gluedSubgraph_core_branch_adj
          H R root attach M₀ M use r i x).mp hrz
      exact (hrattach i hdata.1 hdata.2.1.symm).elim

theorem pendantGluedSubgraph_coreVertex_free
    {L : Type*}
    [Fintype C] [Fintype L]
    (H : SimpleGraph C) (a : L → C)
    (M : H.Subgraph) (use : Set L)
    (hM : M.IsMatching)
    (ha : Set.InjOn a use)
    (hfree : ∀ l ∈ use, a l ∉ M.verts)
    (r : C)
    (hrcore : r ∉ M.verts)
    (hrattach : ∀ l ∈ use, a l ≠ r) :
    Sum.inl r ∉
      (pendantGluedSubgraph H a M use).verts := by
  intro hr
  have hmatch :=
    pendantGluedSubgraph_isMatching
      H a M use hM ha hfree
  obtain ⟨z, hrz, -⟩ := hmatch hr
  cases z with
  | inl c =>
      have hrc : M.Adj r c :=
        (pendantGluedSubgraph_core_adj
          H a M use r c).mp hrz
      exact hrcore (M.edge_vert hrc)
  | inr l =>
      have hdata :=
        (pendantGluedSubgraph_core_leaf_adj
          H a M use r l).mp hrz
      exact (hrattach l hdata.1 hdata.2.symm).elim

theorem selectedFlexible_away_from_root
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    {H : SimpleGraph C}
    {R : ∀ i, SimpleGraph (X i)}
    {root : ∀ i, X i}
    {attach : I → C}
    (F : Set I)
    (M : URMatching (graph H R root attach))
    (r : C)
    (hr : Sum.inl r ∉ M.1.verts) :
    ∀ i ∈ selectedFlexible F M.1,
      attach i.1 ≠ r := by
  intro i hi hir
  apply hr
  have hiM :
      M.1.Adj
        (Sum.inl (attach i.1))
        (Sum.inr ⟨i.1, root i.1⟩) :=
    hi
  rw [hir] at hiM
  exact M.1.edge_vert hiM

theorem starEncode_root_free
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (M : URMatching (graph H R root attach))
    (r : C)
    (hr : Sum.inl r ∉ M.1.verts) :
    Sum.inl r ∉
      (starEncode H R root attach F M).1.verts := by
  apply pendantGluedSubgraph_coreVertex_free
    H (fun i : F ↦ attach i.1)
    (starCoreURMatching M).1
    (selectedFlexible F M.1)
    (starCoreURMatching M).2.1
    (selectedFlexible_attach_injOn F M)
    (selectedFlexible_core_free F M)
    r
  · intro hroot
    obtain ⟨v, hrv, -⟩ :=
      (starCoreURMatching M).2.1 hroot
    exact hr (M.1.edge_vert
      ((starCoreURMatching_adj M r v).mp hrv))
  · exact selectedFlexible_away_from_root
      F M r hr

theorem liftedUse_away_from_root
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    {F : Set I}
    [Fintype F] [DecidableEq F]
    {H : SimpleGraph C}
    {attach : I → C}
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (r : C)
    (hr : Sum.inl r ∉ N.1.verts) :
    ∀ i ∈ liftedUse N.1, attach i ≠ r := by
  intro i hi hir
  obtain ⟨l, hl, rfl⟩ := hi
  apply hr
  change N.1.Adj
    (Sum.inl (attach l.1)) (Sum.inr l) at hl
  rw [hir] at hl
  exact N.1.edge_vert hl

theorem starLift_root_free
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (N : URMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1)))
    (r : C)
    (hr : Sum.inl r ∉ N.1.verts) :
    Sum.inl r ∉
      (starLift H R root attach F N).1.verts := by
  classical
  apply gluedSubgraph_coreVertex_free
    H R root attach
    (pendantCoreURMatching N).1
    (fun i ↦ (liftedBranchMatching R root N i).1)
    (liftedUse N.1)
    (pendantCoreURMatching N).2.1
    (fun i ↦ (liftedBranchMatching R root N i).2.1)
    (liftedUse_attach_injOn N)
    (fun i hi ↦ liftedUse_core_free N i hi)
    (fun i hi ↦
      liftedBranchMatching_root_free
        R root N i hi)
    r
  · exact pendantCoreURMatching_root_free N r hr
  · exact liftedUse_away_from_root N r hr

/--
Root-avoiding analogue of `URCompression`.  Bundling the avoidance
certificates into the maps prevents equation (2)'s `J-r` identity from
silently using a matching that covers the deleted root.
-/
structure RootURCompression
    {Y Z : Type*}
    [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    (G : SimpleGraph Y) (r : Y)
    (J : SimpleGraph Z) (q : Z) where
  base : ℕ
  encode :
    RootAvoidingURMatching G r →
      RootAvoidingURMatching J q
  decode :
    RootAvoidingURMatching J q →
      RootAvoidingURMatching G r
  encode_bound :
    ∀ M, M.card ≤ base + (encode M).card
  decode_bound :
    ∀ N, base + N.card ≤ (decode N).card

theorem RootURCompression.cUR_eq
    {Y Z : Type*}
    [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    {G : SimpleGraph Y} {r : Y}
    {J : SimpleGraph Z} {q : Z}
    (K : RootURCompression G r J q) :
    cUR G r = K.base + cUR J q := by
  apply Nat.le_antisymm
  · obtain ⟨M, hM⟩ :=
      exists_rootAvoidingURMatching_card_eq_cUR G r
    calc
      cUR G r = M.card := hM.symm
      _ ≤ K.base + (K.encode M).card :=
        K.encode_bound M
      _ ≤ K.base + cUR J q :=
        Nat.add_le_add_left
          (K.encode M).card_le_cUR K.base
  · obtain ⟨N, hN⟩ :=
      exists_rootAvoidingURMatching_card_eq_cUR J q
    calc
      K.base + cUR J q =
          K.base + N.card := by rw [hN]
      _ ≤ (K.decode N).card :=
        K.decode_bound N
      _ ≤ cUR G r :=
        (K.decode N).card_le_cUR

def starRootEncode
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (r : C)
    (M :
      RootAvoidingURMatching
        (graph H R root attach) (Sum.inl r)) :
    RootAvoidingURMatching
      (pendantExtension H
        (fun i : F ↦ attach i.1))
      (Sum.inl r) :=
  ⟨starEncode H R root attach F M.1,
    starEncode_root_free
      H R root attach F M.1 r M.2⟩

noncomputable def starRootDecode
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (r : C)
    (N :
      RootAvoidingURMatching
        (pendantExtension H
          (fun i : F ↦ attach i.1))
        (Sum.inl r)) :
    RootAvoidingURMatching
      (graph H R root attach) (Sum.inl r) :=
  ⟨starLift H R root attach F N.1,
    starLift_root_free
      H R root attach F N.1 r N.2⟩

noncomputable def starRootURCompression
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (r : C) :
    RootURCompression
      (graph H R root attach) (Sum.inl r)
      (pendantExtension H
        (fun i : F ↦ attach i.1)) (Sum.inl r) where
  base := ∑ i, nuUR (R i)
  encode := starRootEncode
    H R root attach F r
  decode := starRootDecode
    H R root attach F r
  encode_bound := by
    intro M
    exact starEncode_bound
      H R root attach F hflex M.1
  decode_bound := by
    intro N
    rw [show
      (starRootDecode
        H R root attach F r N).card =
        (starLift
          H R root attach F N.1).card by rfl]
    rw [starLift_card
      H R root attach F hflex N.1]
    rfl

/--
The root-avoiding half of equation (2).  It is obtained from concrete
root-preserving encode/decode maps, not from the unrestricted equality.
-/
theorem cUR_starAssembly_eq
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (r : C) :
    cUR (graph H R root attach) (Sum.inl r) =
      (∑ i, nuUR (R i)) +
        cUR
          (pendantExtension H
            (fun i : F ↦ attach i.1))
          (Sum.inl r) :=
  (starRootURCompression
    H R root attach F hflex r).cUR_eq

/--
Equation (2)'s stated `J-r` form, using the already proved exact
correspondence between root-avoiding matchings and matchings of a deleted
vertex.
-/
theorem cUR_starAssembly_eq_nuUR_deleteVertex
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C)
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔ IsFlexible (R i) (root i))
    (r : C) :
    cUR (graph H R root attach) (Sum.inl r) =
      (∑ i, nuUR (R i)) +
        nuUR
          (deleteVertexGraph
            (pendantExtension H
              (fun i : F ↦ attach i.1))
            (Sum.inl r)) := by
  rw [cUR_starAssembly_eq
    H R root attach F hflex r]
  rw [cUR_eq_nuUR_deleteVertex]

end URBridge.StarAssembly
