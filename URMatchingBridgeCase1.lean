import Mathlib.Algebra.BigOperators.Fin
import URMatchingBridgeConcrete

/-!
# Rooted-branch induction: singleton root block

This module completes the matching-theoretic part of Case 1 in the proof of
the rooted-branch inequality.  The parent graph is represented by the
canonical `StarAssembly.graph` with:

* a one-vertex edgeless core;
* exactly two child branches; and
* both attachment edges incident with the unique core vertex.

The exact matching identities are derived from the concrete compression
theorems in `URMatchingBridgeConcrete`; they are not assumptions.

The final numerical theorem takes the equality

`parent weight = child₀ weight + child₁ weight + 2`

as an explicit hypothesis.  This isolates the standard edge/bridge-counting
fact from the novel matching argument and makes the trusted boundary visible.
-/

open scoped symmDiff

namespace URBridge.StarAssembly

open SimpleGraph

universe u v

/-! ## Small auxiliary stars -/

/-- The bottom subgraph is a uniquely restricted matching in every graph. -/
theorem bot_isUniquelyRestricted
    {Y : Type*} (G : SimpleGraph Y) :
    IsUniquelyRestricted (⊥ : G.Subgraph) := by
  constructor
  · intro y hy
    simp at hy
  · intro N _ hverts
    ext y z
    · simpa using
        congrArg (fun s : Set Y ↦ y ∈ s) hverts
    · constructor
      · intro hyz
        have hy : y ∈ N.verts := N.edge_vert hyz
        rw [hverts] at hy
        simp at hy
      · simp

/-- Every UR matching in the edgeless graph has zero edges. -/
theorem URMatching.card_eq_zero_of_bot
    {Y : Type*} [Finite Y]
    (M : URMatching (⊥ : SimpleGraph Y)) :
    M.card = 0 := by
  change M.1.edgeSet.ncard = 0
  have hedge : M.1.edgeSet = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ y z =>
        simp only [Subgraph.mem_edgeSet,
          Set.mem_empty_iff_false, iff_false]
        intro hyz
        simpa using M.1.adj_sub hyz
  rw [hedge]
  simp

/--
A matching in a star can select at most one pendant edge when all leaves have
the same attachment vertex.
-/
theorem selectedPendant_ncard_le_one_of_constant
    {L : Type*}
    [Fintype L] [DecidableEq L]
    (N : URMatching
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ()))) :
    (selectedPendant N.1).ncard ≤ 1 := by
  let S : Set L := selectedPendant N.1
  have hinj :
      Set.InjOn (fun _ : L ↦ ()) S := by
    intro l hl k hk _
    change N.1.Adj
      (Sum.inl ()) (Sum.inr l) at hl
    change N.1.Adj
      (Sum.inl ()) (Sum.inr k) at hk
    have hleaf :
        (Sum.inr l : Unit ⊕ L) = Sum.inr k :=
      N.2.1.eq_of_adj_left hl hk
    exact Sum.inr.inj hleaf
  have hmap :
      Set.MapsTo (fun _ : L ↦ ())
        S Set.univ := by
    intro l _
    exact Set.mem_univ _
  have hncard :=
    Set.ncard_le_ncard_of_injOn
      (fun _ : L ↦ ()) hmap hinj
  simpa [S] using hncard

/-- A root-avoiding matching in a star selects no pendant edge. -/
theorem selectedPendant_eq_empty_of_center_free
    {L : Type*}
    [Fintype L] [DecidableEq L]
    (N : RootAvoidingURMatching
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ()))
      (Sum.inl ())) :
    selectedPendant N.1.1 = ∅ := by
  ext l
  constructor
  · intro hl
    exfalso
    apply N.2
    change N.1.1.Adj
      (Sum.inl ()) (Sum.inr l) at hl
    exact N.1.1.edge_vert hl
  · simp

/-- Avoiding the center of an auxiliary star forces the empty matching. -/
theorem cUR_pendantStar_center_eq_zero
    {L : Type*}
    [Fintype L] [DecidableEq L] :
    cUR
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ()))
      (Sum.inl ()) = 0 := by
  let J :=
    pendantExtension
      (⊥ : SimpleGraph Unit)
      (fun _ : L ↦ ())
  obtain ⟨N, hN⟩ :=
    exists_rootAvoidingURMatching_card_eq_cUR
      J (Sum.inl ())
  have hdecomp :=
    pendantURMatching_card_decomposition N.1
  have hcore :
      (pendantCoreURMatching N.1).card = 0 :=
    URMatching.card_eq_zero_of_bot
      (pendantCoreURMatching N.1)
  have hselected :
      selectedPendant N.1.1 = ∅ :=
    selectedPendant_eq_empty_of_center_free N
  have hcard : N.card = 0 := by
    change N.1.card = 0
    rw [hdecomp, hcore, hselected]
    simp
  calc
    cUR J (Sum.inl ()) = N.card := hN.symm
    _ = 0 := hcard

/-- The UR matching number of an auxiliary star is at most one. -/
theorem nuUR_pendantStar_le_one
    {L : Type*}
    [Fintype L] [DecidableEq L] :
    nuUR
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ())) ≤ 1 := by
  let J :=
    pendantExtension
      (⊥ : SimpleGraph Unit)
      (fun _ : L ↦ ())
  obtain ⟨N, hN⟩ :=
    exists_URMatching_card_eq_nuUR J
  have hdecomp :=
    pendantURMatching_card_decomposition N
  have hcore :
      (pendantCoreURMatching N).card = 0 :=
    URMatching.card_eq_zero_of_bot
      (pendantCoreURMatching N)
  have hselected :
      (selectedPendant N.1).ncard ≤ 1 :=
    selectedPendant_ncard_le_one_of_constant N
  calc
    nuUR J = N.card := hN.symm
    _ = (selectedPendant N.1).ncard := by
      omega
    _ ≤ 1 := hselected

/-- An auxiliary star with no leaves has UR matching number zero. -/
theorem nuUR_pendantStar_eq_zero_of_not_nonempty
    {L : Type*}
    [Fintype L] [DecidableEq L]
    (hL : ¬ Nonempty L) :
    nuUR
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ())) = 0 := by
  let J :=
    pendantExtension
      (⊥ : SimpleGraph Unit)
      (fun _ : L ↦ ())
  obtain ⟨N, hN⟩ :=
    exists_URMatching_card_eq_nuUR J
  have hdecomp :=
    pendantURMatching_card_decomposition N
  have hcore :
      (pendantCoreURMatching N).card = 0 :=
    URMatching.card_eq_zero_of_bot
      (pendantCoreURMatching N)
  have hselected :
      selectedPendant N.1 = ∅ := by
    ext l
    exact (hL ⟨l⟩).elim
  have hcard : N.card = 0 := by
    rw [hdecomp, hcore, hselected]
    simp
  calc
    nuUR J = N.card := hN.symm
    _ = 0 := hcard

/-- A chosen leaf supplies a one-edge UR matching in an auxiliary star. -/
theorem one_le_nuUR_pendantStar
    {L : Type*}
    [Fintype L] [DecidableEq L]
    (l₀ : L) :
    1 ≤
      nuUR
        (pendantExtension
          (⊥ : SimpleGraph Unit)
          (fun _ : L ↦ ())) := by
  let H : SimpleGraph Unit := ⊥
  let a : L → Unit := fun _ ↦ ()
  let M₀ : H.Subgraph := ⊥
  let use : Set L := {l₀}
  have hM₀ : IsUniquelyRestricted M₀ := by
    simpa [M₀] using bot_isUniquelyRestricted H
  have hinj : Set.InjOn a use := by
    intro l hl k hk _
    have hl₀ : l = l₀ := by
      simpa [use] using hl
    have hk₀ : k = l₀ := by
      simpa [use] using hk
    exact hl₀.trans hk₀.symm
  have hfree :
      ∀ l ∈ use, a l ∉ M₀.verts := by
    intro l _
    simp [M₀]
  let Msub :=
    pendantGluedSubgraph H a M₀ use
  have hMsub :
      IsUniquelyRestricted Msub := by
    exact pendantGluedSubgraph_isUR
      H a M₀ use hM₀ hinj hfree
  let M : URMatching (pendantExtension H a) :=
    ⟨Msub, hMsub⟩
  have hcount :=
    edgeNcard_pendantGluedSubgraph
      H a M₀ use hM₀.1 hinj hfree
  have hcard : M.card = 1 := by
    change Msub.edgeSet.ncard = 1
    simpa [Msub, M₀, use] using hcount
  have hle : M.card ≤ nuUR (pendantExtension H a) :=
    M.card_le_nuUR
  simpa [H, a, hcard] using hle

/-- A nonempty finite auxiliary star has UR matching number one. -/
theorem nuUR_pendantStar_eq_one_of_nonempty
    {L : Type*}
    [Fintype L] [DecidableEq L]
    (hL : Nonempty L) :
    nuUR
      (pendantExtension
        (⊥ : SimpleGraph Unit)
        (fun _ : L ↦ ())) = 1 := by
  apply Nat.le_antisymm
  · exact nuUR_pendantStar_le_one
  · obtain ⟨l₀⟩ := hL
    exact one_le_nuUR_pendantStar l₀

/-! ## The canonical two-child singleton-root assembly -/

/-- The canonical graph used when the root bridge-block is `{r}`. -/
def singletonRootGraph
    {X : Fin 2 → Type u}
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) :
    SimpleGraph (Unit ⊕ (Σ i, X i)) :=
  graph
    (⊥ : SimpleGraph Unit)
    R root (fun _ ↦ ())

/-- The flexible children, represented as the leaf type of the auxiliary star. -/
noncomputable def flexibleChildren
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) :
    Set (Fin 2) :=
  {i | IsFlexible (R i) (root i)}

/-- Equation (3.5): a matching avoiding the singleton root uses no attachment. -/
theorem cUR_singletonRootGraph_eq
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) :
    cUR (singletonRootGraph R root)
        (Sum.inl ()) =
      ∑ i, nuUR (R i) := by
  classical
  let F : Set (Fin 2) :=
    flexibleChildren R root
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hflex :
      ∀ i, i ∈ F ↔
        IsFlexible (R i) (root i) := by
    intro i
    simp [F, flexibleChildren]
  have hcompression :=
    cUR_starAssembly_eq
      (⊥ : SimpleGraph Unit)
      R root (fun _ ↦ ())
      F hflex ()
  have haux :
      cUR
        (pendantExtension
          (⊥ : SimpleGraph Unit)
          (fun _ : F ↦ ()))
        (Sum.inl ()) = 0 :=
    cUR_pendantStar_center_eq_zero
  rw [haux] at hcompression
  simpa [singletonRootGraph] using hcompression

/--
First line of equation (3.6): if both children are rigid, the auxiliary star
has no leaf and contributes zero.
-/
theorem nuUR_singletonRootGraph_eq_of_all_rigid
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (hrigid :
      ∀ i, IsRigid (R i) (root i)) :
    nuUR (singletonRootGraph R root) =
      ∑ i, nuUR (R i) := by
  classical
  let F : Set (Fin 2) :=
    flexibleChildren R root
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hflex :
      ∀ i, i ∈ F ↔
        IsFlexible (R i) (root i) := by
    intro i
    simp [F, flexibleChildren]
  have hFempty : ¬ Nonempty F := by
    rintro ⟨⟨i, hi⟩⟩
    have hiFlexible :
        IsFlexible (R i) (root i) := by
      simpa [F, flexibleChildren] using hi
    exact
      (not_isFlexible_and_isRigid
        (R i) (root i))
        ⟨hiFlexible, hrigid i⟩
  have haux :
      nuUR
        (pendantExtension
          (⊥ : SimpleGraph Unit)
          (fun _ : F ↦ ())) = 0 := by
    exact
      nuUR_pendantStar_eq_zero_of_not_nonempty
        hFempty
  have hcompression :=
    nuUR_starAssembly_eq
      (⊥ : SimpleGraph Unit)
      R root (fun _ ↦ ())
      F hflex
  rw [haux] at hcompression
  simpa [singletonRootGraph] using hcompression

/--
Second line of equation (3.6): a flexible child creates a nonempty auxiliary
star, whose optimum has exactly one edge.
-/
theorem nuUR_singletonRootGraph_eq_of_exists_flexible
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (hflexible :
      ∃ i, IsFlexible (R i) (root i)) :
    nuUR (singletonRootGraph R root) =
      (∑ i, nuUR (R i)) + 1 := by
  classical
  let F : Set (Fin 2) :=
    flexibleChildren R root
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hflex :
      ∀ i, i ∈ F ↔
        IsFlexible (R i) (root i) := by
    intro i
    simp [F, flexibleChildren]
  have hFnonempty : Nonempty F := by
    obtain ⟨i, hi⟩ := hflexible
    exact ⟨⟨i, by
      simpa [F, flexibleChildren] using hi⟩⟩
  have haux :
      nuUR
        (pendantExtension
          (⊥ : SimpleGraph Unit)
          (fun _ : F ↦ ())) = 1 := by
    exact
      nuUR_pendantStar_eq_one_of_nonempty
        hFnonempty
  have hcompression :=
    nuUR_starAssembly_eq
      (⊥ : SimpleGraph Unit)
      R root (fun _ ↦ ())
      F hflex
  rw [haux] at hcompression
  simpa [singletonRootGraph] using hcompression

/-- Two rigid children make the singleton-root parent flexible. -/
theorem singletonRootGraph_isFlexible_of_all_rigid
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (hrigid :
      ∀ i, IsRigid (R i) (root i)) :
    IsFlexible (singletonRootGraph R root)
      (Sum.inl ()) := by
  unfold IsFlexible
  rw [nuUR_singletonRootGraph_eq_of_all_rigid
    R root hrigid]
  rw [cUR_singletonRootGraph_eq R root]

/-- A flexible child makes the singleton-root parent rigid. -/
theorem singletonRootGraph_isRigid_of_exists_flexible
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i)
    (hflexible :
      ∃ i, IsFlexible (R i) (root i)) :
    IsRigid (singletonRootGraph R root)
      (Sum.inl ()) := by
  unfold IsRigid
  rw [nuUR_singletonRootGraph_eq_of_exists_flexible
    R root hflexible]
  rw [cUR_singletonRootGraph_eq R root]

/-! ## Case 1 induction step -/

/--
The complete Case 1 step, apart from the standard edge/bridge-count identity.

The explicit hypothesis `hweight` is equation (3.7).  The conclusion records
both the state of the parent and the corresponding sharp inequality.
-/
theorem singletonRoot_case
    {X : Fin 2 → Type u}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (child : ∀ i, RootedBranch (V := X i))
    (hIH :
      ∀ i,
        (IsFlexible (child i).graph (child i).root →
          (child i).weight ≤ 6 * (child i).a) ∧
        (IsRigid (child i).graph (child i).root →
          (child i).weight + 3 ≤ 6 * (child i).a))
    (hweight :
      edgeCount
          (singletonRootGraph
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)) +
        bridgeCount
          (singletonRootGraph
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)) + 2 =
        (child 0).weight + (child 1).weight + 2) :
    let G :=
      singletonRootGraph
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
    (IsFlexible G (Sum.inl ()) ∧
        edgeCount G + bridgeCount G + 2 ≤
          6 * nuUR G) ∨
      (IsRigid G (Sum.inl ()) ∧
        edgeCount G + bridgeCount G + 2 + 3 ≤
          6 * nuUR G) := by
  classical
  dsimp only
  let G :=
    singletonRootGraph
      (fun i ↦ (child i).graph)
      (fun i ↦ (child i).root)
  have hweight' :
      edgeCount G + bridgeCount G + 2 =
        (child 0).weight + (child 1).weight + 2 := by
    simpa [G] using hweight
  rcases (child 0).flexible_or_rigid with hflex₀ | hrigid₀
  · have hweak₀ :
        (child 0).weight ≤ 6 * (child 0).a :=
      (hIH 0).1 hflex₀
    rcases (child 1).flexible_or_rigid with hflex₁ | hrigid₁
    · have hweak₁ :
          (child 1).weight ≤ 6 * (child 1).a :=
        (hIH 1).1 hflex₁
      have hsome :
          ∃ i, IsFlexible
            (child i).graph (child i).root :=
        ⟨0, hflex₀⟩
      have hstate :
          IsRigid G (Sum.inl ()) := by
        simpa [G] using
          singletonRootGraph_isRigid_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
      have hnu :
          nuUR G =
            (child 0).a + (child 1).a + 1 := by
        have h :=
          nuUR_singletonRootGraph_eq_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
        simpa [G, RootedBranch.a,
          Fin.sum_univ_two] using h
      right
      refine ⟨hstate, ?_⟩
      exact Arithmetic.singleton_root_has_flexible
        hnu hweight' hweak₀ hweak₁
    · have hstrong₁ :
          (child 1).weight + 3 ≤
            6 * (child 1).a :=
        (hIH 1).2 hrigid₁
      have hweak₁ :
          (child 1).weight ≤ 6 * (child 1).a := by
        omega
      have hsome :
          ∃ i, IsFlexible
            (child i).graph (child i).root :=
        ⟨0, hflex₀⟩
      have hstate :
          IsRigid G (Sum.inl ()) := by
        simpa [G] using
          singletonRootGraph_isRigid_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
      have hnu :
          nuUR G =
            (child 0).a + (child 1).a + 1 := by
        have h :=
          nuUR_singletonRootGraph_eq_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
        simpa [G, RootedBranch.a,
          Fin.sum_univ_two] using h
      right
      refine ⟨hstate, ?_⟩
      exact Arithmetic.singleton_root_has_flexible
        hnu hweight' hweak₀ hweak₁
  · have hstrong₀ :
        (child 0).weight + 3 ≤ 6 * (child 0).a :=
      (hIH 0).2 hrigid₀
    rcases (child 1).flexible_or_rigid with hflex₁ | hrigid₁
    · have hweak₀ :
          (child 0).weight ≤ 6 * (child 0).a := by
        omega
      have hweak₁ :
          (child 1).weight ≤ 6 * (child 1).a :=
        (hIH 1).1 hflex₁
      have hsome :
          ∃ i, IsFlexible
            (child i).graph (child i).root :=
        ⟨1, hflex₁⟩
      have hstate :
          IsRigid G (Sum.inl ()) := by
        simpa [G] using
          singletonRootGraph_isRigid_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
      have hnu :
          nuUR G =
            (child 0).a + (child 1).a + 1 := by
        have h :=
          nuUR_singletonRootGraph_eq_of_exists_flexible
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hsome
        simpa [G, RootedBranch.a,
          Fin.sum_univ_two] using h
      right
      refine ⟨hstate, ?_⟩
      exact Arithmetic.singleton_root_has_flexible
        hnu hweight' hweak₀ hweak₁
    · have hstrong₁ :
          (child 1).weight + 3 ≤
            6 * (child 1).a :=
        (hIH 1).2 hrigid₁
      have hallRigid :
          ∀ i, IsRigid
            (child i).graph (child i).root := by
        intro i
        fin_cases i
        · exact hrigid₀
        · exact hrigid₁
      have hstate :
          IsFlexible G (Sum.inl ()) := by
        simpa [G] using
          singletonRootGraph_isFlexible_of_all_rigid
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hallRigid
      have hnu :
          nuUR G =
            (child 0).a + (child 1).a := by
        have h :=
          nuUR_singletonRootGraph_eq_of_all_rigid
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            hallRigid
        simpa [G, RootedBranch.a,
          Fin.sum_univ_two] using h
      left
      refine ⟨hstate, ?_⟩
      exact Arithmetic.singleton_root_two_rigid
        hnu hweight' hstrong₀ hstrong₁

end URBridge.StarAssembly
