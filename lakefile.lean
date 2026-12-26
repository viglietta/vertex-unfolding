import Lake
open Lake DSL

package vertexDecision where
  moreLeanArgs := #["-j1", "-M3072"]

lean_lib Mathlib where
  srcDir := "Vendor"
  globs := #[.submodules `Mathlib]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

lean_lib Support where
  srcDir := "Vendor"
  globs := #[
    .andSubmodules `Aesop, .submodules `Batteries, .submodules `ImportGraph,
    .andSubmodules `LeanSearchClient, .andSubmodules `Plausible,
    .submodules `ProofWidgets, .andSubmodules `Qq]

lean_lib Barish where
  srcDir := "Vendor"
  globs := #[.submodules `Complexity, .submodules `ConvexUnfolding]

lean_lib Foundations where
  srcDir := "Shared/Foundations"
  globs := #[.submodules `Bloom]

lean_lib Constructions where
  srcDir := "Shared/Constructions"
  globs := #[.submodules `Blooming]

@[default_target]
lean_lib VertexUnfolding where
  globs := #[
    .submodules `Bridge,
    .andSubmodules `Flare,
    .one `IntegerFamily,
    .one `Results,
    .submodules `SingleCut,
    .one `ValidAlternative,
    .one `ValidCriterion,
    .one `ValidEnumerate,
    .one `ValidExpose,
    .one `ValidForms,
    .one `ValidGate,
    .one `ValidGeometry,
    .one `ValidGraph,
    .one `ValidInput,
    .one `ValidLine,
    .one `ValidLinks,
    .one `ValidMachine,
    .one `ValidMass,
    .one `ValidPlanes,
    .one `ValidProjection,
    .one `ValidRows,
    .one `ValidSeparate,
    .one `ValidSphere,
    .one `VertexCanonical,
    .submodules `VertexDecision,
    .one `VertexDecode,
    .submodules `VertexMachine]

@[default_target]
lean_lib Audit
