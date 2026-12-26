# Sources and licenses

The [verification guide](../VERIFY.md#contributions-and-sources) describes the contributions to this result. [NOTICE](../NOTICE) gives the attribution for the external proofs.

The licenses below cover the respective third-party materials. No license is granted here for the author’s original contributions.

## Bundled libraries

The [Vendor](../Vendor/) directory contains the required library sources. [Complexity](../Vendor/Complexity/) and [ConvexUnfolding](../Vendor/ConvexUnfolding/) come from the revision of Robert D. Barish’s formalization linked below.

| Library | License |
| --- | --- |
| [Robert D. Barish, Convex Polyhedron Edge Unfolding Complexity](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5) | [Apache 2.0](LICENSE-Barish) |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | [Mathlib.txt](Mathlib.txt) |
| [Plausible](https://github.com/leanprover-community/plausible) | [Plausible.txt](Plausible.txt) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | [LeanSearchClient.txt](LeanSearchClient.txt) |
| [ImportGraph](https://github.com/leanprover-community/import-graph) | [ImportGraph.txt](ImportGraph.txt) |
| [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4) | [ProofWidgets.txt](ProofWidgets.txt) |
| [Aesop](https://github.com/leanprover-community/aesop) | [Aesop.txt](Aesop.txt) |
| [Qq](https://github.com/leanprover-community/quote4) | [Qq.txt](Qq.txt) |
| [Batteries](https://github.com/leanprover-community/batteries) | [Batteries.txt](Batteries.txt) |

## Adapted proofs

[BoxController](../Bridge/BoxController.lean), [BoxSimulation](../Bridge/BoxSimulation.lean) and [GuardedMacros](../Bridge/GuardedMacros.lean) adapt Barish’s proofs of stack-machine simulation in [StackCompiler](../Vendor/Complexity/StackCompiler.lean), [StackPop](../Vendor/Complexity/StackPop.lean) and [StackSimulation](../Vendor/Complexity/StackSimulation.lean).

[RegTools.lean](../Vendor/ConvexUnfolding/Nets/Registered/RegTools.lean) retains the list operations used here, their proofs and the required imports.

## Static widget files

[Vendor/widget/js](../Vendor/widget/js) contains the five text resources included by the imported ProofWidgets modules. The [ofRpcMethod.js](../Vendor/widget/js/ofRpcMethod.js) bundle includes code from [react-fast-compare](https://github.com/FormidableLabs/react-fast-compare). Its [MIT notice](react-fast-compare.txt) is included here. Lean reads the files as strings. No JavaScript runtime or package installation is required for verification.

The [pinned Lean toolchain](../lean-toolchain), including its standard library and Lake, is the only external installation needed. It is distributed separately.

[Research announcement](../README.md) · [Checking the proof](../VERIFY.md)
