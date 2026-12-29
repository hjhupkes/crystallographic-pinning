# Definitions

Each numbered file states the definition from the [paper](../paper/crystallographic_pinning.pdf) and proves its Lean formulation. The integer $k$ indexes the site $h_* k$ of the rational lattice.

| Definition | Title | Lean source |
| --- | --- | --- |
| [Definition 1.1](Definition_1_1_PinnedProfiles.lean) | Pinned profiles | [`Admissible`](../Crystal/Paper.lean), [`PinnedProfile`](../Crystal/Paper.lean), [`pinning`](../Crystal/Paper.lean) |
| [Definition 2.1](Definition_2_1_DiscretePinnedProfile.lean) | Discrete pinned profile | [`Front`](../Crystal/Front.lean) |
| [Definition 2.2](Definition_2_2_ComplexAndOrderedIsolation.lean) | Complex and ordered isolation | [`LocallyAlone`](../Crystal/Disk.lean), [`OrderedIsolation`](../Crystal/Tilt.lean) |
| [Definition 2.4](Definition_2_4_TransverseTransition.lean) | Transverse transition | [`Transition`](../Crystal/Transition.lean) |
| [Definition 5.1](Definition_5_1_DisksInTheSolutionSet.lean) | Disks in the solution set | [`DiskIn`](../Crystal/Initial.lean) |
| [Definition 5.4](Definition_5_4_PerfectKernel.lean) | Perfect kernel | [`heart`](../Crystal/Heart.lean) |

## Further notation

- [The square grid, rational directions and rotations](implicit_definitions/GridAndDirections.lean)
- [The cubic, its divided differences and the linearization](implicit_definitions/Linearization.lean)
- [The modified equation, the local curve and its defect](implicit_definitions/ScalarDefect.lean)
- [The solution set, finite strips and the peak polynomial](implicit_definitions/ComplexSolutions.lean)
- [Transverse shifts and first crossings](implicit_definitions/TiltedProfiles.lean)
- [The phase, the corrections and the Melnikov constant](implicit_definitions/Corrections.lean)
- [The balanced action and its first variation](implicit_definitions/BalancedAction.lean)
