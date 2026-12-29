# Results

Each file quotes the numbered statement from the [paper](../paper/crystallographic_pinning.pdf) and checks the named theorems, including their transitive axioms. Click a number for the certificate or a module for the proof. A result can use several theorems. The checks apply to their Lean types.

| Result | Title | Proof modules |
| --- | --- | --- |
| [Proposition 1.2](Proposition_1_2_IntervalStructure.lean) | Interval structure | [Paper](../Crystal/Paper.lean) |
| [Theorem 1.3](Theorem_1_3_CrystallographicPinning.lean) | Crystallographic pinning | [Paper](../Crystal/Paper.lean), [Statement](../Crystal/Statement.lean), [Theorem](../Crystal/Theorem.lean), [Isolation](../Crystal/Isolation.lean), [Angular](../Crystal/Angular.lean) |
| [Proposition 2.3](Proposition_2_3_EndpointIsolation.lean) | Endpoint isolation | [Isolation](../Crystal/Isolation.lean), [Disk](../Crystal/Disk.lean) |
| [Proposition 2.5](Proposition_2_5_Extraction.lean) | Extraction | [Jump](../Crystal/Jump.lean) |
| [Proposition 2.6](Proposition_2_6_Exclusion.lean) | Exclusion | [Build](../Crystal/Build.lean), [Jump](../Crystal/Jump.lean) |
| [Lemma 3.1](Lemma_3_1_StrongComparison.lean) | Strong comparison | [Front](../Crystal/Front.lean) |
| [Lemma 3.2](Lemma_3_2_EndStates.lean) | End states | [Estimates](../Crystal/Estimates.lean), [Front](../Crystal/Front.lean) |
| [Lemma 3.3](Lemma_3_3_DividedDifferencesOnTheTails.lean) | Divided differences on the tails | [Estimates](../Crystal/Estimates.lean) |
| [Lemma 3.4](Lemma_3_4_BoundsForTheDiscreteDiffusionOperator.lean) | Bounds for the discrete diffusion operator | [Estimates](../Crystal/Estimates.lean) |
| [Lemma 3.5](Lemma_3_5_ComparisonAndLinearEstimates.lean) | Comparison and linear estimates | [Preliminaries](../Crystal/Preliminaries.lean), [LocalCurve](../Crystal/LocalCurve.lean), [Estimates](../Crystal/Estimates.lean), [Operator](../Crystal/Operator.lean), [Inverse](../Crystal/Inverse.lean), [Mass](../Crystal/Mass.lean) |
| [Lemma 3.6](Lemma_3_6_GreatestSubsolution.lean) | Greatest subsolution | [Perron](../Crystal/Perron.lean), [Continuum](../Crystal/Continuum.lean) |
| [Lemma 3.7](Lemma_3_7_BoundsForUniformlyStrictSubsolutions.lean) | Bounds for uniformly strict subsolutions | [Preliminaries](../Crystal/Preliminaries.lean), [Sign](../Crystal/Sign.lean), [Strict](../Crystal/Strict.lean) |
| [Lemma 3.8](Lemma_3_8_ExclusionOfUniformlyStrictSubsolutions.lean) | Exclusion of uniformly strict subsolutions | [Sign](../Crystal/Sign.lean), [Strict](../Crystal/Strict.lean), [Perron](../Crystal/Perron.lean) |
| [Lemma 3.9](Lemma_3_9_OrderFromAFiniteInterval.lean) | Order from a finite interval | [Defect](../Crystal/Defect.lean), [Sign](../Crystal/Sign.lean) |
| [Lemma 3.10](Lemma_3_10_NearbySolutionsAndTheirOrder.lean) | Nearby solutions and their order | [Preliminaries](../Crystal/Preliminaries.lean), [Nearby](../Crystal/Nearby.lean), [Defect](../Crystal/Defect.lean), [Sign](../Crystal/Sign.lean) |
| [Lemma 3.11](Lemma_3_11_ACommonSubsequence.lean) | A common subsequence | [Selection](../Crystal/Selection.lean) |
| [Proposition 4.1](Proposition_4_1_TheModifiedEquation.lean) | The modified equation | [Radii](../Crystal/Radii.lean), [LocalCurve](../Crystal/LocalCurve.lean), [Analytic](../Crystal/Analytic.lean), [Phase](../Crystal/Phase.lean), [Disk](../Crystal/Disk.lean), [Complexify](../Crystal/Complexify.lean), [Correct](../Crystal/Correct.lean) |
| [Proposition 4.2](Proposition_4_2_ReductionToAScalarEquation.lean) | Reduction to a scalar equation | [Radii](../Crystal/Radii.lean), [LocalCurve](../Crystal/LocalCurve.lean), [Phase](../Crystal/Phase.lean), [Disk](../Crystal/Disk.lean) |
| [Proposition 4.3](Proposition_4_3_SignOfTheDefect.lean) | Sign of the defect | [Defect](../Crystal/Defect.lean) |
| [Lemma 4.4](Lemma_4_4_ContinuationInTheParameter.lean) | Continuation in the parameter | [Kernel](../Crystal/Kernel.lean), [Analytic](../Crystal/Analytic.lean), [Nearby](../Crystal/Nearby.lean) |
| [Lemma 4.5](Lemma_4_5_NontrivialKernel.lean) | Nontrivial kernel | [Kernel](../Crystal/Kernel.lean) |
| [Lemma 4.6](Lemma_4_6_NonnegativeElementsInTheRange.lean) | Nonnegative elements in the range | [Simple](../Crystal/Simple.lean), [Strict](../Crystal/Strict.lean) |
| [Lemma 4.7](Lemma_4_7_PositivityAndSimplicity.lean) | Positivity and simplicity | [Simple](../Crystal/Simple.lean), [Phase](../Crystal/Phase.lean), [Correct](../Crystal/Correct.lean) |
| [Lemma 4.8](Lemma_4_8_InvertibilityAfterModificationAtOneSite.lean) | Invertibility after modification at one site | [Phase](../Crystal/Phase.lean), [Complexify](../Crystal/Complexify.lean) |
| [Lemma 4.9](Lemma_4_9_NonpositivityOfTheDefect.lean) | Nonpositivity of the defect | [Sign](../Crystal/Sign.lean) |
| [Lemma 4.10](Lemma_4_10_OrderAtNegativeParameters.lean) | Order at negative parameters | [Defect](../Crystal/Defect.lean) |
| [Proposition 5.2](Proposition_5_2_MaximumPrinciple.lean) | Maximum principle | [Initial](../Crystal/Initial.lean), [Heart](../Crystal/Heart.lean) |
| [Proposition 5.3](Proposition_5_3_FiniteControlAndAnInteriorDisk.lean) | Finite control and an interior disk | [Interior](../Crystal/Interior.lean), [Box](../Crystal/Box.lean), [Control](../Crystal/Control.lean), [Rise](../Crystal/Rise.lean), [Score](../Crystal/Score.lean), [Isolation](../Crystal/Isolation.lean) |
| [Lemma 5.5](Lemma_5_5_ProducingAPeak.lean) | Producing a peak | [Initial](../Crystal/Initial.lean), [Peak](../Crystal/Peak.lean) |
| [Lemma 5.6](Lemma_5_6_MovingAPeak.lean) | Moving a peak | [Peak](../Crystal/Peak.lean) |
| [Lemma 5.7](Lemma_5_7_RecoveryFromFinitelyManyParameters.lean) | Recovery from finitely many parameters | [Initial](../Crystal/Initial.lean) |
| [Lemma 5.8](Lemma_5_8_AbsenceOfHolomorphicConstraints.lean) | Absence of holomorphic constraints | [Heart](../Crystal/Heart.lean), [Flat](../Crystal/Flat.lean), [Reduce](../Crystal/Reduce.lean) |
| [Lemma 5.9](Lemma_5_9_RecoveryOnAnOpenNeighbourhood.lean) | Recovery on an open neighbourhood | [Heart](../Crystal/Heart.lean) |
| [Lemma 5.10](Lemma_5_10_ExclusionOfInteriorPeakPoints.lean) | Exclusion of interior peak points | [Initial](../Crystal/Initial.lean), [Heart](../Crystal/Heart.lean) |
| [Lemma 5.11](Lemma_5_11_UniformBound.lean) | Uniform bound | [Tails](../Crystal/Tails.lean) |
| [Lemma 5.12](Lemma_5_12_ContractionOnTheTails.lean) | Contraction on the tails | [Estimates](../Crystal/Estimates.lean) |
| [Lemma 5.13](Lemma_5_13_SignOfTheImaginaryPart.lean) | Sign of the imaginary part | [Control](../Crystal/Control.lean) |
| [Lemma 5.14](Lemma_5_14_InteriorPoints.lean) | Interior points | [Score](../Crystal/Score.lean), [Interior](../Crystal/Interior.lean) |
| [Lemma 6.1](Lemma_6_1_SimultaneousLimits.lean) | Simultaneous limits | [Tilt](../Crystal/Tilt.lean), [Transition](../Crystal/Transition.lean) |
| [Lemma 6.2](Lemma_6_2_TheLimitingParameterAndTheTwoAlternatives.lean) | The limiting parameter and the two alternatives | [Tilt](../Crystal/Tilt.lean), [Direction](../Crystal/Direction.lean) |
| [Lemma 6.3](Lemma_6_3_PersistenceOfTransverseVariation.lean) | Persistence of transverse variation | [Tilt](../Crystal/Tilt.lean) |
| [Proposition 7.1](Proposition_7_1_Sliding.lean) | Sliding | [Supersolution](../Crystal/Supersolution.lean), [Jump](../Crystal/Jump.lean), [Sliding](../Crystal/Sliding.lean) |
| [Proposition 7.2](Proposition_7_2_ConstructionNearASingleDiscreteProfile.lean) | Construction near a single discrete profile | [Supersolution](../Crystal/Supersolution.lean), [Build](../Crystal/Build.lean) |
| [Lemma 7.3](Lemma_7_3_ComparisonOnTheTails.lean) | Comparison on the tails | [Sliding](../Crystal/Sliding.lean), [Jump](../Crystal/Jump.lean) |
| [Lemma 7.4](Lemma_7_4_NonemptinessOfTheSlideSet.lean) | Nonemptiness of T | [Jump](../Crystal/Jump.lean), [Sliding](../Crystal/Sliding.lean) |
| [Lemma 7.5](Lemma_7_5_UniformSeparation.lean) | Uniform separation | [Sliding](../Crystal/Sliding.lean) |
| [Lemma 7.6](Lemma_7_6_OpennessOfTheSlideSet.lean) | Openness of T | [Sliding](../Crystal/Sliding.lean) |
| [Lemma 7.7](Lemma_7_7_PersistenceOfTheOrder.lean) | Persistence of the order | [Persistence](../Crystal/Persistence.lean), [Build](../Crystal/Build.lean) |
| [Lemma 7.8](Lemma_7_8_CoefficientsOfTheResidual.lean) | Coefficients of the residual | [Expansion](../Crystal/Expansion.lean), [Bend](../Crystal/Bend.lean), [Row](../Crystal/Row.lean), [Uniform](../Crystal/Uniform.lean) |
| [Lemma 7.9](Lemma_7_9_ReductionToThePhaseCrossing.lean) | Reduction to the phase crossing | [Residual](../Crystal/Residual.lean), [Uniform](../Crystal/Uniform.lean) |
| [Lemma 7.10](Lemma_7_10_CancellationOfTheDrift.lean) | Cancellation of the drift | [Pair](../Crystal/Pair.lean), [Correct](../Crystal/Correct.lean) |
| [Lemma 7.11](Lemma_7_11_ConstructionAndBoundsForTheCorrections.lean) | Construction and bounds for the corrections | [Expansion](../Crystal/Expansion.lean), [Shape](../Crystal/Shape.lean), [Correct](../Crystal/Correct.lean), [Residual](../Crystal/Residual.lean) |
| [Lemma 7.12](Lemma_7_12_ExpansionAtThePhaseCrossing.lean) | Expansion at the phase crossing | [Shape](../Crystal/Shape.lean), [Correct](../Crystal/Correct.lean) |
| [Lemma 7.13](Lemma_7_13_WeightedSumOfSquares.lean) | Weighted sum of squares | [FourNeighbours](../Crystal/FourNeighbours.lean), [Transverse](../Crystal/Transverse.lean) |
| [Lemma 7.14](Lemma_7_14_PositivityOfTheMelnikovConstant.lean) | Positivity of the Melnikov constant | [FourNeighbours](../Crystal/FourNeighbours.lean), [Transverse](../Crystal/Transverse.lean), [Energy](../Crystal/Energy.lean), [Shape](../Crystal/Shape.lean) |
| [Proposition A.1](Proposition_A_1_BalanceAndSymmetry.lean) | Balance and symmetry | [Paper](../Crystal/Paper.lean), [Balance](../Crystal/Balance.lean), [Theorem](../Crystal/Theorem.lean) |
| [Proposition A.2](Proposition_A_2_TheClosedInterval.lean) | The closed interval | [Paper](../Crystal/Paper.lean), [Interval](../Crystal/Interval.lean) |
| [Lemma A.3](Lemma_A_3_EnergyMinimization.lean) | Energy minimization | [NormalizedMinimum](../Crystal/NormalizedMinimum.lean), [Minimum](../Crystal/Minimum.lean), [WidthBound](../Crystal/WidthBound.lean) |
| [Lemma A.4](Lemma_A_4_StationarityAtBalance.lean) | Stationarity at balance | [Variation](../Crystal/Variation.lean) |
| [Lemma A.5](Lemma_A_5_LimitsUnderVaryingShifts.lean) | Limits under varying shifts | [Balance](../Crystal/Balance.lean), [WidthBound](../Crystal/WidthBound.lean) |
| [Lemma A.6](Lemma_A_6_ExclusionOfSubharmonicProfiles.lean) | Exclusion of subharmonic profiles | [Endpoints](../Crystal/Endpoints.lean) |
| [Lemma A.7](Lemma_A_7_Attainment.lean) | Attainment | [Attainment](../Crystal/Attainment.lean), [Endpoints](../Crystal/Endpoints.lean) |
| [Lemma A.8](Lemma_A_8_OrderingTwoProfiles.lean) | Ordering two profiles | [Interval](../Crystal/Interval.lean) |
