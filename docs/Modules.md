# Theorem Index and Module Map

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

All twenty-two public comparison targets live in the `Dilute` namespace
(omitted from the table below). Model declarations are independently written in
[`Challenge.lean`](../Challenge.lean) and [`Gas/Model.lean`](../Gas/Model.lean)
(and downstream `Gas/` definitions) and checked for exact kernel equality by
[`scripts/Interface.lean`](../scripts/Interface.lean) and Lake Comparator.

## Public theorem index

| Topic | Statement (`Challenge.lean`) | Public proof (`Solution.lean`) | Core proof lemma |
| --- | --- | --- | --- |
| Normalization and centrality | [`named_probability`](../Challenge.lean#L181) | [Solution](../Solution.lean#L18) | [`norm_pos`](../Gas/Canonical.lean#L90) |
| Finite-box pair lower bound | [`two_names`](../Challenge.lean#L185) | [Solution](../Solution.lean#L24) | [`pair_lower`](../Gas/Pair.lean#L35) |
| Diffusive sequence witness | [`diffusion_examples`](../Challenge.lean#L189) | [Solution](../Solution.lean#L29) | [`nontrivial_examples`](../Gas/WindowData.lean#L43) |
| Full $N$-particle TV to ideal gas | [`B13`](../Challenge.lean#L194) | [Solution](../Solution.lean#L35) | [`full_tv`](../Gas/B13.lean#L67) |
| GEM(1) / $\mathrm{PD}(1)$ construction | [`stick_partition`](../Challenge.lean#L198) | [Solution](../Solution.lean#L41) | [`pd_normalized`](../Gas/PDsupport.lean#L49) |
| Joint $Q_{b,k} \otimes \mathrm{PD}(1)$ limit | [`short_long`](../Challenge.lean#L205) | [Solution](../Solution.lean#L49) | [`Dilution.F1`](../Gas/PDsupport.lean#L74) |
| Limiting TV gap to uniform $U_N$ | [`distance_from_uniform`](../Challenge.lean#L211) | [Solution](../Solution.lean#L57) | [`uniform_distance`](../Gas/UniformGap.lean#L60) |
| Uniqueness of induced permutation | [`deleting_names`](../Challenge.lean#L215) | [Solution](../Solution.lean#L63) | [`unique_induced`](../Gas/Deletion.lean#L26) |
| Fixed tags (`Diffusive` or `Growing`) | [`induced_uniform`](../Challenge.lean#L217) | [Solution](../Solution.lean#L66) | [`Diffusive.tags`](../Gas/TagWindow.lean#L16) |
| Subdiffusive `Growing` witness | [`below_diffusion`](../Challenge.lean#L219) | [Solution](../Solution.lean#L71) | [`fast_growing`](../Gas/TagWindow.lean#L42) |
| Symmetric-sector canonical trace | [`canonical_trace`](../Challenge.lean#L223) | [Solution](../Solution.lean#L76) | [`trace_identity`](../Gas/Boson.lean#L23) |
| Ideal-gas cycle factorization | [`ideal_cycles`](../Challenge.lean#L228) | [Solution](../Solution.lean#L82) | [`free_factor`](../Gas/FreeCycles.lean#L67) |
| Fixed-box $T = 0$ cooling limit | [`zero_temperature`](../Challenge.lean#L232) | [Solution](../Solution.lean#L87) | [`at_zero`](../Gas/Temperature.lean#L20) |
| Oscillating-ratio $P_2$ and $\mathrm{PD}(1)$ | [`diffusion_cycles`](../Challenge.lean#L235) | [Solution](../Solution.lean#L91) | [`Diffusive.cycles`](../Gas/RegularCycles.lean#L16) |
| Mesoscopic fixed-tag uniformity | [`K10`](../Challenge.lean#L243) | [Solution](../Solution.lean#L100) | [`Mesoscopic.tags`](../Gas/K10.lean#L48) |
| Mesoscopic pair limit $P_2 \to 1/2$ | [`K11_pair`](../Challenge.lean#L248) | [Solution](../Solution.lean#L106) | [`Mesoscopic.pair`](../Gas/SamplePair.lean#L47) |
| Mesoscopic ranked $\mathrm{PD}(1)$ limit | [`K11_ranked`](../Challenge.lean#L252) | [Solution](../Solution.lean#L111) | [`Mesoscopic.PD`](../Gas/K11.lean#L78) |
| Uniform finite-box fixed-tag bound | [`K12`](../Challenge.lean#L258) | [Solution](../Solution.lean#L118) | [`finite_window`](../Gas/K10.lean#L25) |
| Uniform finite-box $P_2 \ge 1/4$ | [`K12_pair`](../Challenge.lean#L263) | [Solution](../Solution.lean#L124) | [`window_quarter`](../Gas/RegularCycles.lean#L37) |
| Power-law subdiffusive witness | [`power_example`](../Challenge.lean#L269) | [Solution](../Solution.lean#L131) | [`power_result`](../Gas/PowerBox.lean#L36) |
| Strict gap bounds $0 < D_b < 1$ | [`finite_gap`](../Challenge.lean#L274) | [Solution](../Solution.lean#L137) | [`overlap_bound`](../Gas/PoissonOverlap.lean#L112) |
| Absolute-temperature diffusive limits | [`thermal_diffusion`](../Challenge.lean#L280) | [Solution](../Solution.lean#L144) | [`absolute_results`](../Gas/ThermalLimit.lean#L70) |

## Upstream provenance of `BH/` modules

The 13 modules in [`BH/`](../BH/) are reused or adapted from the companion
Apache-2.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25576090), commit
`7a1e0cbc6633c42036516b65c4211b0ca1f0aad2`):

* **Verbatim upstream modules (5):** [`BH/Model.lean`](../BH/Model.lean),
  [`BH/Equilibrium.lean`](../BH/Equilibrium.lean),
  [`BH/TwoTime.lean`](../BH/TwoTime.lean),
  [`BH/KineticControl.lean`](../BH/KineticControl.lean), and
  [`BH/Sectors.lean`](../BH/Sectors.lean).
* **Adapted or extracted modules (8):**
  [`BH/ChoicesOfPaths.lean`](../BH/ChoicesOfPaths.lean) and
  [`BH/PathTrace.lean`](../BH/PathTrace.lean) retain the finite resampling and
  repulsive path-trace foundations;
  [`BH/Compression.lean`](../BH/Compression.lean),
  [`BH/Insertion.lean`](../BH/Insertion.lean),
  [`BH/Line.lean`](../BH/Line.lean),
  [`BH/Packets.lean`](../BH/Packets.lean),
  [`BH/SmallBox.lean`](../BH/SmallBox.lean), and
  [`BH/Stopping.lean`](../BH/Stopping.lean) extract finite-volume slab
  compression, creation-operator insertion, periodic random-walk bounds, and
  local-density lemmas from upstream `BH/LocalDensity.lean` and related files.

All 352 modules in [`Gas/`](../Gas/), together with
[`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean),
are new to this repository.

## Complete proof dependency map

Below are all 365 modules imported by [`Solution.lean`](../Solution.lean)
(366 modules total in the `Solution` closure), listed in topological order
grouped by mathematical stage (`Gas.` prefix omitted). Neither
[`Challenge.lean`](../Challenge.lean) nor [`scripts/Interface.lean`](../scripts/Interface.lean)
is imported by any proof module.

### Model, canonical trace, and free diffusion

* **Lattice model, symmetrization, energy, and matrix inequalities:**
  [Model](../Gas/Model.lean), [BH.Model](../BH/Model.lean),
  [BH.Equilibrium](../BH/Equilibrium.lean), [BH.TwoTime](../BH/TwoTime.lean),
  [BH.KineticControl](../BH/KineticControl.lean), [BH.Sectors](../BH/Sectors.lean)
* **One-dimensional modes and 3D continuum theta limit:**
  [Fourier](../Gas/Fourier.lean), [Frequency](../Gas/Frequency.lean),
  [Theta](../Gas/Theta.lean), [Continuum](../Gas/Continuum.lean)
* **Path representation, Green functions, and bridge switching:**
  [BH.ChoicesOfPaths](../BH/ChoicesOfPaths.lean), [BH.PathTrace](../BH/PathTrace.lean),
  [Green](../Gas/Green.lean), [Bridge](../Gas/Bridge.lean),
  [Replace](../Gas/Replace.lean), [Switch](../Gas/Switch.lean)
* **Named heat traces and partial symmetrization:**
  [BH.Compression](../BH/Compression.lean), [Canonical](../Gas/Canonical.lean),
  [Labels](../Gas/Labels.lean), [Energy](../Gas/Energy.lean),
  [Restrict](../Gas/Restrict.lean), [Drop](../Gas/Drop.lean),
  [Form](../Gas/Form.lean), [Equilibrium](../Gas/Equilibrium.lean),
  [Sandwich](../Gas/Sandwich.lean)
* **Particle insertion increments and endpoint heat bounds:**
  [Regime](../Gas/Regime.lean), [BH.Insertion](../BH/Insertion.lean),
  [Whole](../Gas/Whole.lean), [Width](../Gas/Width.lean),
  [Cost](../Gas/Cost.lean), [Vacuum](../Gas/Vacuum.lean),
  [Removal](../Gas/Removal.lean), [Polar](../Gas/Polar.lean),
  [Midpoint](../Gas/Midpoint.lean), [BH.Line](../BH/Line.lean),
  [TwoHalves](../Gas/TwoHalves.lean)

### Two-path exchange and swap contraction

* **Heat kernels and single-time contact charges:**
  [Positions](../Gas/Positions.lean), [Heat](../Gas/Heat.lean),
  [Marginal](../Gas/Marginal.lean), [Exposure](../Gas/Exposure.lean),
  [Local](../Gas/Local.lean), [Diffusion](../Gas/Diffusion.lean),
  [Clock](../Gas/Clock.lean), [Span](../Gas/Span.lean),
  [Levy](../Gas/Levy.lean), [Moment](../Gas/Moment.lean)
* **Exponential moments, interval cuts, and exceptional weights:**
  [Meter](../Gas/Meter.lean), [Spill](../Gas/Spill.lean),
  [Integrated](../Gas/Integrated.lean), [Drain](../Gas/Drain.lean),
  [Loop](../Gas/Loop.lean), [Exchange](../Gas/Exchange.lean),
  [Pay](../Gas/Pay.lean), [Cut](../Gas/Cut.lean),
  [AtCut](../Gas/AtCut.lean), [Overrun](../Gas/Overrun.lean),
  [Control](../Gas/Control.lean)
* **Clipped swap ratios and conjugacy-class second moments:**
  [Panel](../Gas/Panel.lean), [Floor](../Gas/Floor.lean),
  [Clip](../Gas/Clip.lean), [Omit](../Gas/Omit.lean),
  [Stable](../Gas/Stable.lean), [Join](../Gas/Join.lean),
  [Overlap](../Gas/Overlap.lean), [Pinned](../Gas/Pinned.lean),
  [Class](../Gas/Class.lean), [Collect](../Gas/Collect.lean),
  [Quadratic](../Gas/Quadratic.lean), [Aligned](../Gas/Aligned.lean),
  [Regular](../Gas/Regular.lean), [Smoothing](../Gas/Smoothing.lean)
* **Ultra-cold swap-defect contraction:**
  [Swing](../Gas/Swing.lean), [SwingMat](../Gas/SwingMat.lean),
  [Blocks](../Gas/Blocks.lean), [Attenuate](../Gas/Attenuate.lean),
  [Cold](../Gas/Cold.lean)

### Closed cycles compared against the ideal gas

* **Scattering trials and Jastrow many-body states:**
  [Variation](../Gas/Variation.lean), [Potential](../Gas/Potential.lean),
  [Gradient](../Gas/Gradient.lean), [Scatter](../Gas/Scatter.lean),
  [Directions](../Gas/Directions.lean), [Jastrow](../Gas/Jastrow.lean),
  [Remainder](../Gas/Remainder.lean), [Moves](../Gas/Moves.lean),
  [Star](../Gas/Star.lean), [Small](../Gas/Small.lean),
  [Expand](../Gas/Expand.lean), [Fibres](../Gas/Fibres.lean),
  [Trial](../Gas/Trial.lean), [Coupling](../Gas/Coupling.lean)
* **Variational energy, depletion, and partially symmetrized traces:**
  [Leading](../Gas/Leading.lean), [Errors](../Gas/Errors.lean),
  [Variational](../Gas/Variational.lean), [Tuning](../Gas/Tuning.lean),
  [Ground](../Gas/Ground.lean), [Ensemble](../Gas/Ensemble.lean),
  [EdgeTest](../Gas/EdgeTest.lean), [Displace](../Gas/Displace.lean),
  [Pressure](../Gas/Pressure.lean), [Depletion](../Gas/Depletion.lean),
  [Box](../Gas/Box.lean), [ThermalBox](../Gas/ThermalBox.lean),
  [Bath](../Gas/Bath.lean), [Invariant](../Gas/Invariant.lean)
* **Tag positions, entropy bounds, and flat-tag condensation:**
  [SplitGen](../Gas/SplitGen.lean), [Ratio](../Gas/Ratio.lean),
  [TagPositions](../Gas/TagPositions.lean), [EnsembleTrace](../Gas/EnsembleTrace.lean),
  [Compare](../Gas/Compare.lean), [Mixed](../Gas/Mixed.lean),
  [Entropy](../Gas/Entropy.lean), [Condensed](../Gas/Condensed.lean),
  [Specified](../Gas/Specified.lean), [Oscillation](../Gas/Oscillation.lean),
  [Flat](../Gas/Flat.lean)
* **Zero-mode vs. full symmetric projection difference:**
  [Orbit](../Gas/Orbit.lean), [Projection](../Gas/Projection.lean),
  [Basis](../Gas/Basis.lean), [Projector](../Gas/Projector.lean),
  [Multiplier](../Gas/Multiplier.lean), [Correlator](../Gas/Correlator.lean),
  [Selection](../Gas/Selection.lean), [SymTrace](../Gas/SymTrace.lean)
* **Thermal tangents, eigenspace reconstruction, and high-energy tail:**
  [Tangent](../Gas/Tangent.lean), [Slopes](../Gas/Slopes.lean),
  [Residual](../Gas/Residual.lean), [ResidualBound](../Gas/ResidualBound.lean),
  [EndCost](../Gas/EndCost.lean), [Endpoints](../Gas/Endpoints.lean),
  [Pinning](../Gas/Pinning.lean), [OneMode](../Gas/OneMode.lean),
  [Window](../Gas/Window.lean), [CrossModes](../Gas/CrossModes.lean),
  [Spectrum](../Gas/Spectrum.lean), [Reconstruct](../Gas/Reconstruct.lean),
  [ModeTail](../Gas/ModeTail.lean), [Closed](../Gas/Closed.lean)
* **Joining bounded and diverging diffusion ratios:**
  [ColdLimit](../Gas/ColdLimit.lean), [UniformShort](../Gas/UniformShort.lean)

### Total variation lifting, uniform gap, and $\mathrm{PD}(1)$

* **Partition weights, closed cycles, extraction, and coalescence:**
  [Shapes](../Gas/Shapes.lean), [Weights](../Gas/Weights.lean),
  [ClassMean](../Gas/ClassMean.lean), [CycleLen](../Gas/CycleLen.lean),
  [Census](../Gas/Census.lean), [Marked](../Gas/Marked.lean),
  [Concatenate](../Gas/Concatenate.lean), [FreeCycles](../Gas/FreeCycles.lean),
  [Extract](../Gas/Extract.lean), [Coalesce](../Gas/Coalesce.lean),
  [Smooth](../Gas/Smooth.lean), [SizeBias](../Gas/SizeBias.lean)
* **Merge-path residuals and full-group TV lifting:**
  [Bank](../Gas/Bank.lean), [Debt](../Gas/Debt.lean),
  [LongMean](../Gas/LongMean.lean), [Accumulate](../Gas/Accumulate.lean),
  [Target](../Gas/Target.lean), [Lift](../Gas/Lift.lean),
  [CountBag](../Gas/CountBag.lean)
* **Binomial moments, Poisson inversion, and `B13`:**
  [Run](../Gas/Run.lean), [Factorial](../Gas/Factorial.lean),
  [Inversion](../Gas/Inversion.lean), [Poisson](../Gas/Poisson.lean),
  [Joint](../Gas/Joint.lean), [CountLimit](../Gas/CountLimit.lean),
  [ShortTest](../Gas/ShortTest.lean), [Expense](../Gas/Expense.lean),
  [B13](../Gas/B13.lean)
* **Infinite uniform product, ranking, and GEM(1) stick breaking:**
  [Draws](../Gas/Draws.lean), [Bins](../Gas/Bins.lean),
  [Rank](../Gas/Rank.lean), [Masses](../Gas/Masses.lean),
  [Sticks](../Gas/Sticks.lean), [PD](../Gas/PD.lean),
  [FirstStick](../Gas/FirstStick.lean), [StickError](../Gas/StickError.lean),
  [UniformPD](../Gas/UniformPD.lean)
* **Limiting uniform distance and finite short-cycle reweighting:**
  [UniformJoint](../Gas/UniformJoint.lean), [Reweight](../Gas/Reweight.lean),
  [ProductGap](../Gas/ProductGap.lean), [UniformBound](../Gas/UniformBound.lean),
  [UniformGap](../Gas/UniformGap.lean), [WeightedDebt](../Gas/WeightedDebt.lean),
  [FiniteChange](../Gas/FiniteChange.lean)
* **Joint convergence on $\mathbb{N}^k \times \ell^1$ and support of $\mathrm{PD}(1)$:**
  [JointAtom](../Gas/JointAtom.lean), [JointMeasure](../Gas/JointMeasure.lean),
  [Truncated](../Gas/Truncated.lean), [Portmanteau](../Gas/Portmanteau.lean),
  [F1](../Gas/F1.lean), [PDsupport](../Gas/PDsupport.lean)

### Finite-box pair bound, fixed tags, and bounded-population cooling

* **Averaged exchange costs, mesh limit, and `two_names`:**
  [Average](../Gas/Average.lean), [AllCharges](../Gas/AllCharges.lean),
  [MeshBound](../Gas/MeshBound.lean), [Limit](../Gas/Limit.lean),
  [Pair](../Gas/Pair.lean), [WindowData](../Gas/WindowData.lean)
* **First return, deletion, and quantitative tag uniformization:**
  [ShortTag](../Gas/ShortTag.lean), [FirstHit](../Gas/FirstHit.lean),
  [Deletion](../Gas/Deletion.lean), [TagMix](../Gas/TagMix.lean),
  [SwapNorm](../Gas/SwapNorm.lean), [CapPowers](../Gas/CapPowers.lean),
  [SwapScale](../Gas/SwapScale.lean), [CapSlope](../Gas/CapSlope.lean),
  [Growing](../Gas/Growing.lean), [TagWindow](../Gas/TagWindow.lean)
* **Small boxes, bounded-population cooling, and $T = 0$:**
  [TinyBox](../Gas/TinyBox.lean), [WinterBound](../Gas/WinterBound.lean),
  [Winter](../Gas/Winter.lean), [ZeroTemp](../Gas/ZeroTemp.lean),
  [Narrow](../Gas/Narrow.lean)

### Mesoscopic local estimates and two-wing tails

* **Finite-volume canonical energy and local density upper bounds:**
  [BH.Packets](../BH/Packets.lean), [BH.SmallBox](../BH/SmallBox.lean),
  [BH.Stopping](../BH/Stopping.lean), [Bulk](../Gas/Bulk.lean),
  [BulkQuad](../Gas/BulkQuad.lean), [BulkStep](../Gas/BulkStep.lean),
  [BulkEnergy](../Gas/BulkEnergy.lean), [BulkCosts](../Gas/BulkCosts.lean),
  [BulkInsert](../Gas/BulkInsert.lean), [BulkDensity](../Gas/BulkDensity.lean)
* **Heat-packet tests, removal energy, and local density lower bounds:**
  [RateTools](../Gas/RateTools.lean), [Spatial](../Gas/Spatial.lean),
  [CellLine](../Gas/CellLine.lean), [SegmentDrop](../Gas/SegmentDrop.lean),
  [SubsetWeight](../Gas/SubsetWeight.lean), [HeatPacket](../Gas/HeatPacket.lean),
  [HeatLaplacian](../Gas/HeatLaplacian.lean), [HeatPrice](../Gas/HeatPrice.lean),
  [HeatDemand](../Gas/HeatDemand.lean), [RateFloor](../Gas/RateFloor.lean),
  [RateLoss](../Gas/RateLoss.lean), [BulkRate](../Gas/BulkRate.lean),
  [LocalRows](../Gas/LocalRows.lean), [DemandSize](../Gas/DemandSize.lean),
  [BulkLower](../Gas/BulkLower.lean)
* **Slow test functions and path-removal exponential bounds:**
  [Soft](../Gas/Soft.lean), [SoftTags](../Gas/SoftTags.lean),
  [SoftForms](../Gas/SoftForms.lean), [SoftTail](../Gas/SoftTail.lean),
  [SoftMoment](../Gas/SoftMoment.lean), [BulkRemoval](../Gas/BulkRemoval.lean),
  [SoftEstimate](../Gas/SoftEstimate.lean), [SoftSlab](../Gas/SoftSlab.lean),
  [MarkedCut](../Gas/MarkedCut.lean), [WindowFilms](../Gas/WindowFilms.lean)
* **Free heat decay, two-wing setup, and curried limit order:**
  [PathProduct](../Gas/PathProduct.lean), [Layers](../Gas/Layers.lean),
  [HeatTilt](../Gas/HeatTilt.lean), [HeatDecay](../Gas/HeatDecay.lean),
  [Halo](../Gas/Halo.lean), [Wing](../Gas/Wing.lean),
  [Padding](../Gas/Padding.lean), [WingBound](../Gas/WingBound.lean),
  [Trials](../Gas/Trials.lean), [TrialTail](../Gas/TrialTail.lean)

### Determinantal missed-set bound and 3D resistance

* **Row expansions, cancellation, and color averaging:**
  [DetRows](../Gas/DetRows.lean), [DetLoss](../Gas/DetLoss.lean),
  [DetPool](../Gas/DetPool.lean), [DetAverage](../Gas/DetAverage.lean),
  [DetTilt](../Gas/DetTilt.lean)
* **Rank-one updates, resistance, and exponential tail:**
  [RankOne](../Gas/RankOne.lean), [DetEnergy](../Gas/DetEnergy.lean),
  [DetLaw](../Gas/DetLaw.lean), [DetResistance](../Gas/DetResistance.lean),
  [DetBound](../Gas/DetBound.lean), [DetBarrier](../Gas/DetBarrier.lean),
  [DetMax](../Gas/DetMax.lean), [DetTail](../Gas/DetTail.lean)
* **Uniform 3D cubic resistance, staggered cells, and overlap balls:**
  [CubicResistance](../Gas/CubicResistance.lean), [Channels](../Gas/Channels.lean),
  [Typical](../Gas/Typical.lean), [Face](../Gas/Face.lean),
  [ProbeBall](../Gas/ProbeBall.lean), [Abundance](../Gas/Abundance.lean),
  [Cells](../Gas/Cells.lean), [CellScale](../Gas/CellScale.lean)

### Repulsive marking and two-sided path rewiring

* **Alternating positivity and conditional-odds mark law:**
  [Clearance](../Gas/Clearance.lean), [Repulsive](../Gas/Repulsive.lean),
  [WeakGas](../Gas/WeakGas.lean), [Offset](../Gas/Offset.lean),
  [PartialZ](../Gas/PartialZ.lean), [ZRows](../Gas/ZRows.lean),
  [ZTelescope](../Gas/ZTelescope.lean), [MarkLaw](../Gas/MarkLaw.lean)
* **Single-path deviations, endpoint bounds, and mark supply:**
  [PathStat](../Gas/PathStat.lean), [PathDeviations](../Gas/PathDeviations.lean),
  [WingTime](../Gas/WingTime.lean), [TipTest](../Gas/TipTest.lean),
  [TipUpper](../Gas/TipUpper.lean), [MarkMoment](../Gas/MarkMoment.lean),
  [Coins](../Gas/Coins.lean), [Thick](../Gas/Thick.lean)
* **Endpoint packing and screened contact sums:**
  [Packing](../Gas/Packing.lean), [Screen](../Gas/Screen.lean),
  [WingGrid](../Gas/WingGrid.lean), [WingRead](../Gas/WingRead.lean),
  [ScreenPrice](../Gas/ScreenPrice.lean), [BallNet](../Gas/BallNet.lean),
  [Spacing](../Gas/Spacing.lean), [PriceSum](../Gas/PriceSum.lean)
* **Decongestion, external clouds, displacement, and bridge floors:**
  [PackingHeat](../Gas/PackingHeat.lean), [Crowding](../Gas/Crowding.lean),
  [Decongest](../Gas/Decongest.lean), [TimeTest](../Gas/TimeTest.lean),
  [CloudCost](../Gas/CloudCost.lean), [Quiet](../Gas/Quiet.lean),
  [Departure](../Gas/Departure.lean), [MotionTest](../Gas/MotionTest.lean),
  [Ray](../Gas/Ray.lean), [RayLower](../Gas/RayLower.lean)
* **Maximal selection, resampling, and two-sided symmetry:**
  [Brush](../Gas/Brush.lean), [Select](../Gas/Select.lean),
  [MarkWings](../Gas/MarkWings.lean), [Rewire](../Gas/Rewire.lean),
  [RewireSelect](../Gas/RewireSelect.lean), [Resample](../Gas/Resample.lean),
  [Balance](../Gas/Balance.lean), [RewireFlow](../Gas/RewireFlow.lean),
  [Transport](../Gas/Transport.lean), [CommonFace](../Gas/CommonFace.lean),
  [Sew](../Gas/Sew.lean)

### Root excursions, empirical cycle distance, and endpoint assembly

* **Usable slots, root swaps, and destination collisions:**
  [Useful](../Gas/Useful.lean), [Excursion](../Gas/Excursion.lean),
  [RootTags](../Gas/RootTags.lean), [RootLaw](../Gas/RootLaw.lean),
  [DoubleRoute](../Gas/DoubleRoute.lean), [ExcursionSplit](../Gas/ExcursionSplit.lean),
  [Peak](../Gas/Peak.lean), [DoublePeak](../Gas/DoublePeak.lean)
* **Two-layer energy comparison and marked peak bound:**
  [ChannelEnergy](../Gas/ChannelEnergy.lean), [ChannelBound](../Gas/ChannelBound.lean),
  [PeakBound](../Gas/PeakBound.lean), [Paint](../Gas/Paint.lean),
  [PaintSymmetry](../Gas/PaintSymmetry.lean), [PaintCapacity](../Gas/PaintCapacity.lean)
* **Relabeling, recovery of unmarked cycles, and scale choice:**
  [Reserve](../Gas/Reserve.lean), [SampleTags](../Gas/SampleTags.lean),
  [SampleBias](../Gas/SampleBias.lean), [ReadMarks](../Gas/ReadMarks.lean),
  [CommonMarks](../Gas/CommonMarks.lean), [MarksCover](../Gas/MarksCover.lean),
  [RouteScale](../Gas/RouteScale.lean)
* **Mesh limit, long boxes, narrow boxes, and `K10` / `K12`:**
  [Draw](../Gas/Draw.lean), [Deficit](../Gas/Deficit.lean),
  [ExcursionMean](../Gas/ExcursionMean.lean), [RouteMean](../Gas/RouteMean.lean),
  [LongTags](../Gas/LongTags.lean), [UniformScale](../Gas/UniformScale.lean),
  [Temperature](../Gas/Temperature.lean), [K10](../Gas/K10.lean)
* **Empirical cycle fractions, variance identity, and `K11`:**
  [SampleCycles](../Gas/SampleCycles.lean), [SamplePair](../Gas/SamplePair.lean),
  [Shares](../Gas/Shares.lean), [ShareVariance](../Gas/ShareVariance.lean),
  [CompareSorted](../Gas/CompareSorted.lean), [SampleDust](../Gas/SampleDust.lean),
  [SampleDistance](../Gas/SampleDistance.lean), [SampleTest](../Gas/SampleTest.lean),
  [K11](../Gas/K11.lean)
* **Power example, symmetric trace, zero-temperature sequences, and strict gap:**
  [PowerBox](../Gas/PowerBox.lean), [RegularCycles](../Gas/RegularCycles.lean),
  [Boson](../Gas/Boson.lean), [ThermalRun](../Gas/ThermalRun.lean),
  [ThermalLimit](../Gas/ThermalLimit.lean), [PoissonOverlap](../Gas/PoissonOverlap.lean)
