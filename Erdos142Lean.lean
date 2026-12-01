/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Combinatorics.ThreeAPFreeAffine
import Erdos142Lean.ForMathlib.LinearAlgebra.DualZModThree
import Erdos142Lean.ForMathlib.Fourier.ThreeAP
import Erdos142Lean.ForMathlib.Fourier.ThreeAPBalanced
import Erdos142Lean.ForMathlib.Fourier.SpectralPositivity
import Erdos142Lean.ForMathlib.Fourier.MomentComparison
import Erdos142Lean.ForMathlib.Fourier.Chang
import Erdos142Lean.KelleyMeka.Holder
import Erdos142Lean.KelleyMeka.Unbalancing
import Erdos142Lean.KelleyMeka.Sifting
import Erdos142Lean.KelleyMeka.Sampling
import Erdos142Lean.KelleyMeka.AlmostPeriodic
import Erdos142Lean.KelleyMeka.AlmostPeriodicLp
import Erdos142Lean.KelleyMeka.Smoothing
import Erdos142Lean.KelleyMeka.BohrAlmostPeriods
import Erdos142Lean.KelleyMeka.BohrIncrement
import Erdos142Lean.KelleyMeka.OneStep
import Erdos142Lean.KelleyMeka.OneStepParams
import Erdos142Lean.KelleyMeka.RelativeAlmostPeriodic
import Erdos142Lean.KelleyMeka.RelativeAlmostPeriodicMoment
import Erdos142Lean.KelleyMeka.LocalSmoothing
import Erdos142Lean.KelleyMeka.LocalBohrAlmostPeriods
import Erdos142Lean.KelleyMeka.LocalStep
import Erdos142Lean.KelleyMeka.Iteration
import Erdos142Lean.KelleyMeka.WeightedUnbalancing
import Erdos142Lean.KelleyMeka.HolderLifting
import Erdos142Lean.KelleyMeka.RelativeSifting
import Erdos142Lean.KelleyMeka.RelativeHolder
import Erdos142Lean.KelleyMeka.RelativeUnbalancing
import Erdos142Lean.KelleyMeka.TwoScaleLifting
import Erdos142Lean.KelleyMeka.HalvedBohr
import Erdos142Lean.KelleyMeka.RelativeStep2
import Erdos142Lean.KelleyMeka.RelativeSiftStep
import Erdos142Lean.KelleyMeka.RelativeStep4
import Erdos142Lean.KelleyMeka.RelativeIncrement
import Erdos142Lean.KelleyMeka.LocalizedPeriods
import Erdos142Lean.KelleyMeka.LocalizedStep
import Erdos142Lean.KelleyMeka.Bootstrap
import Erdos142Lean.KelleyMeka.BootstrapRg
import Erdos142Lean.KelleyMeka.IteratedSift
import Erdos142Lean.KelleyMeka.LocalizedStepRg
import Erdos142Lean.KelleyMeka.Params7
import Erdos142Lean.KelleyMeka.FullStep7
import Erdos142Lean.KelleyMeka.GroupBound7
import Erdos142Lean.KelleyMeka.Polylog7
import Erdos142Lean.KelleyMeka.Roth7
import Erdos142Lean.KelleyMeka.DeficitSteps
import Erdos142Lean.KelleyMeka.LocalizedStepRgD
import Erdos142Lean.KelleyMeka.RadiusControl
import Erdos142Lean.KelleyMeka.FullStep6
import Erdos142Lean.KelleyMeka.GroupBound6
import Erdos142Lean.KelleyMeka.Polylog6
import Erdos142Lean.KelleyMeka.Exp3
import Erdos142Lean.KelleyMeka.StepSupply
import Erdos142Lean.KelleyMeka.StepSupplyPow
import Erdos142Lean.Bohr.Weighted
import Erdos142Lean.Bohr.Multiples
import Erdos142Lean.Barrier.Sphere
import Erdos142Lean.KelleyMeka.Roth6
import Erdos142Lean.KelleyMeka.LogLog
import Erdos142Lean.KelleyMeka.Recenter
import Erdos142Lean.KelleyMeka.Params
import Erdos142Lean.KelleyMeka.FullStep
import Erdos142Lean.KelleyMeka.GroupBound
import Erdos142Lean.KelleyMeka.Polylog
import Erdos142Lean.KelleyMeka.PolylogPoly
import Erdos142Lean.KelleyMeka.Polylog12
import Erdos142Lean.KelleyMeka.Polylog9
import Erdos142Lean.KelleyMeka.Polylog10
import Erdos142Lean.KelleyMeka.Roth
import Erdos142Lean.KelleyMeka.BohrPeriods
import Erdos142Lean.KelleyMeka.Increment
import Erdos142Lean.ForMathlib.Combinatorics.SamplingHoeffding
import Erdos142Lean.ForMathlib.Combinatorics.SamplingMoment
import Erdos142Lean.CapSet.BiasIsotropic
import Erdos142Lean.CapSet.Bookkeeping
import Erdos142Lean.CapSet.ChevalleyQuad
import Erdos142Lean.CapSet.CapturedDeficiency
import Erdos142Lean.CapSet.CosetBound
import Erdos142Lean.CapSet.Deficiency
import Erdos142Lean.CapSet.DeficientGraph
import Erdos142Lean.CapSet.GraphIncrement
import Erdos142Lean.CapSet.Isotropic
import Erdos142Lean.CapSet.LevelSetIncrement
import Erdos142Lean.CapSet.JointBias
import Erdos142Lean.CapSet.GaussCount
import Erdos142Lean.CapSet.Meshulam
import Erdos142Lean.CapSet.MultiForm
import Erdos142Lean.CapSet.NormGraph
import Erdos142Lean.CapSet.NormGraphGF
import Erdos142Lean.Roth.Int
import Erdos142Lean.Roth.Incr
import Erdos142Lean.Roth.Iter
import Erdos142Lean.Bohr.Basic
import Erdos142Lean.Bohr.Bogolyubov
import Erdos142Lean.Bohr.ChangBogolyubov
import Erdos142Lean.Bohr.LocalRudin
import Erdos142Lean.Bohr.LocalChang
import Erdos142Lean.Bohr.LocalChangPoly
import Erdos142Lean.Bohr.LocalInvariance
import Erdos142Lean.Bohr.Invariance
import Erdos142Lean.Bourgain.Incr
import Erdos142Lean.Bourgain.Step
import Erdos142Lean.Bourgain.Iter
import Erdos142Lean.Bourgain.Doubling
import Erdos142Lean.Bourgain.Bound
import Erdos142Lean.Bourgain.Sharp

/-!
# Erdős 142 blocks: Meshulam's cap-set bound and the Roth and Bourgain bounds

Root module importing the whole library. See `Main` for the headline statements.
-/
