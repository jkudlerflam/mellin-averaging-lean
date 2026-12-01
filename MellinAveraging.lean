-- Root import of the library.
import MellinAveraging.Basic
-- Mellin prescription, rank averaging, the main theorems
import MellinAveraging.Mellin
import MellinAveraging.RankAverage
import MellinAveraging.QuasiRandom
import MellinAveraging.PrimeNoise
import MellinAveraging.EdgeOperator
import MellinAveraging.Inputs
import MellinAveraging.Main
import MellinAveraging.Cumulants
import MellinAveraging.PlateauDefect
-- Hermite functions and the edge limit (App. A.1)
import MellinAveraging.Hermite.Functions
import MellinAveraging.Hermite.Kernel
import MellinAveraging.Hermite.Conventions
import MellinAveraging.Hermite.ClassicalMatching
import MellinAveraging.Hermite.EdgeLimit
import MellinAveraging.Hermite.AiryEdge
-- Tridiagonal model: path expansion and edge moments
import MellinAveraging.SAO.PathExpansion
import MellinAveraging.SAO.DiagonalAverage
import MellinAveraging.SAO.GaussianMoments
import MellinAveraging.SAO.EdgeMoments
import MellinAveraging.SAO.EdgeUniversality
import MellinAveraging.SAO.ThermalUI
-- GUE minors (App. A.2)
import MellinAveraging.Minors.FactorialRatio
import MellinAveraging.Minors.DeterminantalCov
import MellinAveraging.Minors.OffDiagonal
import MellinAveraging.Minors.CovarianceBound
-- Airy function bounds
import MellinAveraging.AiryBounds.RightTail
import MellinAveraging.AiryBounds.LeftTail
import MellinAveraging.AiryBounds.KernelBounds
-- Airy function, kernel and Airy-ensemble moments
import MellinAveraging.Airy.All

-- App. A.1: thermal moments of the GUE corners (EFBL)
import MellinAveraging.ThermalMoments.All

-- §4.2: the rank-L corner as a function of the phases, per-window localization
import MellinAveraging.CornerPhase
import MellinAveraging.CornerLocalize

-- I5 comparison route (FK covariance comparison, DE structural step, random-bond identity)
import MellinAveraging.I5Compare.Reduction
import MellinAveraging.I5Compare.BondSite
import MellinAveraging.I5Compare.RandomBond
-- I4: Gaussian average of the thermal product (exchange with the coupling series, growth)
import MellinAveraging.I4.GaussMatrix
import MellinAveraging.I4.OffDiagDomination
import MellinAveraging.I4.FKBound
-- Plateau Lindeberg replacement (§5, prime phases at β ± iτu_L): matrix analysis and assembly
import MellinAveraging.MatrixAnalysis.Duhamel
import MellinAveraging.MatrixAnalysis.EnergyBound
import MellinAveraging.MatrixAnalysis.ThermalTrace
import MellinAveraging.MatrixAnalysis.FourthDerivative
import MellinAveraging.PlateauLindeberg.ZeroModePlateau
import MellinAveraging.I4.PositiveTail
import MellinAveraging.I4.PositiveRoute
-- Cross-rank stability (§4.2 rank window): site-polynomial hPre, CrossRankStability, DECrossRank
import MellinAveraging.CrossRank.HPre
import MellinAveraging.I4.DiagPositivity
import MellinAveraging.I4.DEInputs
import MellinAveraging.I4.GrowthTarget
import MellinAveraging.I4.GrowthHeat
import MellinAveraging.I4.GrowthRenewal
import MellinAveraging.I4.GrowthUniform
import MellinAveraging.I4.GrowthDE
import MellinAveraging.I4.GrowthDEBound
import MellinAveraging.I4.GrowthDESecond
import MellinAveraging.I4.PositivityPoly
import MellinAveraging.I4.PositivityMatrix
import MellinAveraging.I4.PositivityMain
import MellinAveraging.I4.PositivityDE
import MellinAveraging.I4.PositivityCov
import MellinAveraging.CrossRank.Interp
import MellinAveraging.I5Compare.I5Prime
import MellinAveraging.I5Compare.CouplingDefs
import MellinAveraging.I5Compare.ChiFacts
import MellinAveraging.I5Compare.ChiCouplingLaw
import MellinAveraging.I5Compare.ChiCoupling
import MellinAveraging.I5Compare.GammaGaussStirling
import MellinAveraging.I5Compare.GammaGaussElem
import MellinAveraging.I5Compare.GammaGaussCdf
import MellinAveraging.I5Compare.GammaGauss
import MellinAveraging.I5Compare.DEGUELaw
import MellinAveraging.I5Compare.DEGUEEig
import MellinAveraging.I5Compare.DEGUE
import MellinAveraging.I5Compare.CompareDefs
import MellinAveraging.I5Compare.LocalizeDet
import MellinAveraging.I5Compare.LocalizeProb
import MellinAveraging.I5Compare.Localize
import MellinAveraging.I5Compare.CouplingMoments
import MellinAveraging.I5Compare.CoupleCompare
import MellinAveraging.I5Compare.CoupleIntegral
import MellinAveraging.I5Compare.ComposeI5
import MellinAveraging.CrossRank.Matrix
import MellinAveraging.CrossRank.Depth
import MellinAveraging.CrossRank.Decouple
import MellinAveraging.CrossRank.Forms
-- BondNoise: I1′–I3′ for the corner with site and bond noise (`TridiagDE.DECornerInputs`)
import MellinAveraging.BondNoise.HermDomination
import MellinAveraging.BondNoise.Energy
import MellinAveraging.BondNoise.Bands
import MellinAveraging.BondNoise.CornerBound
import MellinAveraging.BondNoise.LetterWords
import MellinAveraging.BondNoise.Weights
import MellinAveraging.BondNoise.ShiftDecoupling
import MellinAveraging.BondNoise.Localize
import MellinAveraging.BondNoise.LocalizeCorner
import MellinAveraging.BondNoise.Inputs
import MellinAveraging.CrossRank.Eventually
-- TridiagPlateau: the tridiagonal corner at complex temperature (§5; notes/tridiag_plateau/PROOF.md):
-- domination at complex temperature and coupling, truncation before the plateau, two-level obstruction
import MellinAveraging.TridiagPlateau.Domination
import MellinAveraging.TridiagPlateau.CornerBound
import MellinAveraging.TridiagPlateau.TwoLevel
import MellinAveraging.TridiagPlateau.Plateau
import MellinAveraging.CrossRank.Compare
import MellinAveraging.CrossRank.Traces
import MellinAveraging.TridiagPlateau.Bound
import MellinAveraging.CrossRank.Main
-- §4.1–4.2 deterministic tridiagonal construction: rank-window chain (√2·V model) and the site+bond (V, W) model
import MellinAveraging.WhiteNoiseLimit.CornerModel
import MellinAveraging.WhiteNoiseLimit.CornerWick
import MellinAveraging.WhiteNoiseLimit.CornerGood
import MellinAveraging.WhiteNoiseLimit.CornerWindow
import MellinAveraging.WhiteNoiseLimit.CornerSize
import MellinAveraging.WhiteNoiseLimit.CornerGeom
import MellinAveraging.WhiteNoiseLimit.Superpose
import MellinAveraging.WhiteNoiseLimit.Assembly
import MellinAveraging.TridiagDE.Model
import MellinAveraging.TridiagDE.Inputs
import MellinAveraging.TridiagDE.GaussInputs
import MellinAveraging.TridiagDE.Wick
import MellinAveraging.TridiagDE.RankAverage
import MellinAveraging.TridiagDE.Prune
import MellinAveraging.TridiagDE.WindowDefs
import MellinAveraging.TridiagDE.Size
import MellinAveraging.TridiagDE.Localize
import MellinAveraging.TridiagDE.Window
import MellinAveraging.TridiagDE.Final
-- BandWhite: step 3 of §4.2 (band-limited Fejér Gaussian model → lattice-white), DEWhiteI5, DEGaussI4 covariance inputs
import MellinAveraging.BandWhite.FKHolder
import MellinAveraging.BandWhite.DECov
import MellinAveraging.BandWhite.Compose
-- Current paper conventions (u_L = ln L, Ω = e^m, Riemann-sum Mellin transform): see Current.lean
import MellinAveraging.TridiagE.Headline
import MellinAveraging.NaturalLog
import MellinAveraging.NaturalLog.TridiagE
import MellinAveraging.DiscreteMellin
-- §6 and the audit of the literature inputs
import MellinAveraging.Defect.Contract
import MellinAveraging.Defect.Moment.GUE
import MellinAveraging.Defect.Mean.Pair
import MellinAveraging.Defect.Cov.All
import MellinAveraging.Audit.Headline
import MellinAveraging.Audit.ProfileExists
import MellinAveraging.Audit.Quad.Headline
import MellinAveraging.Audit.Quad.LawModel
import MellinAveraging.Defect.Headline
import MellinAveraging.Current
import MellinAveraging.Headline
