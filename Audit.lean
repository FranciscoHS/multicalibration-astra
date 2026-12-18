import AdaptiveLower
import CriticalLocal
import CriticalPairs
import CriticalTransfer
import CriticalWindow
import CriticalLower
import CriticalParity
import CriticalRate
import Transition
import Calibration
import Common
import Equivalence
import Menus
import Rates

-- Run after lake build with lake env lean Audit.lean.
#print axioms MC.populationBound
#print axioms MC.populationCells
#print axioms MC.cellECE
#print axioms MC.Fixed.fixedUpper
#print axioms MC.Fixed.fixedLower
#print axioms MC.commonSize
#print axioms MC.manyGroups
#print axioms MC.removeLog
#print axioms MC.Digit.groupSize
#print axioms MC.Digit.lower
#print axioms MC.Digit.cubic
#print axioms MC.Digit.growing
#print axioms MC.Threshold.transition
#print axioms MC.Threshold.logarithmic
#print axioms MC.Threshold.powerLaw
#print axioms MC.Waves.margin
#print axioms MC.Reciprocal.tradeoff
#print axioms MC.Reciprocal.intermediate
#print axioms MC.Reciprocal.cubic
#print axioms MC.Reciprocal.sharp
#print axioms MC.Critical.packing
#print axioms MC.Critical.interval
#print axioms MC.Critical.robust
#print axioms MC.Critical.makeMesh
#print axioms MC.Critical.pilot
#print axioms MC.Critical.learn
#print axioms MC.Critical.twoStage
#print axioms MC.Critical.criticalPopulation
#print axioms MC.Critical.windowPopulation
#print axioms MC.Critical.extract
#print axioms MC.Critical.necessaryCode
#print axioms MC.Critical.codeLower
#print axioms MC.Parity.spectralBarrier
#print axioms MC.Parity.parityBarrier
#print axioms MC.Critical.windowChoice
#print axioms MC.Critical.transferCode
#print axioms MC.Critical.criticalDichotomy
#print axioms MC.Parity.pairBarrier
#print axioms MC.Parity.randomPruning
#print axioms MC.Parity.randomRedundancy
#print axioms MC.Parity.localityBarrier

#print axioms MC.Renewal.checkRate
#print axioms MC.Renewal.growth
#print axioms MC.Renewal.Tree.select
#print axioms MC.Renewal.Tree.spacing
#print axioms MC.Renewal.Tree.adaptiveLower
#print axioms MC.Renewal.Tree.slope
