module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.AsymptoticEstimates
import all OAI.NumberTheory.EffectiveVojta.Obstruction.CostContradiction

/-! The cost contradiction at one fixed degree in the upstream model. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.EffectiveVojta.Obstruction
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

/-- Once the fixed-degree transport gives a stage with the size estimates,
its residue decoders are impossible. -/
public theorem finiteStage_undecodable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
    (hsize : d.SizeEstimates) : ¬ d.Decodable :=
  fun h => Stage.impossible hsize h

#print axioms finiteStage_undecodable

end RadicalMultiplicity
