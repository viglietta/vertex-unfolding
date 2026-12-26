import VertexDecision.OrdinaryPolicyProduce

namespace VertexDecision.OrdinaryPolicy

set_option maxHeartbeats 3500000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| StripBuild.build
    [(``StripBuild.Cap.Pins.ProducedWithin,``Cap.Pins.LinkedOutput),
     (``StripBuild.Cap.Pins.produce_sized,``Cap.Pins.produce_linked)]
    [``StripBuild.Cap.Pins.Priced.produce_bounded] `VertexDecision.OrdinaryPolicy.Linked

end VertexDecision.OrdinaryPolicy
