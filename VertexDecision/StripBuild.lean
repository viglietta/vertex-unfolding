import VertexDecision.StripBuildBase
import VertexDecision.SizedRealization

namespace VertexDecision.StripBuild
open Cap.Pins

set_option maxHeartbeats 8400000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| build initial [``Prepared.surface,``Priced.produce_bounded]

end VertexDecision.StripBuild
