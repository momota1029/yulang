-- Guarantee of the resolved language and instructions
import Yulang.Certified
import Yulang.WindowArrowAssuredReceiver
import Yulang.WindowArrowAbortClosed
import Yulang.WindowByteAssurance

-- Instruction arrays, native stack windows and solver visits
import Yulang.WindowByteNative
import Yulang.StructuralSourcePhysical
import Yulang.WindowByteWordPort
import Yulang.WindowByteCallProof
import Yulang.JumpRust
import Yulang.WindowByteRouteNative
import Yulang.WindowScriptRestore
import Yulang.JumpScriptReplay
import Yulang.WindowScriptNative
import Yulang.WindowScriptSend
import Yulang.JumpExprInput

-- Upper bounds and dictionary keys
import Yulang.UpperReplay
import Yulang.GroundedDispatch
import Yulang.UpperPublication
import Yulang.PendingTuple
import Yulang.WeakReplay
import Yulang.RustWeak
import Yulang.InitializerInputs
import Yulang.RustExposure
import Yulang.ExposureCost
import Yulang.WeakKeys
import Yulang.WeakTail
import Yulang.DefaultTuple
import Yulang.WeakFields

-- Structural inference and compiled interface checks
import Yulang.StructuralSourceInterface
import Yulang.StructuralReadWitness

-- Dependency analysis, sharing and method resolution
import Yulang.MethodTermination
import Yulang.MethodReplay
import Yulang.CaptureFrontier
import Yulang.DivisionWave

-- Associated values, signed rows, choice and numeric conversion
import Yulang.OutputReplay
import Yulang.RoleReceiver
import Yulang.InstantiatedReplay
import Yulang.StoredReplay
import Yulang.RustBinary64

-- Host callbacks, sequential observations and permission transport
import Yulang.WindowPaths
import Yulang.WindowRecovery
import Yulang.ExternalSequential
import Yulang.HostPrimitives
import Yulang.SequentialProviders

-- Worked example
import Yulang.ArrowCaptureExample

/-! A small import surface for the current compiler guarantees.
Start at Yulang.Certified for the contract. See ASSURANCE.md for scope,
proof order and the distinction between theorems and compiler replays. -/
