/-
  Auto-generated host for calls outside the program (P9-3).
-/

import Cambrian.Prelude
import Cambrian.Generated.World

set_option linter.unusedVariables false

namespace Cambrian.Generated

/-- The rest of the chain, as a call leaving the program sees it: one total
    function per kind of outside call. Each takes the world after the caller's
    log entry and value transfer, the callee's message (`sender` is the caller,
    `value` the call value) and the destination, and returns any world and
    return data, or a revert. `Host.Respects` constrains it by the project's
    `lean.external_calls` summaries. -/
structure Host where
  /-- `ERC20.balanceOf` at an `Address<ERC20>` of unknown identity -/
  ERC20_balanceOf : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → Except Cambrian.ThrowCode (Cambrian.Generated.World × Nat)
  /-- `ERC20.transfer` at an `Address<ERC20>` of unknown identity -/
  ERC20_transfer : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → (Nat) → Except Cambrian.ThrowCode (Cambrian.Generated.World)
  /-- a value transfer to an address outside the program -/
  raw : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → Except Cambrian.ThrowCode (Cambrian.Generated.World)
  /-- `ERC20.balanceOf` at an `Address<ERC20>` held by program code the model does not run (always `havoc_all`) -/
  ERC20_balanceOf_inProgram : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → Except Cambrian.ThrowCode (Cambrian.Generated.World × Nat)
  /-- `ERC20.transfer` at an `Address<ERC20>` held by program code the model does not run (always `havoc_all`) -/
  ERC20_transfer_inProgram : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → (Nat) → Except Cambrian.ThrowCode (Cambrian.Generated.World)
  /-- a value transfer to a live program instance whose code the model does not run (always `havoc_all`) -/
  rawInProgram : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → Except Cambrian.ThrowCode (Cambrian.Generated.World)

instance : Inhabited Host :=
  ⟨{ ERC20_balanceOf := fun w _ _ _ => .ok (w, Inhabited.default), ERC20_transfer := fun w _ _ _ _ => .ok w, raw := fun w _ _ => .ok w, ERC20_balanceOf_inProgram := fun w _ _ _ => .ok (w, Inhabited.default), ERC20_transfer_inProgram := fun w _ _ _ _ => .ok w, rawInProgram := fun w _ _ => .ok w }⟩

/-- The project's `lean.external_calls` summaries as a constraint on the host.
    Under every summary a call only appends to the ghost logs, its own calls
    one level deeper (`WorldState.AppendsTo`). `havoc_all` adds nothing more;
    `havoc_others` keeps this program's storage and does not lower the caller's
    balance; `nondet` keeps the world; `unreachable` reverts with the platform
    code for a call that must not happen. An `_inProgram` field reaches program
    code the model does not run and is always `havoc_all`. -/
def Host.Respects (host : Host) : Prop :=
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (a0 : Cambrian.Address) (w' : Cambrian.Generated.World) (r : Nat), host.ERC20_balanceOf w ctx dest a0 = .ok (w', r) → w' = w) ∧
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (a0 : Cambrian.Address) (a1 : Nat) (w' : Cambrian.Generated.World), host.ERC20_transfer w ctx dest a0 a1 = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth) ∧
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (w' : Cambrian.Generated.World), host.raw w ctx dest = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth) ∧
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (a0 : Cambrian.Address) (w' : Cambrian.Generated.World) (r : Nat), host.ERC20_balanceOf_inProgram w ctx dest a0 = .ok (w', r) → Cambrian.WorldState.AppendsTo w w' ctx.depth) ∧
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (a0 : Cambrian.Address) (a1 : Nat) (w' : Cambrian.Generated.World), host.ERC20_transfer_inProgram w ctx dest a0 a1 = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth) ∧
  (∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address) (w' : Cambrian.Generated.World), host.rawInProgram w ctx dest = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)

/-- A host that meets every summary: each outside call leaves the world as
    it is, or reverts where the summary is `unreachable`. -/
def Host.respecting : Host :=
  { ERC20_balanceOf := fun w _ _ _ => .ok (w, Inhabited.default),
    ERC20_transfer := fun w _ _ _ _ => .ok w,
    raw := fun w _ _ => .ok w,
    ERC20_balanceOf_inProgram := fun w _ _ _ => .ok (w, Inhabited.default),
    ERC20_transfer_inProgram := fun w _ _ _ _ => .ok w,
    rawInProgram := fun w _ _ => .ok w }

theorem Host.respecting_respects : Host.respecting.Respects := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [Host.respecting, Cambrian.WorldState.AppendsTo]

end Cambrian.Generated
