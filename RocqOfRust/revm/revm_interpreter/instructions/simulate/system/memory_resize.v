Require Import simulate.RocqOfRust.
Require Import alloy_primitives.links.aliases.
Require Import revm.revm_interpreter.gas.simulate.calc.
Require Import revm.revm_interpreter.instructions.links.system.memory_resize.
Require Import revm.revm_interpreter.instructions.simulate.macros.
Require Import revm.revm_interpreter.links.interpreter.
Require Import revm.revm_interpreter.links.interpreter_types.
Require Import revm.revm_interpreter.simulate.interpreter.
Require Import revm.revm_interpreter.simulate.interpreter_types.

Import Stack.Symbolic.
Local Arguments Stack.alloc {_} _ _ : simpl nomatch.
Local Arguments Stack.dealloc _ : simpl nomatch.

Definition memory_resize
    {WIRE : Set} `{Link WIRE}
    {WIRE_types : InterpreterTypes.Types.t} `{InterpreterTypes.Types.AreLinks WIRE_types}
    {IInterpreterTypes : InterpreterTypes.C WIRE_types}
    (interpreter : Interpreter.t WIRE WIRE_types)
    (memory_offset : aliases.U256.t)
    (len : usize) :
    option usize * Interpreter.t WIRE WIRE_types :=
  gas_or_fail_macro interpreter (calc.copy_cost_verylow len)
    (fun interpreter => (None, interpreter)) (fun interpreter =>
  if i[len] =? 0 then
    (None, interpreter)
  else
  as_usize_or_fail_ret_macro interpreter memory_offset None
    (fun interpreter => (None, interpreter)) (fun memory_offset interpreter =>
  resize_memory_macro interpreter memory_offset len
    (fun interpreter => (None, interpreter)) (fun interpreter =>
  (Some memory_offset, interpreter)
  ))).

Lemma memory_resize_eq
    {WIRE: Set} `{Link WIRE}
    {WIRE_types : InterpreterTypes.Types.t} `{InterpreterTypes.Types.AreLinks WIRE_types}
    `{run_InterpreterTypes_for_WIRE : !InterpreterTypes.Run WIRE WIRE_types}
    `{IInterpreterTypes : !InterpreterTypes.C WIRE_types}
    `{InterpreterTypesEq :
      !InterpreterTypes.Eq.t WIRE WIRE_types run_InterpreterTypes_for_WIRE IInterpreterTypes}
    (interpreter : Interpreter.t WIRE WIRE_types)
    (memory_offset : aliases.U256.t)
    (len : usize)
    (stack : Stack.t) :
  let ref_interpreter := make_ref 0 in
  let result := memory_resize interpreter memory_offset len in
    {{
      SimulateM.eval_f
        (run_memory_resize run_InterpreterTypes_for_WIRE ref_interpreter memory_offset len)
        (interpreter :: stack)%stack 🌲
      (
        Output.Success (fst result),
        (snd result :: stack)%stack
      )
    }}.
Proof.
  with_strategy transparent [run_memory_resize] unfold memory_resize, run_memory_resize; cbn.
  s. {
    apply calc.copy_cost_verylow_eq.
  }
  destruct (calc.copy_cost_verylow len) eqn:H_cost;
    cbn.
  - gas_macro_eq idtac.
    s.
    destruct (_ =? 0); [s|].
    as_usize_or_fail_macro_eq InterpreterTypesEq.
    resize_memory_macro_eq InterpreterTypesEq.
    r. reflexivity.
  - s; [
      eapply halt_oog_eq;
      try eassumption
    |].
    s.
Qed.
