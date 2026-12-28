Require Import simulate.RocqOfRust.
Require Import alloy_primitives.links.aliases.
Require Import core.num.simulate.mod.
Require Import revm.revm_context_interface.links.host.
Require Import revm.revm_context_interface.links.journaled_state.
Require Import revm.revm_interpreter.gas.links.calc.
Require Import revm.revm_interpreter.gas.simulate.constants.
Require Import revm.revm_primitives.links.hardfork.
Require Import revm.revm_primitives.simulate.hardfork.
Require Import ruint.links.lib.

(** Native refund delta before the transaction-wide refund cap. *)
Definition sstore_refund (spec_id : SpecId.t) (vals : SStoreResult.t) : i64 :=
  let original := vals.(SStoreResult.original_value).(Uint.value) in
  let present := vals.(SStoreResult.present_value).(Uint.value) in
  let new := vals.(SStoreResult.new_value).(Uint.value) in
  let refund := (
    if Impl_SpecId.is_enabled_in spec_id SpecId.ISTANBUL then
      let clears_schedule :=
        if Impl_SpecId.is_enabled_in spec_id SpecId.LONDON then
          SSTORE_RESET.(Integer.value) - COLD_SLOAD_COST.(Integer.value) +
          ACCESS_LIST_STORAGE_KEY.(Integer.value)
        else REFUND_SSTORE_CLEARS.(Integer.value) in
      if new =? present then 0
      else if (original =? present) && (new =? 0) then clears_schedule
      else
        let refund :=
          if original =? 0 then 0
          else if present =? 0 then - clears_schedule
          else if new =? 0 then clears_schedule
          else 0 in
        if original =? new then
          let '(reset_gas, load_gas) :=
            if Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN then
              (SSTORE_RESET.(Integer.value) - COLD_SLOAD_COST.(Integer.value),
               WARM_STORAGE_READ_COST.(Integer.value))
            else
              (SSTORE_RESET.(Integer.value), ISTANBUL_SLOAD_GAS.(Integer.value)) in
          refund +
            (if original =? 0 then SSTORE_SET.(Integer.value) - load_gas
             else reset_gas - load_gas)
        else refund
    else if negb (present =? 0) && (new =? 0) then
      REFUND_SSTORE_CLEARS.(Integer.value)
    else 0)%Z in
  {| Integer.value := refund |}.

Lemma sstore_refund_eq (stack : Stack.t)
    (spec_id : SpecId.t) (vals_ref : '& SStoreResult.t)
    (vals : SStoreResult.t) :
  CanRead.t stack vals vals_ref ->
  {{
    SimulateM.eval_f
      (run_sstore_refund spec_id vals_ref)
      stack 🌲
    (Output.Success (sstore_refund spec_id vals), stack)
  }}.
Proof.
Admitted.

Definition cost_per_word_impl (len : usize) (multiple : u64) : option u64 :=
  let num_words :=
    (Impl_usize.saturating_add len
      (@lib.Integer_of_Z IntegerKind.Usize 31)) /i
      (@lib.Integer_of_Z IntegerKind.Usize 32) in
  BinOp.Checked.mul multiple
    {| Integer.value := num_words.(Integer.value) |}.

Definition create2_cost (len : usize) : option u64 :=
  match cost_per_word_impl len KECCAK256WORD with
  | Some word_cost => BinOp.Checked.add CREATE word_cost
  | None => None
  end.

Lemma create2_cost_eq (stack : Stack.t) (len : usize) :
  {{
    SimulateM.eval_f
      (run_create2_cost len)
      stack 🌲
    (Output.Success (create2_cost len), stack)
  }}.
Proof.
Admitted.

Definition log2floor (value : aliases.U256.t) : u64 :=
  {| Integer.value := Z.log2 value.(Uint.value) |}.

Lemma log2floor_eq (stack : Stack.t) (value : aliases.U256.t) :
  {{
    SimulateM.eval_f
      (run_log2floor value)
      stack 🌲
    (Output.Success (log2floor value), stack)
  }}.
Proof.
Admitted.

Definition exp_cost (spec_id : SpecId.t) (power : aliases.U256.t) : option u64 :=
  if power.(Uint.value) =? 0 then
    Some EXP
  else
    let gas_byte :=
      if Impl_SpecId.is_enabled_in spec_id SpecId.SPURIOUS_DRAGON
      then 50
      else 10 in
    Some
      {| Integer.value :=
           EXP.(Integer.value) +
           gas_byte * ((log2floor power).(Integer.value) / 8 + 1) |}.

Module Test.
  Lemma log2floor_zero :
    log2floor {| Uint.value := 0 |} = {| Integer.value := 0 |}.
  Proof. reflexivity. Qed.

  Lemma log2floor_byte_boundary :
    log2floor {| Uint.value := 256 |} = {| Integer.value := 8 |}.
  Proof. reflexivity. Qed.

  Lemma exp_cost_zero_power (spec_id : SpecId.t) :
    exp_cost spec_id {| Uint.value := 0 |} = Some EXP.
  Proof. reflexivity. Qed.

  Lemma exp_cost_frontier_one_byte :
    exp_cost SpecId.FRONTIER {| Uint.value := 255 |} =
    Some {| Integer.value := 20 |}.
  Proof. reflexivity. Qed.

  Lemma exp_cost_spurious_dragon_two_bytes :
    exp_cost SpecId.SPURIOUS_DRAGON {| Uint.value := 256 |} =
    Some {| Integer.value := 110 |}.
  Proof. reflexivity. Qed.
End Test.

Lemma exp_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t) (power : aliases.U256.t) :
  {{
    SimulateM.eval_f
      (run_exp_cost spec_id power)
      stack 🌲
    (Output.Success (exp_cost spec_id power), stack)
  }}.
Proof.
Admitted.

Definition copy_cost_impl (base_cost : u64) (len : usize) : option u64 :=
  match cost_per_word_impl len COPY with
  | Some word_cost => BinOp.Checked.add base_cost word_cost
  | None => None
  end.

Definition copy_cost_verylow (len : usize) : option u64 :=
  copy_cost_impl VERYLOW len.

Lemma copy_cost_verylow_eq (stack : Stack.t) (len : usize) :
  {{
    SimulateM.eval_f
      (run_copy_cost_verylow len)
      stack 🌲
    (Output.Success (copy_cost_verylow len), stack)
  }}.
Proof.
Admitted.

Definition extcodecopy_cost
    (spec_id : SpecId.t)
    (len : usize)
    (load : Eip7702CodeLoad.t unit) :
    option u64 :=
  Some {| Integer.value := 0 |}.

Lemma extcodecopy_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t) (len : usize) (load : Eip7702CodeLoad.t unit) :
  {{
    SimulateM.eval_f
      (run_extcodecopy_cost spec_id len load)
      stack 🌲
    (Output.Success (extcodecopy_cost spec_id len load), stack)
  }}.
Proof.
Admitted.

Definition copy_cost (base_cost : u64) (len : usize) : option u64 :=
  copy_cost_impl base_cost len.

Lemma copy_cost_eq (stack : Stack.t) (base_cost : u64) (len : usize) :
  {{
    SimulateM.eval_f
      (run_copy_cost base_cost len)
      stack 🌲
    (Output.Success (copy_cost base_cost len), stack)
  }}.
Proof.
Admitted.

Definition log_cost (n : u8) (len : u64) : option u64 :=
  match BinOp.Checked.mul LOGDATA len with
  | None => None
  | Some data_cost =>
    match BinOp.Checked.add LOG data_cost with
    | None => None
    | Some base_cost =>
      BinOp.Checked.add base_cost
        (LOGTOPIC *i (M.cast_integer IntegerKind.U64 n))
    end
  end.

Lemma log_cost_eq (stack : Stack.t) (n : u8) (len : u64) :
  {{
    SimulateM.eval_f
      (run_log_cost n len)
      stack 🌲
    (Output.Success (log_cost n len), stack)
  }}.
Proof.
Admitted.

Definition keccak256_cost (len : usize) : option u64 :=
  match cost_per_word_impl len KECCAK256WORD with
  | Some word_cost => BinOp.Checked.add KECCAK256 word_cost
  | None => None
  end.

Lemma keccak256_cost_eq (stack : Stack.t) (len : usize) :
  {{
    SimulateM.eval_f
      (run_keccak256_cost len)
      stack 🌲
    (Output.Success (keccak256_cost len), stack)
  }}.
Proof.
Admitted.

Definition cost_per_word (len : usize) (multiple : u64) : option u64 :=
  cost_per_word_impl len multiple.

Lemma cost_per_word_eq (stack : Stack.t) (len : usize) (multiple : u64) :
  {{
    SimulateM.eval_f
      (run_cost_per_word len multiple)
      stack 🌲
    (Output.Success (cost_per_word len multiple), stack)
  }}.
Proof.
Admitted.

Definition initcode_cost (len : usize) : u64 :=
  let num_words :=
    (Impl_usize.saturating_add len
      (@lib.Integer_of_Z IntegerKind.Usize 31)) /i
      (@lib.Integer_of_Z IntegerKind.Usize 32) in
  INITCODE_WORD_COST *i {| Integer.value := num_words.(Integer.value) |}.

Lemma initcode_cost_eq (stack : Stack.t) (len : usize) :
  {{
    SimulateM.eval_f
      (run_initcode_cost len)
      stack 🌲
    (Output.Success (initcode_cost len), stack)
  }}.
Proof.
Admitted.

Definition sload_cost (spec_id : SpecId.t) (is_cold : bool) : u64 :=
  {| Integer.value := 0 |}.

Lemma sload_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t) (is_cold : bool) :
  {{
    SimulateM.eval_f
      (run_sload_cost spec_id is_cold)
      stack 🌲
    (Output.Success (sload_cost spec_id is_cold), stack)
  }}.
Proof.
Admitted.

Definition static_sstore_cost (spec_id : SpecId.t) : u64 :=
  if Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN then
    WARM_STORAGE_READ_COST
  else if Impl_SpecId.is_enabled_in spec_id SpecId.ISTANBUL then
    ISTANBUL_SLOAD_GAS
  else
    SSTORE_RESET.

Lemma static_sstore_cost_eq (stack : Stack.t) (spec_id : SpecId.t) :
  {{
    SimulateM.eval_f
      (run_static_sstore_cost spec_id)
      stack 🌲
    (Output.Success (static_sstore_cost spec_id), stack)
  }}.
Proof.
  with_strategy transparent [run_static_sstore_cost] unfold run_static_sstore_cost.
  cbn.
  s. {
    apply Impl_SpecId.is_enabled_in_eq.
  }
  destruct (Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN) eqn:H_berlin; cbn.
  - eapply Run.Call. {
      apply Run.Pure.
    }
    cbn.
    eapply Run.Call. {
      apply WARM_STORAGE_READ_COST_eq.
    }
    cbn.
    unfold static_sstore_cost.
    rewrite H_berlin.
    cbn.
    apply Run.Pure.
  - s. {
      apply Impl_SpecId.is_enabled_in_eq.
    }
    destruct (Impl_SpecId.is_enabled_in spec_id SpecId.ISTANBUL) eqn:H_istanbul; cbn.
    + eapply Run.Call. {
        apply Run.Pure.
      }
      cbn.
      eapply Run.Call. {
        apply ISTANBUL_SLOAD_GAS_eq.
      }
      cbn.
      unfold static_sstore_cost.
      rewrite H_berlin, H_istanbul.
      cbn.
      apply Run.Pure.
    + eapply Run.Call. {
        apply Run.Pure.
      }
      cbn.
      eapply Run.Call. {
        apply SSTORE_RESET_eq.
      }
      cbn.
      unfold static_sstore_cost.
      rewrite H_berlin, H_istanbul.
      cbn.
      apply Run.Pure.
Qed.

Definition istanbul_sstore_cost_value
    (sload_gas sstore_reset_gas : u64)
    (vals : SStoreResult.t) : u64 :=
  let original := vals.(SStoreResult.original_value).(Uint.value) in
  let present := vals.(SStoreResult.present_value).(Uint.value) in
  let new := vals.(SStoreResult.new_value).(Uint.value) in
  if new =? present then
    sload_gas
  else if (original =? present) && (original =? 0) then
    SSTORE_SET
  else if original =? present then
    sstore_reset_gas
  else
    sload_gas.

Definition frontier_sstore_cost_value (vals : SStoreResult.t) : u64 :=
  let present := vals.(SStoreResult.present_value).(Uint.value) in
  let new := vals.(SStoreResult.new_value).(Uint.value) in
  if (present =? 0) && negb (new =? 0) then
    SSTORE_SET
  else
    SSTORE_RESET.

Definition sstore_cost_value
    (spec_id : SpecId.t)
    (vals : SStoreResult.t)
    (is_cold : bool) : u64 :=
  if Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN then
    let gas_cost :=
      istanbul_sstore_cost_value
        WARM_STORAGE_READ_COST
        WARM_SSTORE_RESET
        vals in
    if is_cold then
      BinOp.Wrap.add gas_cost COLD_SLOAD_COST
    else
      gas_cost
  else if Impl_SpecId.is_enabled_in spec_id SpecId.ISTANBUL then
    istanbul_sstore_cost_value
      ISTANBUL_SLOAD_GAS
      SSTORE_RESET
      vals
  else
    frontier_sstore_cost_value vals.

Definition sstore_cost
    (spec_id : SpecId.t)
    (vals : SStoreResult.t)
    (is_cold : bool) : u64 :=
  sstore_cost_value spec_id vals is_cold.

Lemma sstore_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t)
    (vals_ref : '& SStoreResult.t)
    (vals : SStoreResult.t)
    (is_cold : bool) :
  CanRead.t stack vals vals_ref ->
  {{
    SimulateM.eval_f
      (run_sstore_cost spec_id vals_ref is_cold)
      stack 🌲
    (Output.Success (sstore_cost spec_id vals is_cold), stack)
  }}.
Proof.
Admitted.

Definition dyn_sstore_cost
    (spec_id : SpecId.t)
    (vals : SStoreResult.t)
    (is_cold : bool) :
    u64 :=
  BinOp.Wrap.sub
    (sstore_cost spec_id vals is_cold)
    (static_sstore_cost spec_id).

Lemma dyn_sstore_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t)
    (vals_ref : '& SStoreResult.t)
    (vals : SStoreResult.t)
    (is_cold : bool) :
  CanRead.t stack vals vals_ref ->
  {{
    SimulateM.eval_f
      (run_dyn_sstore_cost spec_id vals_ref is_cold)
      stack 🌲
    (Output.Success (dyn_sstore_cost spec_id vals is_cold), stack)
  }}.
Proof.
  intros H_read.
  with_strategy transparent [run_dyn_sstore_cost] unfold run_dyn_sstore_cost.
  cbn.
  eapply Run.Call. {
    apply sstore_cost_eq.
    exact H_read.
  }
  cbn.
  eapply Run.Call. {
    apply static_sstore_cost_eq.
  }
  cbn.
  eapply Run.Call. {
    apply Run.Pure.
  }
  cbn.
  unfold dyn_sstore_cost.
  cbn.
  apply Run.Pure.
Qed.

Definition istanbul_sstore_cost (vals : SStoreResult.t) : u64 :=
  istanbul_sstore_cost_value
    ISTANBUL_SLOAD_GAS
    SSTORE_RESET
    vals.

Lemma istanbul_sstore_cost_eq (stack : Stack.t)
    (vals_ref : '& SStoreResult.t)
    (vals : SStoreResult.t) :
  CanRead.t stack vals vals_ref ->
  {{
    SimulateM.eval_f
      (run_istanbul_sstore_cost vals_ref)
      stack 🌲
    (Output.Success (istanbul_sstore_cost vals), stack)
  }}.
Proof.
Admitted.

Definition frontier_sstore_cost (vals : SStoreResult.t) : u64 :=
  frontier_sstore_cost_value vals.

Lemma frontier_sstore_cost_eq (stack : Stack.t)
    (vals_ref : '& SStoreResult.t)
    (vals : SStoreResult.t) :
  CanRead.t stack vals vals_ref ->
  {{
    SimulateM.eval_f
      (run_frontier_sstore_cost vals_ref)
      stack 🌲
    (Output.Success (frontier_sstore_cost vals), stack)
  }}.
Proof.
Admitted.

Module SstoreTest.
  Definition values (original present new : Z) : SStoreResult.t := {|
    SStoreResult.original_value := {| Uint.value := original |};
    SStoreResult.present_value := {| Uint.value := present |};
    SStoreResult.new_value := {| Uint.value := new |};
  |}.

  Goal
    sstore_cost_value SpecId.FRONTIER (values 0 0 1) false =
    {| Integer.value := 20000 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.FRONTIER (values 1 1 0) false =
    {| Integer.value := 5000 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.ISTANBUL (values 5 5 5) false =
    {| Integer.value := 800 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.ISTANBUL (values 0 0 1) false =
    {| Integer.value := 20000 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.ISTANBUL (values 5 5 1) false =
    {| Integer.value := 5000 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.ISTANBUL (values 5 1 2) false =
    {| Integer.value := 800 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.BERLIN (values 0 0 1) false =
    {| Integer.value := 20000 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.BERLIN (values 0 0 1) true =
    {| Integer.value := 22100 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.BERLIN (values 5 5 1) false =
    {| Integer.value := 2900 |}.
  Proof. reflexivity. Qed.

  Goal
    sstore_cost_value SpecId.BERLIN (values 5 1 2) false =
    {| Integer.value := 100 |}.
  Proof. reflexivity. Qed.

  Goal
    dyn_sstore_cost SpecId.CANCUN (values 0 0 1) false =
    {| Integer.value := 19900 |}.
  Proof. reflexivity. Qed.
End SstoreTest.

Definition static_selfdestruct_cost (spec_id : SpecId.t) : u64 :=
  if Impl_SpecId.is_enabled_in spec_id SpecId.TANGERINE then
    5000
  else
    0.

Lemma static_selfdestruct_cost_eq (stack : Stack.t) (spec_id : SpecId.t) :
  {{
    SimulateM.eval_f
      (run_static_selfdestruct_cost spec_id)
      stack 🌲
    (Output.Success (static_selfdestruct_cost spec_id), stack)
  }}.
Proof.
Admitted.

Definition selfdestruct_cold_beneficiary_cost (spec_id : SpecId.t) : u64 :=
  if Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN then
    COLD_ACCOUNT_ACCESS_COST
  else
    0.

Definition dyn_selfdestruct_cost
    (spec_id : SpecId.t)
    (res : StateLoad.t SelfDestructResult.t) :
    u64 :=
  let should_charge_topup :=
    if Impl_SpecId.is_enabled_in spec_id SpecId.SPURIOUS_DRAGON then
      res.(StateLoad.data).(SelfDestructResult.had_value) &&
        negb res.(StateLoad.data).(SelfDestructResult.target_exists)
    else
      negb res.(StateLoad.data).(SelfDestructResult.target_exists) in
  let gas :=
    if Impl_SpecId.is_enabled_in spec_id SpecId.TANGERINE && should_charge_topup then
      NEWACCOUNT
    else
      0 in
  if res.(StateLoad.is_cold) then
    gas +i selfdestruct_cold_beneficiary_cost spec_id
  else
    gas.

Lemma dyn_selfdestruct_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t)
    (res_ref : '& (StateLoad.t SelfDestructResult.t))
    (res : StateLoad.t SelfDestructResult.t) :
  CanRead.t stack res res_ref ->
  {{
    SimulateM.eval_f
      (run_dyn_selfdestruct_cost spec_id res_ref)
      stack 🌲
    (Output.Success (dyn_selfdestruct_cost spec_id res), stack)
  }}.
Proof.
Admitted.

Lemma selfdestruct_cold_beneficiary_cost_eq (stack : Stack.t) (spec_id : SpecId.t) :
  {{
    SimulateM.eval_f
      (run_selfdestruct_cold_beneficiary_cost spec_id)
      stack 🌲
    (Output.Success (selfdestruct_cold_beneficiary_cost spec_id), stack)
  }}.
Proof.
Admitted.

Definition selfdestruct_cost
    (spec_id : SpecId.t)
    (res : StateLoad.t SelfDestructResult.t) :
    u64 :=
  static_selfdestruct_cost spec_id +i dyn_selfdestruct_cost spec_id res.

Lemma selfdestruct_cost_eq (stack : Stack.t)
    (spec_id : SpecId.t) (res : StateLoad.t SelfDestructResult.t) :
  {{
    SimulateM.eval_f
      (run_selfdestruct_cost spec_id res)
      stack 🌲
    (Output.Success (selfdestruct_cost spec_id res), stack)
  }}.
Proof.
Admitted.

Definition calc_call_static_gas
    (spec_id : SpecId.t)
    (has_transfer : bool) :
    u64 :=
  let gas :=
    if Impl_SpecId.is_enabled_in spec_id SpecId.BERLIN then
      WARM_STORAGE_READ_COST
    else if Impl_SpecId.is_enabled_in spec_id SpecId.TANGERINE then
      700
    else
      40 in
  if has_transfer then gas +i CALLVALUE else gas.

Lemma calc_call_static_gas_eq (stack : Stack.t)
    (spec_id : SpecId.t) (has_transfer : bool) :
  {{
    SimulateM.eval_f
      (run_calc_call_static_gas spec_id has_transfer)
      stack 🌲
    (Output.Success (calc_call_static_gas spec_id has_transfer), stack)
  }}.
Proof.
Admitted.

Definition call_cost
    (spec_id : SpecId.t)
    (transfers_value : bool)
    (_account_load : AccountLoad.t) :
    u64 :=
  calc_call_static_gas spec_id transfers_value.

Definition warm_cold_cost (is_cold : bool) : u64 :=
  {| Integer.value := 0 |}.

Lemma warm_cold_cost_eq (stack : Stack.t) (is_cold : bool) :
  {{
    SimulateM.eval_f
      (run_warm_cold_cost is_cold)
      stack 🌲
    (Output.Success (warm_cold_cost is_cold), stack)
  }}.
Proof.
Admitted.

Definition warm_cold_cost_with_delegation (load : StateLoad.t AccountLoad.t) : u64 :=
  {| Integer.value := 0 |}.

Lemma warm_cold_cost_with_delegation_eq (stack : Stack.t)
    (load : StateLoad.t AccountLoad.t) :
  {{
    SimulateM.eval_f
      (run_warm_cold_cost_with_delegation load)
      stack 🌲
    (Output.Success (warm_cold_cost_with_delegation load), stack)
  }}.
Proof.
Admitted.

Definition memory_gas (num_words : usize) : u64 :=
  let num_words : u64 :=
    {| Integer.value := num_words.(Integer.value) |} in
  Impl_u64.saturating_add
    (Impl_u64.saturating_mul MEMORY num_words)
    (lib.BinOp.Wrap.div
      (Impl_u64.saturating_mul num_words num_words)
      (@lib.Integer_of_Z IntegerKind.U64 512) eq_refl).

Lemma memory_gas_eq (stack : Stack.t) (num_words : usize) :
  {{
    SimulateM.eval_f
      (run_memory_gas num_words)
      stack 🌲
    (Output.Success (memory_gas num_words), stack)
  }}.
Proof.
Admitted.

Module SelfDestructGas.
Module Test.
  Definition result (had_value target_exists is_cold : bool) :
      StateLoad.t SelfDestructResult.t :=
    {| StateLoad.data :=
         {| SelfDestructResult.had_value := had_value;
            SelfDestructResult.target_exists := target_exists;
            SelfDestructResult.previously_destroyed := false |};
       StateLoad.is_cold := is_cold |}.

  Lemma selfdestruct_new_account_activation :
    selfdestruct_cost SpecId.HOMESTEAD (result true false true) = 0 /\
    selfdestruct_cost SpecId.TANGERINE (result false false true) = 30000 /\
    selfdestruct_cost SpecId.SPURIOUS_DRAGON (result false false true) = 5000 /\
    selfdestruct_cost SpecId.SPURIOUS_DRAGON (result true false true) = 30000.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Lemma selfdestruct_cancun_costs :
    selfdestruct_cost SpecId.CANCUN (result true true false) = 5000 /\
    selfdestruct_cost SpecId.CANCUN (result true true true) = 7600 /\
    selfdestruct_cost SpecId.CANCUN (result false false true) = 7600 /\
    selfdestruct_cost SpecId.CANCUN (result true false false) = 30000 /\
    selfdestruct_cost SpecId.CANCUN (result true false true) = 32600.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Lemma selfdestruct_base_cost_activation :
    static_selfdestruct_cost SpecId.HOMESTEAD = 0 /\
    static_selfdestruct_cost SpecId.TANGERINE = 5000 /\
    static_selfdestruct_cost SpecId.CANCUN = 5000.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Lemma selfdestruct_cold_cost_activation :
    selfdestruct_cold_beneficiary_cost SpecId.ISTANBUL = 0 /\
    selfdestruct_cold_beneficiary_cost SpecId.BERLIN = 2600 /\
    selfdestruct_cold_beneficiary_cost SpecId.PRAGUE = 2600.
  Proof. vm_compute. repeat split; reflexivity. Qed.
End Test.
End SelfDestructGas.

Module InitialAndFloorGas.
  Record t : Set := {
    initial_gas : u64;
    floor_gas : u64;
  }.
End InitialAndFloorGas.
