import Svm.Spec.Features

/-!
# Mainnet feature baseline

The model defines current mainnet behaviour.  For a feature gate that is
already active on mainnet, the behaviour from before its activation is
unreachable, so the model does not define it: code that consults such a
gate implements only the active branch.

`assumedActive` lists exactly the gates for which an inactive branch was
left out.  Gates that are pending or not yet requested on mainnet keep both
branches, since they become reachable when activated.

Snapshot: `data/mainnet_features.json` (mainnet slot 469268065, fetched
2026-11-14 with `scripts/fetch_mainnet_features.py`).
-/

namespace Svm

/-- Gates assumed active, with their mainnet activation slot. -/
def assumedActive : List (Feature × Nat) :=
  [(.syscall_parameter_address_restrictions, 429840000),
   (.enable_bpf_loader_set_authority_checked_ix, 251424000),
   (.loader_v3_minimum_extend_program_size, 432864000)]

/-- The feature set agrees with the mainnet baseline on every assumed gate. -/
def FeatureSet.meetsBaseline (f : FeatureSet) : Bool :=
  assumedActive.all fun (x, _) => f.active x

/-- The assumed gates a feature set disables. -/
def FeatureSet.baselineViolations (f : FeatureSet) : List Feature :=
  (assumedActive.filter fun (x, _) => !f.active x).map (·.1)

end Svm
