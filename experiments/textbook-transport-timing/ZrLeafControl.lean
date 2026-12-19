import ZrTransportDiagnostics
class Ready (b : Bool) : Prop where
  witness : b = true
set_option maxHeartbeats 250000 in
theorem classToProp (b : Bool) (P : Prop)
    (h : Ready b = P) (hp : P) : Ready b := by
  fail_if_success (zr_transport_diagnose 10000)
  zr_transport_leaf_diagnose 10000
#print axioms classToProp
