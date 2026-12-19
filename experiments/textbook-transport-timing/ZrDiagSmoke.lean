import ZrTransportDiagnostics
class Ready (b : Bool) : Prop where
  witness : b = true
instance : Ready true := ⟨rfl⟩
set_option maxHeartbeats 250000 in
theorem diagnosticControl (b : Bool) (h : b = true) : Ready b := by
  fail_if_success (zr_transport_diagnose 250000)
  zr_transport_diagnose 10000
#print axioms diagnosticControl
