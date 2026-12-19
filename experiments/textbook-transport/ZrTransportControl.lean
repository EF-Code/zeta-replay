import ZrTransportFixtures

set_option maxHeartbeats 250000

theorem localTransport (b : Bool) (h : b = true) : Ready b := by
  fail_if_success infer_instance
  zr_auto_transport
#print axioms localTransport

theorem indexedTransport : Ready hiddenIndex := by
  fail_if_success infer_instance
  zr_auto_transport
#print axioms indexedTransport

theorem honestAbstention : Ready false ∨ True := by
  fail_if_success (left; zr_auto_transport)
  fail_if_success zr_auto_transport
  right
  trivial
#print axioms honestAbstention
