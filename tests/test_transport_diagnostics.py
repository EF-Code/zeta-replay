import unittest
from discovery.transport_diagnostics import parse


class TransportDiagnosticsTests(unittest.TestCase):
    def test_parse_keeps_cap_and_class_search_reasons_distinct(self):
        raw=("unrelated output\n"
             "zr_transport_telemetry reason=reserve local=2 indexed=0 attempted=0 changed=0 raw_heartbeats=377\n"
             "zr_transport_telemetry reason=exhausted local=0 indexed=16 attempted=16 changed=3 no_instance=2\n")
        cap, miss = parse(raw)
        self.assertEqual(cap["reason"],"reserve")
        self.assertEqual(cap["attempted"],0)
        self.assertEqual(miss["reason"],"exhausted")
        self.assertEqual(miss["changed"],3)
        self.assertEqual(miss["no_instance"],2)
