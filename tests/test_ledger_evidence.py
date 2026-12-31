import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "import_ledger_evidence.py"
spec = importlib.util.spec_from_file_location("ledger_import", SCRIPT)
ledger_import = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ledger_import)


class LedgerImportTests(unittest.TestCase):
    def test_scope_and_preservation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            details = root / "details"
            details.mkdir()
            output = root / "index.json"
            output.write_text(json.dumps({"2": {"status": "open"}}), encoding="utf-8")
            data = {"id": 1, "status": "claimed", "group": "open", "claims": [{
                "title": "A partial result", "scope": "partial", "status": "withdrawn",
                "claim": "proved", "authors": ["A. Author"], "links": [
                    {"kind": "preprint", "url": "https://example.org/paper"},
                    {"kind": "paper", "url": "javascript:alert(1)"}]}], "reports": []}
            (details / "1.json").write_text(json.dumps(data), encoding="utf-8")
            with patch.object(ledger_import, "OUTPUT", output), patch.object(sys, "argv", ["import", str(details), "--date", "2026-12-31"]):
                ledger_import.main()
            result = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(result["2"]["status"], "open")
            self.assertEqual(len(result["1"]["evidence"]), 1)
            self.assertIn("withdrawn", result["1"]["evidence"][0]["note"])
            self.assertIn("scope partial", result["1"]["evidence"][0]["note"])

    def test_mismatched_id_is_rejected_without_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            details = root / "details"
            details.mkdir()
            (details / "1.json").write_text('{"id": 2}', encoding="utf-8")
            output = root / "index.json"
            with patch.object(ledger_import, "OUTPUT", output), patch.object(sys, "argv", ["import", str(details), "--date", "2026-12-31"]):
                with self.assertRaises(ValueError):
                    ledger_import.main()
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
