"""Check that upstream bindings reject bad identities and release pins."""

from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import unittest

from upstream_metadata import dependency_pin, module_path, verify_declarations


class UpstreamBindingTests(unittest.TestCase):
    def test_path_is_a_qualified_module_inside_the_checkout(self):
        checkout = Path.cwd()
        self.assertEqual(module_path(checkout, "Qatlib.Papers.Test", "Qatlib"),
                         Path("Qatlib/Papers/Test.lean"))
        for name in ("../Qatlib/Papers/Test", "Qatlib...Docs", "QatlibDev.Papers.Test"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                module_path(checkout, name, "Qatlib")

    def test_pin_matches_the_lock_and_official_manifest(self):
        commit = "a" * 40
        library = {"namespace": "Qatlib", "repository": "quantum-atlas-ai/qatlib", "commit": commit}
        official = {"libraries": [library]}
        lock = {"packages": [{"name": "Qatlib", "inherited": False, "rev": commit,
                              "url": "https://github.com/quantum-atlas-ai/qatlib.git"}]}
        self.assertEqual(dependency_pin(lock, {"qatlib": commit}, official, official), commit)
        with self.assertRaisesRegex(ValueError, "pin differs"):
            dependency_pin(lock, {"qatlib": "b" * 40}, official, official)
        with self.assertRaisesRegex(ValueError, "library declarations"):
            dependency_pin(lock, {"qatlib": commit}, {"libraries": []}, official)

    def test_real_statement_must_match_inventory_and_publication(self):
        module = "Qatlib.Papers.Test"
        fqn = "Qatlib.Papers.Test.identity"
        path = module.replace(".", "/") + ".lean"
        statement = "theorem identity : True"
        digest = sha256(statement.encode()).hexdigest()
        row = {"module": module, "file": path, "statement": statement, "statement_sha256": digest}
        compiled = {fqn: row}
        expected = {fqn: (module, path, digest)}
        store = SimpleNamespace(theorem=compiled.get)
        verify_declarations(compiled, expected, store)
        with self.assertRaisesRegex(ValueError, "inventory differs"):
            verify_declarations({fqn + "_fake": row}, expected, store)
        with self.assertRaisesRegex(ValueError, "declaration differs"):
            verify_declarations({fqn: {**row, "statement": "theorem identity : False"}}, expected, store)
        with self.assertRaisesRegex(ValueError, "declaration differs"):
            verify_declarations(compiled, expected, SimpleNamespace(theorem=lambda _: None))


if __name__ == "__main__":
    unittest.main()
