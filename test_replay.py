"""Regression tests for the evidence used in the README."""
import itertools
import json
import unittest
from audit_lean import audit_log, check_statements
from check_seven import find_deletions
from verify_m03_m04 import (
    ROOT, distinct_keys, verify_catalog, verify_witness, verify_bnb,
    verify_f5_catalog, verify_f5_witness, verify_f5_bnb, verify_gowers_samples,
)


class CertificateTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / "m03_m04_certs.json").read_text("ascii"))
        self.src = (ROOT / "lean/CertsM03M04.lean").read_text("utf8")

    def test_missing_record(self):
        del self.data['r4_29']
        with self.assertRaisesRegex(ValueError, 'six named'):
            verify_catalog(self.data, self.src)

    def test_duplicate_key(self):
        with self.assertRaisesRegex(ValueError, 'Repeated'):
            json.loads('{"k":4,"k":5}', object_pairs_hook=distinct_keys)

    def test_altered_count(self):
        self.data['r4_15']['nodes'] -= 1
        with self.assertRaisesRegex(ValueError, 'Node count'):
            verify_catalog(self.data, self.src)

    def test_wrong_target(self):
        self.data['r4_15']['N'] = 14
        with self.assertRaisesRegex(ValueError, 'Claim changed'):
            verify_catalog(self.data, self.src)

    def test_mismatched_witness(self):
        self.data['r4_15']['witness'].reverse()
        with self.assertRaisesRegex(ValueError, 'diverge'):
            verify_catalog(self.data, self.src)

    def test_mismatched_tree(self):
        with self.assertRaisesRegex(ValueError, 'diverge'):
            verify_catalog(self.data, self.src.replace('(.branch 6 ', '(.branch 5 ', 1))

    def test_malformed_node(self):
        for node in ([], ['O', 0], ['P', [[0,1]], 'extra'], ['P', [[-1,1]]],
                     ['P', [[False,1]]], ['B', True, ['O'], ['O']]):
            with self.subTest(node=node), self.assertRaises(ValueError):
                verify_bnb(3, 5, 4, node)

    def test_empty_budget(self):
        with self.assertRaisesRegex(ValueError, 'parameters'):
            verify_bnb(3, 5, 5, ['O'])

    def test_statements_required(self):
        src = (ROOT / 'lean/Statements.lean').read_text('utf8')
        check_statements(src)
        for changed in ('', src.replace('≤ 41', '≤ 42', 1)):
            with self.assertRaisesRegex(ValueError, 'statement tests'):
                check_statements(changed)

    def test_commented_witness(self):
        original = next(line for line in self.src.splitlines() if line.startswith('def witness_r4_15 '))
        modified = original.replace('[0, 1,', '[1, 0,')
        for comment in ('/- /- old -/ ' + original + '\n-/', '-- ' + original):
            changed = self.src.replace(original, comment + '\n' + modified)
            with self.assertRaisesRegex(ValueError, 'diverge'):
                verify_catalog(self.data, changed)

    def test_false_packing(self):
        with self.assertRaisesRegex(ValueError, 'overlaps'):
            verify_bnb(3, 5, 3, ['P', [[0,1],[2,1]]])

    def test_invalid_witness_types(self):
        for value in (True, 1.0, -1, 3):
            with self.subTest(value=value), self.assertRaises(ValueError):
                verify_witness(3, 3, 1, [value])

    def test_gap_search_against_exhaustion(self):
        for n in range(1, 11):
            for k in range(3, 8):
                aps = [set(p) for p in itertools.combinations(range(n), k)
                       if len({y-x for x,y in zip(p,p[1:])}) == 1]
                for deleted in range(n+1):
                    exists = any(all(not ap.issubset(s) for ap in aps)
                                 for s in itertools.combinations(range(n), n-deleted))
                    mask, _, size = find_deletions(n, k, deleted)
                    self.assertEqual((size, mask is not None), (len(aps), exists), (n,k,deleted))

    def test_axiom_audit(self):
        a = "'X.a' does not depend on any axioms"
        b = "'X.b' depends on axioms: [propext, Quot.sound]"
        good = a + "\n" + b
        audit_log(good, ["X.a","X.b"])
        for log in ("", a, b + "\n" + a, good + "\n" + b, good + "\nerror",
                    good.replace("propext", "sorryAx"), good.replace("propext", "NewAssumption")):
            with self.subTest(log=log), self.assertRaises(ValueError):
                audit_log(log, ["X.a","X.b"])

    def test_f5_certificate_and_controls(self):
        f5_data = json.loads((ROOT / "f5_sq_cert.json").read_text("ascii"))
        f5_src = (ROOT / "lean/FiniteFieldF5.lean").read_text("utf8")
        verify_f5_catalog(f5_data, f5_src)
        with self.assertRaisesRegex(ValueError, "tooManyOut|packing|insufficient"):
            verify_f5_bnb(10, f5_data["init_in"], f5_data["tree"])
        with self.assertRaisesRegex(ValueError, "affine line"):
            verify_f5_witness(4, [0, 1, 2, 3])
        with self.assertRaisesRegex(ValueError, "diverge"):
            verify_f5_catalog(f5_data, f5_src.replace("def witness_F5_sq : List Nat := [0,", "def witness_F5_sq : List Nat := [1,", 1))
        verify_gowers_samples()


if __name__ == "__main__":
    unittest.main()
