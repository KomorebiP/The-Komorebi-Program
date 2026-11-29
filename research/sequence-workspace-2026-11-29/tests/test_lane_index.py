"""Small exact benchmarks and rejected mutations. Author: Komorebi P."""
import importlib.util
import itertools
import pathlib
import unittest

SRC = pathlib.Path(__file__).resolve().parents[1] / "src"


def load(name):
    spec = importlib.util.spec_from_file_location(name, SRC / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


b = load("build_lane_index")
v = load("verify_lane_index")


class LaneIndexTests(unittest.TestCase):
    def test_known_packet_denominators(self):
        for q, q2, q4 in [((1, -1, -1), (1, -3, 1), (1, -7, 1)),
                          ((1, 0, -1), (1, -1), (1, -1)),
                          ((1, -2, 1), (1, -2, 1), (1, -2, 1)),
                          ((1, 0, 0, 0, -1), (1, 0, -1), (1, -1)),
                          ((1,), (1,), (1,))]:
            first, cert1 = b.mapped_with_certificate(q)
            second, cert2 = b.mapped_with_certificate(first)
            self.assertEqual(first, q2)
            self.assertEqual(second, q4)
            v._check_map(q, first, cert1)
            v._check_map(first, second, cert2)

    def test_radical_and_content_sign(self):
        self.assertEqual(b.primitive((-4, 8, -4, 0)), (1, -2, 1))
        radical, cert = b.radical_with_certificate((1, -2, 1))
        self.assertEqual(radical, (1, -1))
        self.assertEqual(v._check_gcd((1, -2, 1), (-2, 2), cert), (1, -1))
        with self.assertRaises(ValueError):
            b.mapped_with_certificate((0, 1))

    def test_zero_negative_offset_and_transient(self):
        zero = dict(id=4, offset=-3, p=[0], q=[1])
        finite = dict(id=5, offset=100, p=[0, 0, 0, 0, 1], q=[1])
        b.validate_models([zero, finite], 2)
        self.assertEqual(b.label_row(zero, 0, 0), [4, -3, None, 0, 0, 0])
        self.assertEqual(b.label_row(finite, 0, 0), [5, 100, 4, 2, 0, 0])
        with self.assertRaises(ValueError):
            b.validate_models([finite, zero])
        with self.assertRaises(ValueError):
            b.validate_models([dict(id=1, offset=0, p=[0], q=[1, -1])])

    def test_signed_products_against_naive_convolution(self):
        cases = [((1, -2, 3), (4, 0, -5)), ((-8,), (3,)), ((0,), (1, -1))]
        # Forces the producer's byte-plane branch, with mixed signs and carries.
        cases.append((tuple((-1) ** i * (i + 1) for i in range(230)), tuple(7 - i for i in range(240))))
        for a, c in cases:
            expected = [0] * (len(a) + len(c) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(c):
                    expected[i + j] += x * y
            self.assertEqual(b.mul(a, c), b.trim(expected))
            self.assertEqual(v._multiply(a, c), b.trim(expected))

    def test_exact_division_and_gcd_mutations(self):
        a, c = (2, -3, 1), (1, -1)
        self.assertEqual(b.exact_quotient(a, c), (2, -1))
        self.assertEqual(v._quotient(a, c), (2, -1))
        cert = {"gcd": ["1"], "coprime_prime": 65521}
        with self.assertRaises(ValueError):
            v._check_gcd(a, c, cert)  # common factor is deliberately omitted
        with self.assertRaises(ValueError):
            v._check_gcd(a, c, {"gcd": ["1", "1"], "coprime_prime": None})
        self.assertFalse(v._mod_coprime(a, c, 65521))
        self.assertTrue(v._mod_coprime((1, 1), (1, -1), 65521))

    def test_complete_incidence_and_rejected_edges(self):
        sources = [(1,), (1, -2), (1, -2, 1)]
        radicals = [(1,), (1, -2), (1, -1)]
        expected = [[0], [0, 1], [0, 2]]
        found, _ = b.adjacency(sources, radicals)
        self.assertEqual(found, expected)
        v.check_edges(sources, radicals, found)
        for changed in [[[0], [0], [0, 2]], [[0, 2], [0, 1], [0, 2]], [[0], [0, 1, 1], [0, 2]]]:
            with self.assertRaises(ValueError):
                v.check_edges(sources, radicals, changed)

    def test_histogram_counts_against_direct_tiny_pairs_and_bitsets(self):
        # zero, finite prefix, unit series, delayed unit, different pole support
        labels = [[1, -1, None, 0, 0, 0], [2, 0, 0, 1, 0, 0],
                  [3, 0, 0, 0, 1, 1], [4, 3, 2, 1, 1, 1], [5, 0, 0, 0, 2, 2]]
        adjacency = [[0], [0, 1], [0, 2]]
        counts = b.aggregate(labels, adjacency)
        direct = collections_count(labels, adjacency)
        for key in direct:
            self.assertEqual(counts[key], direct[key], key)
        self.assertEqual(counts, v.count_with_bitsets(labels, adjacency))
        # zero -> finite support is eventual-tail polynomial membership only.
        self.assertIn(labels[1][5], adjacency[labels[0][4]])
        self.assertLess(labels[0][3], labels[1][3])

    def test_changed_packet_certificate_rejected(self):
        q2, cert = b.mapped_with_certificate((1, -1, -1))
        with self.assertRaises(ValueError):
            v._check_map((1, -1, -1), (1, -4, 1), cert)
        with self.assertRaises(ValueError):
            v._poly(["01"])
        with self.assertRaises(ValueError):
            v._poly(["1", "0"])


def collections_count(labels, adjacency):
    names = ["causal_pairs", "polynomial_tail_pairs", "polynomial_full_pairs", "tail_union_pairs", "full_union_pairs"]
    counts = dict.fromkeys(names, 0)
    for source, target in itertools.permutations(labels, 2):
        causal = target[2] is None or (source[2] is not None and target[2] >= source[2])
        tail = target[5] in adjacency[source[4]]
        full = tail and source[3] >= target[3]
        for key, value in zip(names, [causal, tail, full, causal or tail, causal or full]):
            counts[key] += value
    return counts


if __name__ == "__main__":
    unittest.main()
