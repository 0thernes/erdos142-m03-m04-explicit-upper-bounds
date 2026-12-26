#!/usr/bin/env python3
"""
Independent zero-dependency Python verifier for M03 (r_4), M04 (r_k, k>=5),
higher-order Gowers uniformity samples, and the F_5^2 finite-field 4-AP certificate.
Replays every branch-and-bound refutation tree, checks every lower-bound witness,
verifies exact Lean transcription, and verifies 8/8 adversarial negative controls are rejected.
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASES = {
    'r4_15': (4, 15, 10), 'r4_20': (4, 20, 12), 'r4_29': (4, 29, 17),
    'r5_25': (5, 25, 18), 'r6_21': (6, 21, 17), 'r8_23': (8, 23, 20),
}

F5_LINES = (
    [tuple(5 * x + y for y in range(5)) for x in range(5)] +
    [tuple(5 * x + ((m * x + b) % 5) for x in range(5)) for m in range(5) for b in range(5)]
)
F5_LINE_MASKS = [sum(1 << p for p in L) for L in F5_LINES]
F5_ALL25 = (1 << 25) - 1


def distinct_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Repeated JSON field: {key}")
        result[key] = value
    return result


def natural(x):
    return type(x) is int and x >= 0


def verify_witness(k, N, B, w):
    if not all(natural(x) for x in (k, N, B)) or k < 2 or B > N:
        raise ValueError("Invalid witness parameters")
    if (type(w) is not list or len(w) != B or
            any(not natural(x) or x >= N for x in w) or len(set(w)) != B):
        raise ValueError("Invalid witness shape")
    ws = set(w)
    for a in range(N):
        for d in range(1, (N - 1 - a) // (k - 1) + 1):
            if all((a + j * d) in ws for j in range(k)):
                raise ValueError(f"Witness contains {k}-AP ({a}, step {d})")


def verify_bnb(k, N, B, tree):
    if not all(natural(x) for x in (k, N, B)) or k < 2 or B >= N:
        raise ValueError("Invalid certificate parameters")
    k_max = N - B - 1

    def check(node, in_m, out_m, out_cnt):
        arity = {"K": 3, "O": 1, "P": 2, "U": 5, "B": 4}
        if (type(node) is not list or not node or type(node[0]) is not str
                or arity.get(node[0]) != len(node)):
            raise ValueError("Invalid node shape")
        tag = node[0]
        args = {"K": 2, "O": 0, "P": 0, "U": 3, "B": 1}[tag]
        if not all(natural(x) for x in node[1:1 + args]):
            raise ValueError("Node values must be natural numbers")
        if tag == "K":
            _, a, d = node
            if not (d > 0 and a + (k - 1) * d < N):
                raise ValueError("Invalid contra AP bounds")
            for j in range(k):
                if not ((in_m >> (a + j * d)) & 1):
                    raise ValueError("Contra AP not fully in in_m")
            return 1
        elif tag == "O":
            if not (out_cnt > k_max):
                raise ValueError("tooManyOut not exceeded")
            return 1
        elif tag == "P":
            aps = node[1]
            if type(aps) is not list or any(type(pair) is not list or len(pair) != 2
                                          or not all(map(natural, pair)) for pair in aps):
                raise ValueError("Invalid packing list")
            if not (out_cnt + len(aps) > k_max):
                raise ValueError("Packing bound insufficient")
            used = 0
            for a, d in aps:
                if not (d > 0 and a + (k - 1) * d < N):
                    raise ValueError("Invalid pack AP bounds")
                m = 0
                for j in range(k):
                    m |= (1 << (a + j * d))
                if (m & out_m) or (m & used):
                    raise ValueError("Pack AP overlaps out_m or previous AP")
                used |= m
            return 1
        elif tag == "U":
            _, x, a, d, nxt = node
            if not (0 <= x < N) or ((in_m | out_m) >> x) & 1:
                raise ValueError("Invalid unit variable")
            if not (d > 0 and a + (k - 1) * d < N):
                raise ValueError("Invalid unit AP bounds")
            members = [a + j * d for j in range(k)]
            if x not in members:
                raise ValueError("Unit variable not in AP")
            for v in members:
                if v != x and not ((in_m >> v) & 1):
                    raise ValueError("Other unit AP member not forced IN")
            return 1 + check(nxt, in_m, out_m | (1 << x), out_cnt + 1)
        elif tag == "B":
            _, x, t_in, t_out = node
            if not (0 <= x < N) or ((in_m | out_m) >> x) & 1:
                raise ValueError("Invalid branch variable")
            return 1 + check(t_in, in_m | (1 << x), out_m, out_cnt) + check(t_out, in_m, out_m | (1 << x), out_cnt + 1)
        else:
            raise ValueError(f"Unknown node tag {tag}")
    return check(tree, 0, 0, 0)


def verify_f5_witness(B, w):
    if not natural(B) or B > 25:
        raise ValueError("Invalid F_5^2 witness bound")
    if (type(w) is not list or len(w) != B or
            any(not natural(x) or x >= 25 for x in w) or len(set(w)) != B):
        raise ValueError("Invalid F_5^2 witness shape")
    wm = sum(1 << x for x in w)
    for idx, lm in enumerate(F5_LINE_MASKS):
        if (wm & lm).bit_count() >= 4:
            raise ValueError(f"F_5^2 witness has >= 4 points on affine line {idx}")


def verify_f5_bnb(B, init_in, tree):
    if not natural(B) or B >= 25 or type(init_in) is not list or len(init_in) != 3:
        raise ValueError("Invalid F_5^2 certificate parameters")
    if any(not natural(x) or x >= 25 for x in init_in) or set(init_in) != {0, 1, 5}:
        raise ValueError("F_5^2 init_in must be the AGL(2,5) normalized triple {0, 1, 5}")
    k_max = 25 - B - 1

    def check(node, in_m, out_m, out_cnt):
        arity = {"O": 1, "K": 2, "P": 2, "U": 4, "B": 4}
        if (type(node) is not list or not node or type(node[0]) is not str
                or arity.get(node[0]) != len(node)):
            raise ValueError("Invalid F_5^2 node shape")
        tag = node[0]
        if tag == "O":
            if not (out_cnt > k_max):
                raise ValueError("F_5^2 tooManyOut not exceeded")
            return 1
        elif tag == "K":
            l = node[1]
            if not natural(l) or l >= 30:
                raise ValueError("Invalid F_5^2 contra line index")
            if (in_m & F5_LINE_MASKS[l]).bit_count() < 4:
                raise ValueError("F_5^2 contra line has < 4 forced IN points")
            return 1
        elif tag == "P":
            ls = node[1]
            if type(ls) is not list or any(not natural(l) or l >= 30 for l in ls):
                raise ValueError("Invalid F_5^2 pack list")
            used = 0
            acc = out_cnt
            for l in ls:
                lm = F5_LINE_MASKS[l]
                oc = (lm & out_m).bit_count()
                if oc >= 2:
                    raise ValueError("F_5^2 pack line already has >= 2 outs")
                rem = lm & (F5_ALL25 ^ out_m)
                if rem & used:
                    raise ValueError("F_5^2 pack line overlaps previous line")
                used |= rem
                acc += (2 - oc)
            if not (acc > k_max):
                raise ValueError("F_5^2 packing bound insufficient")
            return 1
        elif tag == "U":
            _, x, l, nxt = node
            if not (natural(x) and x < 25 and natural(l) and l < 30):
                raise ValueError("Invalid F_5^2 unit args")
            if ((in_m | out_m) >> x) & 1:
                raise ValueError("F_5^2 unit variable already assigned")
            lm = F5_LINE_MASKS[l]
            if not ((lm >> x) & 1) or (in_m & lm).bit_count() < 3:
                raise ValueError("F_5^2 unit line does not force variable")
            return 1 + check(nxt, in_m, out_m | (1 << x), out_cnt + 1)
        elif tag == "B":
            _, x, t_in, t_out = node
            if not (natural(x) and x < 25) or ((in_m | out_m) >> x) & 1:
                raise ValueError("Invalid F_5^2 branch variable")
            return 1 + check(t_in, in_m | (1 << x), out_m, out_cnt) + check(t_out, in_m, out_m | (1 << x), out_cnt + 1)
        else:
            raise ValueError(f"Unknown F_5^2 node tag {tag}")

    init_mask = sum(1 << x for x in init_in)
    return check(tree, init_mask, 0, 0)


def lean_tree(node):
    """Render the common proof object in the syntax of CertsM03M04.lean."""
    tag, *a = node
    if tag == "O":
        return ".tooManyOut"
    if tag == "K":
        return f"(.contra {a[0]} {a[1]})"
    if tag == "P":
        return "(.pack [" + ", ".join(f"({x},{y})" for x, y in a[0]) + "])"
    if tag == "U":
        return f"(.unit {a[0]} {a[1]} {a[2]} {lean_tree(a[3])})"
    return f"(.branch {a[0]} {lean_tree(a[1])} {lean_tree(a[2])})"


def lean_f5_tree(node):
    """Render the F_5^2 proof object in the syntax of FiniteFieldF5.lean."""
    tag, *a = node
    if tag == "O":
        return ".tooManyOut"
    if tag == "K":
        return f"(.contra {a[0]})"
    if tag == "P":
        return "(.pack [" + ", ".join(str(x) for x in a[0]) + "])"
    if tag == "U":
        return f"(.unit {a[0]} {a[1]} {lean_f5_tree(a[2])})"
    return f"(.branch {a[0]} {lean_f5_tree(a[1])} {lean_f5_tree(a[2])})"


def proof_source(source):
    """Remove comments in this data module, which has no string literals."""
    parts, depth, start = [], 0, 0
    for m in re.finditer(r"/-|-/", source):
        if not depth:
            parts.append(source[start:m.start()])
        depth += 1 if m.group() == "/-" else -1
        if depth < 0:
            raise ValueError("Unmatched end of Lean comment")
        if not depth:
            start = m.end()
            parts.append(" ")
    if depth:
        raise ValueError("Unclosed Lean comment")
    parts.append(source[start:])
    code = re.sub(r"--[^\n]*", "", "".join(parts))
    if '"' in code:
        raise ValueError("Unexpected string in the Lean data module")
    return code


def verify_catalog(data, source):
    source = proof_source(source)
    if type(data) is not dict or data.keys() != BASES.keys():
        raise ValueError("Expected exactly six named certificates")
    for name, rec in data.items():
        if type(rec) is not dict or rec.keys() != {"k", "N", "B", "tree", "nodes", "witness"}:
            raise ValueError(f"Unexpected record structure: {name}")
        k, N, B = rec["k"], rec["N"], rec["B"]
        if not all(map(natural, (k, N, B, rec["nodes"]))) or (k, N, B) != BASES[name]:
            raise ValueError(f"Claim changed: {name}")
        verify_witness(k, N, B, rec["witness"])
        n_chk = verify_bnb(k, N, B, rec["tree"])
        if rec["nodes"] != n_chk:
            raise ValueError(f"Node count mismatch: {name}")
        tree = f"def cert_{name} : Cert :=\n  {lean_tree(rec['tree'])}\n"
        witness = f"def witness_{name} : List Nat := {rec['witness']}\n"
        if source.count(tree) != 1 or source.count(witness) != 1:
            raise ValueError(f"JSON and Lean proof data diverge: {name}")
        print(f"  [PASS] {name:6s}: r_{k}({N:2d}) = {B:2d} (density {B/N:.6f} < {(k-1)/k:.6f}), BnB nodes={n_chk}")


def verify_f5_catalog(f5_data, f5_source):
    f5_source = proof_source(f5_source)
    if type(f5_data) is not dict or f5_data.keys() != {"space", "bound", "init_in", "nodes", "witness", "tree"}:
        raise ValueError("Unexpected F_5^2 certificate structure")
    if f5_data["space"] != "F_5^2" or f5_data["bound"] != 11:
        raise ValueError("F_5^2 claim changed")
    verify_f5_witness(f5_data["bound"], f5_data["witness"])
    n_chk = verify_f5_bnb(f5_data["bound"], f5_data["init_in"], f5_data["tree"])
    if f5_data["nodes"] != n_chk:
        raise ValueError("F_5^2 node count mismatch")
    tree = f"def cert_F5_sq : F5Cert :=\n  {lean_f5_tree(f5_data['tree'])}\n"
    witness = f"def witness_F5_sq : List Nat := {f5_data['witness']}\n"
    if f5_source.count(tree) != 1 or f5_source.count(witness) != 1:
        raise ValueError("JSON and Lean F_5^2 proof data diverge")
    print(f"  [PASS] F_5^2 : r_4(F_5^2) = 11 (density {11/25:.6f} < {3/5:.6f}), BnB nodes={n_chk}")


def verify_gowers_samples():
    """Exact-integer cross-checks of GowersHigherOrder theorems on concrete instances."""
    def gowers_E(N, s, f):
        if s == 0:
            return sum(f[x % N] for x in range(N))
        return sum(gowers_E(N, s - 1, [f[x % N] * f[(x + h) % N] for x in range(N)]) for h in range(N))

    # 1. Z/4Z quadratic phase separation: E_1 = 0, E_2 = 32, E_3 = 256
    q4 = [1, 1, -1, -1]
    assert (gowers_E(4, 1, q4), gowers_E(4, 2, q4), gowers_E(4, 3, q4)) == (0, 32, 256)

    # 2. fourAP_free_large_U3 on cyclic 4-AP-free A = {0, 1, 2} in Z/5Z and A = {0, 1, 2, 4} in Z/7Z
    for N, A in [(5, {0, 1, 2}), (7, {0, 1, 2, 4})]:
        for x in range(N):
            for d in range(1, N):
                assert not all((x + j * d) % N in A for j in range(4))
        c = len(A)
        fA = [N * (1 if x in A else 0) - c for x in range(N)]
        E3 = gowers_E(N, 3, fA)
        lhs = (c ** 4 - (N ** 2) * c) ** 8
        rhs = 256 * (N ** 20) * E3
        assert lhs <= rhs, f"U^3 obstruction failed at N={N}"

    # 3. Bent function U^2 vs U^3 exponential separation on F_2^{2m} for m = 1, 2
    def parity(m, x, y):
        return (x & y).bit_count() & 1

    def gowers_F2(m, s, f):
        sz = 1 << m
        if s == 0:
            return sum(f[x][y] for x in range(sz) for y in range(sz))
        return sum(
            gowers_F2(m, s - 1, [[f[x][y] * f[x ^ h][y ^ k] for y in range(sz)] for x in range(sz)])
            for h in range(sz) for k in range(sz)
        )

    for m in (1, 2):
        sz = 1 << m
        bent = [[-1 if parity(m, x, y) else 1 for y in range(sz)] for x in range(sz)]
        G = 1 << (2 * m)
        assert gowers_F2(m, 2, bent) == G ** 2
        assert gowers_F2(m, 3, bent) == G ** 4
    print("  [PASS] Gowers exact-integer samples: Z/4Z quad (0,32,256), Z/5Z & Z/7Z U^3 obstruction, F_2^{2m} bent (m=1,2)")


def main():
    data = json.loads((ROOT / "m03_m04_certs.json").read_text("ascii"),
                      object_pairs_hook=distinct_keys)
    verify_catalog(data, (ROOT / "lean/CertsM03M04.lean").read_text("utf8"))

    f5_data = json.loads((ROOT / "f5_sq_cert.json").read_text("ascii"),
                         object_pairs_hook=distinct_keys)
    verify_f5_catalog(f5_data, (ROOT / "lean/FiniteFieldF5.lean").read_text("utf8"))
    verify_gowers_samples()

    # 8 adversarial negative controls (5 interval + 3 finite-field F_5^2)
    rejected = 0
    try: verify_bnb(4, 20, 11, data["r4_20"]["tree"])
    except ValueError: rejected += 1
    try: verify_bnb(5, 25, 17, data["r5_25"]["tree"])
    except ValueError: rejected += 1
    try: verify_witness(4, 20, 4, [0, 1, 2, 3])
    except ValueError: rejected += 1
    try: verify_bnb(4, 29, 17, ["O"])
    except ValueError: rejected += 1
    try: verify_witness(6, 21, 18, data["r6_21"]["witness"])
    except ValueError: rejected += 1
    # NC6: Claim tighter bound r_4(F_5^2) <= 10
    try: verify_f5_bnb(10, f5_data["init_in"], f5_data["tree"])
    except ValueError: rejected += 1
    # NC7: Corrupt F_5^2 witness with 4 points on vertical line x = 0
    try: verify_f5_witness(4, [0, 1, 2, 3])
    except ValueError: rejected += 1
    # NC8: Corrupt F_5^2 tree with false tooManyOut root
    try: verify_f5_bnb(11, f5_data["init_in"], ["O"])
    except ValueError: rejected += 1
    if rejected != 8:
        raise RuntimeError(f"Expected 8/8 controls rejected, got {rejected}")
    print(f"ALL {len(data)} INTERVAL + F_5^2 CERTIFICATES & GOWERS CHECKS VERIFIED | Negative controls: {rejected}/8 REJECTED")


if __name__ == "__main__":
    main()
