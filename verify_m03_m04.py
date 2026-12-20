#!/usr/bin/env python3
"""
Independent zero-dependency Python verifier for M03 (r_4) & M04 (r_k, k>=5) certificates.
Replays every branch-and-bound refutation tree, checks every lower-bound witness, and verifies
5/5 adversarial planted-error negative controls are rejected.
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASES = {
    'r4_15': (4, 15, 10), 'r4_20': (4, 20, 12), 'r4_29': (4, 29, 17),
    'r5_25': (5, 25, 18), 'r6_21': (6, 21, 17), 'r8_23': (8, 23, 20),
}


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
        if not all(natural(x) for x in node[1:1+args]):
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
        if type(rec) is not dict or rec.keys() != {"k","N","B","tree","nodes","witness"}:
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


def main():
    data = json.loads((ROOT / "m03_m04_certs.json").read_text("ascii"),
                      object_pairs_hook=distinct_keys)
    verify_catalog(data, (ROOT / "lean/CertsM03M04.lean").read_text("utf8"))

    # 5 adversarial negative controls
    rejected = 0
    # NC1: Claim tighter bound r_4(20) <= 11
    try: verify_bnb(4, 20, 11, data["r4_20"]["tree"])
    except ValueError: rejected += 1
    # NC2: Claim tighter bound r_5(25) <= 17
    try: verify_bnb(5, 25, 17, data["r5_25"]["tree"])
    except ValueError: rejected += 1
    # NC3: Corrupt r_4(20) witness by adding a 4-AP
    try: verify_witness(4, 20, 4, [0, 1, 2, 3])
    except ValueError: rejected += 1
    # NC4: Corrupt r_4(29) tree with false tooManyOut root
    try: verify_bnb(4, 29, 17, ["O"])
    except ValueError: rejected += 1
    # NC5: Corrupt r_6(21) witness length
    try: verify_witness(6, 21, 18, data["r6_21"]["witness"])
    except ValueError: rejected += 1
    if rejected != 5:
        raise RuntimeError(f"Expected 5/5 controls rejected, got {rejected}")
    print(f"ALL {len(data)} M03/M04 EXACT CERTIFICATES VERIFIED | Negative controls: {rejected}/5 REJECTED")

if __name__ == "__main__":
    main()
