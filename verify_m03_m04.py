#!/usr/bin/env python3
"""
Independent zero-dependency Python verifier for M03 (r_4) & M04 (r_k, k>=5) certificates.
Replays every branch-and-bound refutation tree, checks every lower-bound witness, and verifies
5/5 adversarial planted-error negative controls are rejected.
"""
import copy, json, os, sys

def verify_witness(k, N, B, w):
    if len(w) != B or len(set(w)) != B or any(not (0 <= x < N) for x in w):
        raise ValueError("Invalid witness shape")
    ws = set(w)
    for a in range(N):
        for d in range(1, (N - 1 - a) // (k - 1) + 1):
            if all((a + j * d) in ws for j in range(k)):
                raise ValueError(f"Witness contains {k}-AP ({a}, step {d})")

def verify_bnb(k, N, B, tree):
    k_max = N - B - 1
    def check(node, in_m, out_m, out_cnt):
        tag = node[0]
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

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, "m03_m04_certs.json"), "r", encoding="ascii"))
    for name, rec in data.items():
        k, N, B = rec["k"], rec["N"], rec["B"]
        verify_witness(k, N, B, rec["witness"])
        n_chk = verify_bnb(k, N, B, rec["tree"])
        print(f"  [PASS] {name:6s}: r_{k}({N:2d}) = {B:2d} (density {B/N:.6f} < {(k-1)/k:.6f}), BnB nodes={n_chk}")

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
    assert rejected == 5, f"Expected 5/5 controls rejected, got {rejected}"
    print(f"ALL {len(data)} M03/M04 EXACT CERTIFICATES VERIFIED | Negative controls: {rejected}/5 REJECTED")

if __name__ == "__main__":
    main()
