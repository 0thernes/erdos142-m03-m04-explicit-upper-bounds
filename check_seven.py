"""Independent finite computation for k=7, N=49. The upper search is Python only."""
from pathlib import Path
from verify_m03_m04 import proof_source, verify_witness


def find_deletions(n, k, omitted):
    """Find a deletion set of exactly this size, or exhaust all possible gaps.

    Number sites from 1 to n and add sentinels 0,n+1. Any two successive
    deletions, including the sentinels, differ by at most k. Before adding
    the next deletion, every new kept endpoint must avoid completing an AP.
    """
    if not 2 <= k or not 0 <= omitted <= n:
        raise ValueError("Invalid search parameters")
    endings = [[] for _ in range(n+1)]
    for end in range(1, n+1):
        for step in range(1, (end-1)//(k-1)+1):
            endings[end].append(sum(1 << (end-step*i) for i in range(k)))
    visited = 0

    def visit(prev, left, mask):
        nonlocal visited
        visited += 1
        # A deletion at x leaves left more gaps, including the final one.
        lo = max(prev+1, n+1-k*left)
        hi = min(prev+k, n+1-left)
        for x in range(prev+1, hi+1):
            if x >= lo:
                if left == 0:
                    return mask  # x is the final sentinel
                result = visit(x, left-1, mask | (1 << x))
                if result is not None:
                    return result
            # Larger choices keep x. All earlier choices of deletions are fixed.
            if x <= n and any(mask & edge == 0 for edge in endings[x]):
                break
        return None

    found = visit(0, omitted, 0)
    return found, visited, sum(map(len, endings))


def main():
    deleted = {1, 3, 9, 14, 18, 19, 20, 22, 29, 36, 43}
    witness = [x-1 for x in range(1, 50) if x not in deleted]
    verify_witness(7, 49, 38, witness)
    src = (Path(__file__).parent / "lean/CertsM03M04.lean").read_text("utf8")
    _, body = proof_source(src).split("def witness_r7_49 : List Nat :=\n")
    actual = body.split("\n\n")[0]
    if " ".join(actual.split()) != str(witness):
        raise ValueError("The Lean witness differs")
    mask, visited, count = find_deletions(49, 7, 10)
    if count != 176 or mask is not None:
        raise RuntimeError(f"Ten-deletion exclusion failed: {count}, {mask}")
    # Check the solver accepts a nearby satisfiable instance and verify its witness.
    possible, _, _ = find_deletions(49, 7, 11)
    if possible is None:
        raise RuntimeError("Solver rejected the feasible case")
    verify_witness(7, 49, 38, [x-1 for x in range(1, 50) if not (possible >> x) & 1])
    print(f"r_7(49) = 38 by computation, {count} progressions, {visited} search nodes.")
    print("The Lean bounds at 49 are 38 <= r_7(49) <= 41.")


if __name__ == "__main__":
    main()
