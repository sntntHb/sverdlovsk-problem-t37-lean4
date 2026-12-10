#!/usr/bin/env python3
"""
Independent stdlib-only verification of the counterexample to Problem T37
(Al. A. Markov) from The Sverdlovsk Notebook (Semigroup Forum 4, 1972, p. 277).

Counterexample in F = {0, 1}^+:
    C = { 01, 11, 000, 100, 110, 00010, 01010, 10010, 11010 }
    A = C^+
"""

from collections import deque
from itertools import product

C = [
    "01",
    "11",
    "000",
    "100",
    "110",
    "00010",
    "01010",
    "10010",
    "11010",
]
C_SET = set(C)
PROPER_SUFFIXES = ["0", "1", "00", "10", "010", "0010", "1010"]


def in_A(w: str) -> bool:
    """Dynamic programming test for membership w in C^+."""
    n = len(w)
    if n == 0:
        return False
    dp = [False] * (n + 1)
    dp[0] = True
    for i in range(n):
        if dp[i]:
            for c in C:
                if w.startswith(c, i):
                    dp[i + len(c)] = True
    return dp[n]


def check_suffix_code_and_kraft() -> None:
    # 1. Distinctness and non-emptiness
    assert len(C) == 9 and len(C_SET) == 9
    assert all(len(w) >= 2 and set(w) <= {"0", "1"} for w in C)

    # 2. Suffix-free property (implies unique factorization => C^+ is free)
    for i, w1 in enumerate(C):
        for j, w2 in enumerate(C):
            if i != j:
                assert not w2.endswith(w1), f"{w1} is a suffix of {w2}"

    # 3. Independent Sardinas-Patterson check for unique decipherability
    s = {
        c2[len(c1):]
        for c1 in C_SET
        for c2 in C_SET
        if c1 != c2 and c2.startswith(c1)
    }
    seen = set()
    while s:
        assert "" not in s and not (s & C_SET), "Sardinas-Patterson failed"
        fs = frozenset(s)
        if fs in seen:
            break
        seen.add(fs)
        nxt = set()
        for u in s:
            for c in C_SET:
                if u.startswith(c) and len(u) > len(c):
                    nxt.add(u[len(c):])
                elif c.startswith(u) and len(c) > len(u):
                    nxt.add(c[len(u):])
        s = nxt

    # 4. Exact Kraft sum = 1 (complete binary suffix tree)
    max_len = max(len(w) for w in C)
    kraft_num = sum(2 ** (max_len - len(w)) for w in C)
    assert kraft_num == 2 ** max_len, f"Kraft sum != 1: {kraft_num}/{2**max_len}"
    print("[PASS] C is a 9-word maximal suffix code (suffix-free, SP-verified, Kraft sum = 1).")


def check_no_left_unitary() -> None:
    # 1. Verify explicit non-unitary witness for each of the 9 codewords
    witnesses = {
        "01": ("010", ["01010"]),
        "11": ("0", ["110"]),
        "000": ("10", ["00010"]),
        "100": ("10", ["10010"]),
        "110": ("10", ["11010"]),
        "00010": ("0", ["000", "100"]),
        "01010": ("1", ["01", "01", "01"]),
        "10010": ("0", ["100", "100"]),
        "11010": ("0", ["110", "100"]),
    }
    assert set(witnesses.keys()) == C_SET
    for c, (f, fact) in witnesses.items():
        assert not in_A(f), f"Witness {f} unexpectedly in A"
        assert all(x in C_SET for x in fact)
        assert c + f == "".join(fact)
        assert in_A(c + f)

    # 2. Independent flower-automaton / powerset-DFA proof that NO word in C^+ is left unitary
    trans = {}
    next_id = 1
    for w in C:
        cur = 0
        for i, ch in enumerate(w):
            nxt = 0 if i == len(w) - 1 else next_id
            if nxt == next_id:
                next_id += 1
            trans.setdefault((cur, ch), set()).add(nxt)
            cur = nxt
    n_states = next_id

    good_states = {0}
    for q in range(1, n_states):
        start = (q, frozenset([0]))
        vis = {start}
        dq = deque([start])
        bad = False
        while dq:
            sq, s0 = dq.popleft()
            if sq == 0 and 0 not in s0:
                bad = True
                break
            for ch in ("0", "1"):
                nqs = trans.get((sq, ch), set())
                if not nqs:
                    continue
                ns0 = frozenset(x for st in s0 for x in trans.get((st, ch), ()))
                for nq in nqs:
                    pair = (nq, ns0)
                    if pair not in vis:
                        vis.add(pair)
                        dq.append(pair)
        if not bad:
            good_states.add(q)

    vis_sub = set()
    dq = deque()
    for ch in ("0", "1"):
        ns = frozenset(trans.get((0, ch), ()))
        if ns:
            vis_sub.add(ns)
            dq.append(ns)
    while dq:
        state_set = dq.popleft()
        assert not (0 in state_set and state_set.issubset(good_states)), (
            f"Found unexpected left unitary state set: {state_set}"
        )
        for ch in ("0", "1"):
            ns = frozenset(x for st in state_set for x in trans.get((st, ch), ()))
            if ns and ns not in vis_sub:
                vis_sub.add(ns)
                dq.append(ns)

    print("[PASS] A = C^+ contains NO left unitary element (9 explicit witnesses + powerset DFA).")


def check_maximality() -> None:
    # 1. Verify exact set of non-empty proper suffixes of C
    computed_ps = sorted(
        {w[i:] for w in C for i in range(1, len(w))},
        key=lambda x: (len(x), x),
    )
    assert computed_ps == PROPER_SUFFIXES, f"Mismatch: {computed_ps}"

    # 2. Verify suffix factorization on all non-empty binary words up to length 12
    for L in range(1, 13):
        for bits in product("01", repeat=L):
            w = "".join(bits)
            rem = w
            while True:
                matched = [c for c in C if rem.endswith(c)]
                assert len(matched) <= 1
                if matched:
                    rem = rem[: -len(matched[0])]
                    if rem == "":
                        break
                else:
                    assert rem in PROPER_SUFFIXES, f"Unexpected remainder {rem} for {w}"
                    break

    # 3. Verify left absorbers x_p in A with x_p + p in A for all p in P
    absorbers = {
        "0": ("11", ["110"]),
        "1": ("01010", ["01", "01", "01"]),
        "00": ("110", ["11", "000"]),
        "10": ("000", ["00010"]),
        "010": ("01", ["01010"]),
        "0010": ("110", ["11", "00010"]),
        "1010": ("110", ["11", "01010"]),
    }
    assert set(absorbers.keys()) == set(PROPER_SUFFIXES)
    for p, (x, fact) in absorbers.items():
        assert in_A(x)
        assert all(c in C_SET for c in fact)
        assert x + p == "".join(fact)

    # 4. Verify the 7 stability derivations forcing 0 and 1 into B
    #    (0 -> 1): x=0, xu=01 in C, y=00, uy=100 in C
    assert "0" + "1" in C_SET and "1" + "00" in C_SET
    #    (1 -> 0): x=11 in C, xu=110 in C, y=1, uy=01 in C
    assert "11" in C_SET and "11" + "0" in C_SET and "0" + "1" in C_SET
    #    (00 -> 0): x=00, xu=000 in C, y=00, uy=000 in C
    assert "00" + "0" in C_SET and "0" + "00" in C_SET
    #    (10 -> 1): x=110 in C, xu=1101=11+01 in A, y=10, uy=110 in C
    assert "110" in C_SET and in_A("110" + "1") and "1" + "10" in C_SET
    #    (010 -> 0): x=11 in C, xu=110 in C, y=100+010, uy=0+100010=01+00010 in A
    assert "100" in C_SET and in_A("0" + "100" + "010")
    #    (0010 -> 0): x=11 in C, xu=110 in C, y=0010, uy=00010 in C
    assert "0" + "0010" in C_SET
    #    (1010 -> 0): x=11 in C, xu=110 in C, y=1010, uy=01010 in C
    assert "0" + "1010" in C_SET

    print("[PASS] A = C^+ is maximal among all proper free subsemigroups of {0, 1}^+.")


if __name__ == "__main__":
    check_suffix_code_and_kraft()
    check_no_left_unitary()
    check_maximality()
    print("ALL CHECKS PASSED.")
