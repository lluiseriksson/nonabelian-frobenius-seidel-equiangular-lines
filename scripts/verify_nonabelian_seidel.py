#!/usr/bin/env python3
"""Zero-float AST-audited verifier for:
Beyond Kronecker-Weber and Second Moments: Non-Abelian & Unsolvable Frobenius-Group
Equiangular Line Hierarchies (S_3, S_4, S_5, S_6), the Universal Seidel Higher-Trace
Congruence Tower, and Cubic-Lattice Obstructions Beyond the Galois-Rayleigh Sandwich.

Pure Python stdlib ONLY (0 float literals, 0 float() calls, 0 ast.Div operators).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import List, Sequence, Tuple

ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)

# =============================================================================
# 0. Self-AST Zero-Float / Zero-Div Audit
# =============================================================================


def ast_self_audit(path: Path) -> dict:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    float_lits = 0
    float_calls = 0
    div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
    assert float_lits == 0, f"float literals found: {float_lits}"
    assert float_calls == 0, f"float() calls found: {float_calls}"
    assert div_nodes == 0, f"ast.Div nodes found: {div_nodes}"
    return {
        "float_literals": float_lits,
        "float_calls": float_calls,
        "ast_div_nodes": div_nodes,
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


# =============================================================================
# 1. Exact Polynomial Arithmetic over Q[y] & F_q[y] + Sturm Root Isolation
# =============================================================================


def poly_trim(p: Sequence[Fraction]) -> List[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == ZERO:
        out.pop()
    return out


def poly_add(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    res = [ZERO] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    res = [ZERO] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    if (len(a) == 1 and a[0] == ZERO) or (len(b) == 1 and b[0] == ZERO):
        return [ZERO]
    res = [ZERO] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == ZERO:
            continue
        for j, bj in enumerate(b):
            if bj != ZERO:
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_divmod(a: Sequence[Fraction], b: Sequence[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    db = len(b) - 1
    assert not (db == 0 and b[0] == ZERO)
    if len(a) - 1 < db:
        return [ZERO], a
    rem = list(a)
    q = [ZERO] * (len(a) - db)
    lb = b[-1]
    for k in range(len(a) - 1, db - 1, -1):
        c = rem[k] * Fraction(lb.denominator, lb.numerator)
        q[k - db] = c
        if c != ZERO:
            for j in range(db + 1):
                rem[k - db + j] -= c * b[j]
    return poly_trim(q), poly_trim(rem)


def poly_gcd(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == ZERO):
        _, r = poly_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    inv = Fraction(lc.denominator, lc.numerator)
    return [c * inv for c in a]


def poly_deriv(p: Sequence[Fraction]) -> List[Fraction]:
    if len(p) <= 1:
        return [ZERO]
    return poly_trim([p[i] * Fraction(i) for i in range(1, len(p))])


def poly_eval(p: Sequence[Fraction], x: Fraction) -> Fraction:
    acc = ZERO
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sturm_chain(p: Sequence[Fraction]) -> List[List[Fraction]]:
    p0 = poly_trim(p)
    p1 = poly_deriv(p0)
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, r = poly_divmod(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == ZERO:
            break
        chain.append([-c for c in r])
    return chain


def sturm_sign_changes(chain: Sequence[Sequence[Fraction]], x: Fraction) -> int:
    signs = []
    for p in chain:
        v = poly_eval(p, x)
        if v > ZERO:
            signs.append(1)
        elif v < ZERO:
            signs.append(-1)
    return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])


def isolate_largest_root(p_int_asc: Sequence[int], tol_pow2: int = 24) -> Tuple[Fraction, Fraction]:
    """Exact Sturm isolation of the largest real root of squarefree monic integer poly (ascending coeffs)."""
    p = [Fraction(c) for c in p_int_asc]
    g = poly_gcd(p, poly_deriv(p))
    assert len(g) == 1, "Polynomial must be squarefree"
    chain = sturm_chain(p)
    bound = Fraction(1 + max(abs(c) for c in p_int_asc))
    total_roots = sturm_sign_changes(chain, -bound) - sturm_sign_changes(chain, bound)
    assert total_roots == len(p_int_asc) - 1, f"Expected totally real poly: {total_roots} vs {len(p_int_asc)-1}"
    lo, hi = -bound, bound
    # Binary search for interval containing ONLY the largest root (sturm(lo) - sturm(hi) == 1 and sturm(hi) == 0)
    # First narrow lo so exactly 1 root lies in (lo, hi]
    hi_sc = sturm_sign_changes(chain, hi)
    assert hi_sc == 0
    for _ in range(40 + tol_pow2):
        mid = (lo + hi) * Fraction(1, 2)
        if poly_eval(p, mid) == ZERO:
            return mid, mid
        sc_mid = sturm_sign_changes(chain, mid)
        if sc_mid >= 1:
            lo = mid
        else:
            hi = mid
        if (hi - lo) * (1 << tol_pow2) <= ONE and sturm_sign_changes(chain, lo) == 1 and sturm_sign_changes(chain, hi) == 0:
            break
    assert sturm_sign_changes(chain, lo) == 1 and sturm_sign_changes(chain, hi) == 0
    assert poly_eval(p, lo) * poly_eval(p, hi) < ZERO
    return lo, hi


# =============================================================================
# 2. Pure F_q[y] Distinct-Degree Factorization (Dedekind Galois Certification)
# =============================================================================


def fq_trim(a: List[int], q: int) -> List[int]:
    out = [c % q for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def fq_mul(a: List[int], b: List[int], q: int) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                res[i + j] = (res[i + j] + ai * bj) % q
    return fq_trim(res, q)


def fq_divmod(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int]]:
    a = fq_trim(a, q)
    b = fq_trim(b, q)
    db = len(b) - 1
    assert not (db == 0 and b[0] == 0)
    if len(a) - 1 < db:
        return [0], a
    rem = list(a)
    quo = [0] * (len(a) - db)
    inv_lb = pow(b[-1], q - 2, q)
    for k in range(len(a) - 1, db - 1, -1):
        c = (rem[k] * inv_lb) % q
        quo[k - db] = c
        if c:
            for j in range(db + 1):
                rem[k - db + j] = (rem[k - db + j] - c * b[j]) % q
    return fq_trim(quo, q), fq_trim(rem, q)


def fq_gcd(a: List[int], b: List[int], q: int) -> List[int]:
    a = fq_trim(a, q)
    b = fq_trim(b, q)
    while not (len(b) == 1 and b[0] == 0):
        _, r = fq_divmod(a, b, q)
        a, b = b, r
    inv_lc = pow(a[-1], q - 2, q)
    return [(c * inv_lc) % q for c in a]


def fq_powmod(base: List[int], exp: int, modp: List[int], q: int) -> List[int]:
    res = [1]
    b = fq_divmod(base, modp, q)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = fq_divmod(fq_mul(res, b, q), modp, q)[1]
        b = fq_divmod(fq_mul(b, b, q), modp, q)[1]
        e >>= 1
    return res


def fq_ddf_pattern(p_int_asc: Sequence[int], q: int) -> List[int]:
    """Exact Distinct-Degree Factorization pattern of squarefree p(y) in F_q[y]."""
    f = fq_trim(list(p_int_asc), q)
    # Check squarefree in F_q[y]: gcd(f, f') == 1
    df = fq_trim([(i * f[i]) % q for i in range(1, len(f))], q)
    assert len(fq_gcd(f, df, q)) == 1, f"Not squarefree mod {q}"
    pattern: List[int] = []
    h = [0, 1]  # y
    d = 1
    while len(f) - 1 >= 2 * d:
        h = fq_powmod(h, q, f, q)
        # g = gcd(h - y, f)
        h_minus_y = list(h)
        if len(h_minus_y) < 2:
            h_minus_y += [0] * (2 - len(h_minus_y))
        h_minus_y[1] = (h_minus_y[1] - 1) % q
        g = fq_gcd(fq_trim(h_minus_y, q), f, q)
        dg = len(g) - 1
        if dg > 0:
            assert dg % d == 0
            count = dg // d
            pattern.extend([d] * count)
            f, rem = fq_divmod(f, g, q)
            assert rem == [0]
            h = fq_divmod(h, f, q)[1]
        d += 1
    if len(f) - 1 > 0:
        pattern.append(len(f) - 1)
    pattern.sort()
    return pattern


# =============================================================================
# 3. Ordered Number Field Q[y]/(f(y)) + Exact Pivoted LDL^T
# =============================================================================


class OrderedNF:
    def __init__(self, f_int_asc: Sequence[int]):
        self.f_int_asc = list(f_int_asc)
        self.f = [Fraction(c) for c in f_int_asc]
        self.deg = len(f_int_asc) - 1
        self.lo, self.hi = isolate_largest_root(f_int_asc, tol_pow2=28)
        self.chain = sturm_chain(self.f)

    def _refine_interval(self) -> None:
        mid = (self.lo + self.hi) * Fraction(1, 2)
        if poly_eval(self.f, mid) == ZERO:
            self.lo = self.hi = mid
            return
        if sturm_sign_changes(self.chain, mid) >= 1:
            self.lo = mid
        else:
            self.hi = mid

    def norm_el(self, a: Sequence[Fraction]) -> Tuple[Fraction, ...]:
        _, r = poly_divmod(a, self.f)
        out = list(r) + [ZERO] * (self.deg - len(r))
        return tuple(out[: self.deg])

    def from_int(self, n: int) -> Tuple[Fraction, ...]:
        return (Fraction(n),) + (ZERO,) * (self.deg - 1)

    def gen_y(self) -> Tuple[Fraction, ...]:
        return (ZERO, ONE) + (ZERO,) * (self.deg - 2)

    def add(self, a: Tuple[Fraction, ...], b: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        return tuple(a[i] + b[i] for i in range(self.deg))

    def sub(self, a: Tuple[Fraction, ...], b: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        return tuple(a[i] - b[i] for i in range(self.deg))

    def mul(self, a: Tuple[Fraction, ...], b: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        return self.norm_el(poly_mul(a, b))

    def inv(self, a: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        # Extended Euclidean algorithm in Q[y]
        r0, r1 = list(self.f), poly_trim(a)
        assert not (len(r1) == 1 and r1[0] == ZERO), "Division by zero in Q[y]/(f)"
        t0, t1 = [ZERO], [ONE]
        while not (len(r1) == 1 and r1[0] == ZERO):
            q, r2 = poly_divmod(r0, r1)
            t2 = poly_sub(t0, poly_mul(q, t1))
            r0, r1, t0, t1 = r1, r2, t1, t2
        assert len(r0) == 1 and r0[0] != ZERO
        scale = Fraction(r0[0].denominator, r0[0].numerator)
        return self.norm_el([c * scale for c in t0])

    def is_zero(self, a: Tuple[Fraction, ...]) -> bool:
        return all(c == ZERO for c in a)

    def sign(self, a: Tuple[Fraction, ...]) -> int:
        if self.is_zero(a):
            return 0
        p = poly_trim(a)
        if len(p) == 1:
            return 1 if p[0] > ZERO else -1
        # Exact interval evaluation with adaptive Sturm bisection (guaranteed termination for irreducible f)
        for _ in range(256):
            lo_i, hi_i = p[-1], p[-1]
            for c in reversed(p[:-1]):
                # [lo_i, hi_i] * [self.lo, self.hi] + c
                prods = [lo_i * self.lo, lo_i * self.hi, hi_i * self.lo, hi_i * self.hi]
                lo_i = min(prods) + c
                hi_i = max(prods) + c
            if lo_i > ZERO:
                return 1
            if hi_i < ZERO:
                return -1
            self._refine_interval()
        raise RuntimeError("Could not determine sign in Q[y]/(f)")


def certify_nf_ldlt(nf: OrderedNF, G_nf: List[List[Tuple[Fraction, ...]]], expected_rank: int) -> dict:
    """Exact pivoted LDL^T over Q[y]/(f(y)) with FULL N x N reconstruction check P G P^T == L D L^T."""
    n = len(G_nf)
    M = [row[:] for row in G_nf]
    perm = list(range(n))
    z = nf.from_int(0)
    one = nf.from_int(1)
    L = [[one if i == j else z for j in range(n)] for i in range(n)]
    D = [z] * n
    rank = 0

    for k in range(n):
        piv = -1
        for i in range(k, n):
            s = nf.sign(M[i][i])
            assert s >= 0, f"Negative diagonal pivot at step {k}, row {i}"
            if s > 0:
                piv = i
                break
        if piv == -1:
            for i in range(k, n):
                for j in range(k, n):
                    assert nf.is_zero(M[i][j]), f"Non-zero residual off-diagonal ({i},{j}) with zero diagonal"
            break
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            for row in M:
                row[k], row[piv] = row[piv], row[k]
            perm[k], perm[piv] = perm[piv], perm[k]
            for j in range(k):
                L[k][j], L[piv][j] = L[piv][j], L[k][j]
        dk = M[k][k]
        assert nf.sign(dk) > 0
        D[k] = dk
        inv_dk = nf.inv(dk)
        rank += 1
        for i in range(k + 1, n):
            lik = nf.mul(M[i][k], inv_dk)
            L[i][k] = lik
            if not nf.is_zero(lik):
                for j in range(i, n):
                    if not nf.is_zero(M[k][j]):
                        val = nf.sub(M[i][j], nf.mul(lik, M[k][j]))
                        M[i][j] = val
                        M[j][i] = val
            M[i][k] = z
            M[k][i] = z

    assert rank == expected_rank, f"Rank mismatch: {rank} != {expected_rank}"
    # FULL N x N entry-by-entry reconstruction P G P^T == L D L^T
    for i in range(n):
        pi = perm[i]
        for j in range(i, n):
            pj = perm[j]
            acc = z
            for k in range(rank):
                if not nf.is_zero(L[i][k]) and not nf.is_zero(L[j][k]):
                    acc = nf.add(acc, nf.mul(nf.mul(L[i][k], D[k]), L[j][k]))
            assert acc == G_nf[pi][pj], f"Reconstruction mismatch at ({i},{j})"
    return {"N": n, "rank": rank, "full_recon": True}


# =============================================================================
# 4. Frobenius Group Cayley Construction (Deterministic Coset Sign Tables)
# =============================================================================


FROBENIUS_SEEDS = {
    "F21_S3": {
        "p": 7, "r": 3, "gen": 2, "k": 6, "galois": "S_3 (non-abelian)",
        "Q_asc": [80, -28, -4, 1],
        "cosets": [
            [1, -1, 1, -1, -1, 1, -1],
            [1, -1, -1, 1, 1, 1, -1],
            [1, 1, 1, -1, -1, 1, -1],
        ],
        "one_d_eigs": [1, -2, -2],
    },
    "F20_S4": {
        "p": 5, "r": 4, "gen": 2, "k": 4, "galois": "S_4 (non-abelian)",
        "Q_asc": [160, 80, -40, -4, 1],
        "cosets": [
            [1, -1, 1, 1, -1],
            [1, -1, 1, -1, -1],
            [1, -1, 1, 1, -1],
            [1, -1, -1, -1, 1],
        ],
        "one_d_eigs": [4, 0, 0, 0],
    },
    "F55_S5_UNSOLVABLE": {
        "p": 11, "r": 5, "gen": 4, "k": 10, "galois": "S_5 (unsolvable)",
        "Q_asc": [-928, 2560, 224, -132, -6, 1],
        "cosets": [
            [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1],
            [1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1],
            [1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1],
            [1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1],
            [1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1],
        ],
        "one_d_eigs": [3, -2, -2, -2, -2],
    },
    "F42_S6_UNSOLVABLE": {
        "p": 7, "r": 6, "gen": 3, "k": 6, "galois": "S_6 (unsolvable)",
        "Q_asc": [-1024, 4864, 3680, 368, -112, -8, 1],
        "cosets": [
            [1, -1, -1, 1, 1, -1, -1],
            [-1, -1, 1, -1, 1, 1, 1],
            [1, 1, -1, 1, -1, 1, -1],
            [-1, 1, 1, -1, -1, 1, 1],
            [1, 1, 1, 1, -1, -1, -1],
            [-1, 1, -1, 1, 1, 1, -1],
        ],
        "one_d_eigs": [4, -2, -2, -2, -2, -2],
    },
}


def build_frobenius_matrix(p: int, r: int, gen: int, cosets: Sequence[Sequence[int]]) -> List[List[int]]:
    elems = [(a, b) for b in range(r) for a in range(p)]
    n = p * r
    A = [[0] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(elems):
        ib = (-b1) % r
        g_ib = pow(gen, ib, p)
        ia = (-g_ib * a1) % p
        for j, (a2, b2) in enumerate(elems):
            a = (ia + g_ib * a2) % p
            b = (ib + b2) % r
            A[i][j] = cosets[b][a]
    return A


def mat_mul_int(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_poly_eval_int(A: Sequence[Sequence[int]], coeffs_asc: Sequence[int]) -> List[List[int]]:
    n = len(A)
    res = [[coeffs_asc[0] if i == j else 0 for j in range(n)] for i in range(n)]
    Ap = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in coeffs_asc[1:]:
        Ap = mat_mul_int(Ap, A)
        if c != 0:
            for i in range(n):
                for j in range(n):
                    res[i][j] += c * Ap[i][j]
    return res


def poly_mul_int(a: Sequence[int], b: Sequence[int]) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def power_sums_from_asc(q_asc: Sequence[int], max_k: int = 5) -> List[int]:
    m = len(q_asc) - 1
    assert q_asc[-1] == 1
    # e_j = (-1)^j * coeff of y^{m-j}
    e = [0] + [((-1) ** j) * q_asc[m - j] for j in range(1, m + 1)]
    ps = [m]
    for k in range(1, max_k + 1):
        val = 0
        for j in range(1, min(k - 1, m) + 1):
            val += ((-1) ** (j - 1)) * e[j] * ps[k - j]
        if k <= m:
            val += ((-1) ** (k - 1)) * k * e[k]
        ps.append(val)
    return ps


def verify_trace_congruences_on_matrix(A: Sequence[Sequence[int]]) -> dict:
    """Verify exact Seidel k=3,4,5 trace congruence tower on symmetric +-1 matrix A (diag +1)."""
    n = len(A)
    for i in range(n):
        assert A[i][i] == 1
        for j in range(n):
            assert A[i][j] in (-1, 1) and A[i][j] == A[j][i]
    M = [[(1 - A[i][j]) // 2 for j in range(n)] for i in range(n)]
    edges = sum(M[i][j] for i in range(n) for j in range(i + 1, n))
    degs = [sum(row) for row in M]
    sum_d2 = sum(d * d for d in degs)
    M2 = mat_mul_int(M, M)
    M3_tr = sum(M2[i][k] * M[k][i] for i in range(n) for k in range(n))
    assert M3_tr % 6 == 0
    triangles = M3_tr // 6

    A2 = mat_mul_int(A, A)
    A3 = mat_mul_int(A2, A)
    tr3 = sum(A3[i][i] for i in range(n))
    tr4 = sum(A2[i][k] * A2[k][i] for i in range(n) for k in range(n))
    tr5 = sum(A2[i][k] * A3[k][i] for i in range(n) for k in range(n))

    # Exact graph-invariant identity for Tr(A^3)
    assert tr3 == n**3 - 12 * n * edges + 12 * sum_d2 - 48 * triangles
    d3, d4, d5 = tr3 - n**3, tr4 - n**4, tr5 - n**5
    assert d3 % 12 == 0 and d4 % 16 == 0 and d5 % 20 == 0
    if n % 2 == 0:
        assert d3 % 24 == 0 and d4 % 64 == 0 and d5 % 160 == 0
    else:
        p3 = (d3 // 12) % 2
        p4 = (d4 // 16) % 2
        p5 = (d5 // 20) % 2
        assert p3 == (edges % 2) and p4 == (edges % 2) and p5 == (edges % 2)
    return {"N": n, "E": edges, "tr3": tr3, "tr4": tr4, "tr5": tr5}


def main() -> int:
    assertions = 0
    script_path = Path(__file__).resolve()
    audit = ast_self_audit(script_path)
    assertions += 3

    # -------------------------------------------------------------------------
    # PART A: Certify Non-Abelian & Unsolvable Frobenius Seeds (S_3, S_4, S_5, S_6)
    # -------------------------------------------------------------------------
    frob_certs = {}
    frob_matrices = {}
    for name, spec in FROBENIUS_SEEDS.items():
        p, r, gen, k = spec["p"], spec["r"], spec["gen"], spec["k"]
        n = p * r
        cosets = spec["cosets"]
        # 1. Verify balanced cosets |S_b| == 1
        for b in range(r):
            assert abs(sum(cosets[b])) == 1
            assertions += 1
        # 2. Build n x n symmetric +-1 Cayley matrix and check symmetry + diag +1
        A = build_frobenius_matrix(p, r, gen, cosets)
        frob_matrices[name] = A
        for i in range(n):
            assert A[i][i] == 1
            for j in range(i + 1, n):
                assert A[i][j] in (-1, 1) and A[i][j] == A[j][i]
        assertions += n

        # 3. Verify exact Z^{n x n} minimal annihilator (prod_{distinct 1D} (y - lam)) * Q(y) == 0
        Q_asc = spec["Q_asc"]
        distinct_1d = sorted(set(spec["one_d_eigs"]))
        ann = list(Q_asc)
        for lam in distinct_1d:
            ann = poly_mul_int(ann, [-lam, 1])
        ann_mat = mat_poly_eval_int(A, ann)
        assert all(ann_mat[i][j] == 0 for i in range(n) for j in range(n))
        assertions += 1

        # 4. Verify exact Parseval-Frobenius T_2 and exact traces Tr(A^1)..Tr(A^4) match spec!
        T = power_sums_from_asc(Q_asc, max_k=5)
        expected_T2 = (p - 1) * (p * p - 1) if r == p - 1 else ((p - 1) * (p * p - 1)) // 4
        assert T[2] == expected_T2
        assert (k + 1) * T[2] * p == (p + 1) * n * n
        assert (k + 1) * T[2] > (n + 1) * (n + 1)  # all-t >= 1 sharpness at t = 1!
        assertions += 3
        A2 = mat_mul_int(A, A)
        A3 = mat_mul_int(A2, A)
        tr1 = sum(A[i][i] for i in range(n))
        tr2 = sum(A2[i][i] for i in range(n))
        tr3 = sum(A3[i][i] for i in range(n))
        tr4 = sum(A2[i][j] * A2[j][i] for i in range(n) for j in range(n))
        one_d = spec["one_d_eigs"]
        assert tr1 == sum(one_d) + k * T[1]
        assert tr2 == sum(x * x for x in one_d) + k * T[2]
        assert tr3 == sum(x**3 for x in one_d) + k * T[3]
        assert tr4 == sum(x**4 for x in one_d) + k * T[4]
        assertions += 4

        # 5. Pure-Z / F_q[y] Galois Group Certificate (Dedekind Frobenius-cycle criterion)
        galois_cert = {}
        if name == "F21_S3":
            # Irreducible mod 3 ([3]) + non-square discriminant
            pat3 = fq_ddf_pattern(Q_asc, 3)
            assert pat3 == [3]
            a_, b_, c_, d_ = 1, -4, -28, 80
            disc = 18 * a_ * b_ * c_ * d_ - 4 * b_**3 * d_ + b_**2 * c_**2 - 4 * a_ * c_**3 - 27 * a_**2 * d_**2
            assert disc > 0 and math.isqrt(disc) ** 2 != disc
            galois_cert = {"irred_mod_3": pat3, "discriminant": disc, "is_square": False, "galois_group": "S_3"}
            assertions += 2
        elif name == "F20_S4":
            irred_q4 = None
            for qc in [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
                try:
                    if fq_ddf_pattern(Q_asc, qc) == [4]:
                        irred_q4 = qc
                        break
                except AssertionError:
                    continue
            assert irred_q4 is not None
            rc_asc = [-34560, -960, 40, 1]
            rc_irred_q = None
            for qc in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
                try:
                    if fq_ddf_pattern(rc_asc, qc) == [3]:
                        rc_irred_q = qc
                        break
                except AssertionError:
                    continue
            assert rc_irred_q is not None
            disc4 = (
                18 * 1 * 40 * (-960) * (-34560)
                - 4 * (40**3) * (-34560)
                + (40**2) * ((-960) ** 2)
                - 4 * ((-960) ** 3)
                - 27 * ((-34560) ** 2)
            )
            assert disc4 == 5500108800 and math.isqrt(disc4) ** 2 != disc4
            galois_cert = {
                "irred_mod_prime": irred_q4,
                "resolvent_cubic_asc": rc_asc,
                "resolvent_irred_mod_prime": rc_irred_q,
                "discriminant": disc4,
                "is_square": False,
                "galois_group": "S_4",
            }
            assertions += 3
        elif name == "F55_S5_UNSOLVABLE":
            # Mod 5 -> [5] (irreducible over Q + 5-cycle); Mod 7 -> [2, 3] (cubing gives transposition!) => S_5 UNSOLVABLE!
            pat5 = fq_ddf_pattern(Q_asc, 5)
            pat7 = fq_ddf_pattern(Q_asc, 7)
            assert pat5 == [5] and pat7 == [2, 3]
            galois_cert = {"mod_5_pattern": pat5, "mod_7_pattern": pat7, "galois_group": "S_5 (unsolvable)"}
            assertions += 2
        elif name == "F42_S6_UNSOLVABLE":
            pat11 = fq_ddf_pattern(Q_asc, 11)
            pat29 = fq_ddf_pattern(Q_asc, 29)
            pat37 = fq_ddf_pattern(Q_asc, 37)
            assert pat11 == [6] and pat29 == [1, 2, 3] and pat37 == [1, 5]
            galois_cert = {
                "mod_11_pattern": pat11,
                "mod_29_pattern": pat29,
                "mod_37_pattern": pat37,
                "galois_group": "S_6 (unsolvable)",
            }
            assertions += 3

        # 6. Full N x N zero-float Q[y]/(Q(y)) pivoted LDL^T reconstruction of G = mu I_n - A
        nf = OrderedNF(Q_asc)
        mu_el = nf.gen_y()
        # Verify mu > max(one_d_eigs) strictly inside Q[y]/(Q(y))
        max_1d = max(one_d)
        assert nf.sign(nf.sub(mu_el, nf.from_int(max_1d))) > 0
        assertions += 1

        G_nf = [
            [nf.sub(mu_el, nf.from_int(1)) if i == j else nf.from_int(-A[i][j]) for j in range(n)]
            for i in range(n)
        ]
        ldlt = certify_nf_ldlt(nf, G_nf, expected_rank=n - k)
        assertions += 1

        frob_certs[name] = {
            "p": p,
            "r": r,
            "N": n,
            "rank_d": n - k,
            "multiplicity_k": k,
            "degree": len(Q_asc) - 1,
            "Q_asc": Q_asc,
            "T1_T2_T3_T4": T[1:5],
            "mu_interval": [str(nf.lo), str(nf.hi)],
            "annihilator_exact_Zn": True,
            "galois_cert": galois_cert,
            "ldlt_cert": ldlt,
        }

    # -------------------------------------------------------------------------
    # PART B: Non-Abelian S_3 Rank-1 Schur Border Lift (F_21, t=2, u=2, N=44, d=38)
    # -------------------------------------------------------------------------
    A21 = frob_matrices["F21_S3"]
    nf21 = OrderedNF(FROBENIUS_SEEDS["F21_S3"]["Q_asc"])
    y21 = nf21.gen_y()
    t = 2
    u = 2
    nt = 21 * t  # 42
    N_b = nt + u  # 44
    # w_2 = (+1, -1), z = 1_21 \otimes w_2
    z_vec = [1 if (i % 2 == 0) else -1 for i in range(nt)]
    two_y = nf21.mul(nf21.from_int(2), y21)
    two_y_m1 = nf21.sub(two_y, nf21.from_int(1))
    G_b = [[nf21.from_int(0)] * N_b for _ in range(N_b)]
    for i in range(nt):
        bi = i // 2
        for j in range(nt):
            bj = j // 2
            if i == j:
                G_b[i][j] = two_y_m1
            else:
                G_b[i][j] = nf21.from_int(-A21[bi][bj])
    for i in range(nt):
        for j in range(u):
            val = nf21.from_int(z_vec[i])
            G_b[i][nt + j] = val
            G_b[nt + j][i] = val
    for i in range(u):
        for j in range(u):
            G_b[nt + i][nt + j] = two_y_m1 if i == j else nf21.from_int(1)
    f21_schur_cert = certify_nf_ldlt(nf21, G_b, expected_rank=nt - 6 + u)  # 38
    assertions += 1

    # -------------------------------------------------------------------------
    # PART C: Converse Check — Z_p-Constant Coset Rule on F_21 Collapses to Abelian
    # -------------------------------------------------------------------------
    # If chi(a, b) depends only on b (for a != 0), e.g. chi(0,0)=1, chi(a!=0,0)=-1, chi(a,1)=chi(a,2)=+1:
    # Actually constant on every coset b: chi(a, 0)=+1, chi(a, 1)=-1, chi(a, 2)=-1 => A_const = (2 I_3 - J_3) \otimes J_7!
    # Check it is annihilated by (y - 7)(y - 14) y (purely RATIONAL spectrum {14, 7, 0}, degree 1)!
    const_cosets = [[1] * 7, [-1] * 7, [-1] * 7]
    A_const = build_frobenius_matrix(7, 3, 2, const_cosets)
    # Minimal poly: y(y+7)(y-14) = y^3 - 7 y^2 - 98 y? Check A_const = (2 I_3 - J_3) \otimes J_7:
    # Eigenvalues of 2 I_3 - J_3 are -1 (mult 1) and +2 (mult 2); of J_7 are 7 (mult 1) and 0 (mult 6).
    # So eigenvalues of A_const are {-7, 14, 0}, annihilated by y(y+7)(y-14) = [0, -98, -7, 1]!
    ann_const = mat_poly_eval_int(A_const, [0, -98, -7, 1])
    assert all(ann_const[i][j] == 0 for i in range(21) for j in range(21))
    assertions += 1

    # -------------------------------------------------------------------------
    # PART D: Universal Seidel Higher-Trace Congruence Tower (k=3,4,5) & k=9 Counterexample
    # -------------------------------------------------------------------------
    trace_checks = []
    for name, A in frob_matrices.items():
        trace_checks.append({"label": name, **verify_trace_congruences_on_matrix(A)})
        assertions += 6
    # Deterministic family of 16 additional even & odd symmetric +-1 matrices (N=4..15)
    for n in range(4, 16):
        A_det = [[1 if i == j else (1 if ((i * i + j * j + i * j) % 3 == 0) else -1) for j in range(n)] for i in range(n)]
        trace_checks.append({"label": f"det_quad_{n}", **verify_trace_congruences_on_matrix(A_det)})
        assertions += 6
    # Explicit sharp k=9 breakdown counterexample (N=5 triangle K_3 + 2 isolated vertices, |E|=3, T=1)
    A_k9 = [[1] * 5 for _ in range(5)]
    for i_, j_ in [(0, 1), (1, 2), (2, 0)]:
        A_k9[i_][j_] = A_k9[j_][i_] = -1
    verify_trace_congruences_on_matrix(A_k9)
    Ap9 = [row[:] for row in A_k9]
    for _ in range(8):
        Ap9 = mat_mul_int(Ap9, A_k9)
    tr9 = sum(Ap9[i][i] for i in range(5))
    diff9 = tr9 - 5**9
    assert tr9 == 55049 and diff9 == -1898076 and diff9 % 12 == 0 and diff9 % 36 == 24
    assertions += 2

    # Deterministic empirical gcd audit for k = 3..10 (backing Figure 1(b) & Open Problem 3)
    emp_even_gcd = {k: 0 for k in range(3, 11)}
    emp_odd_gcd = {k: 0 for k in range(3, 11)}
    for n_t in [4, 5, 6, 7, 8, 9]:
        for s_t in range(1, 20):
            At = [[1 if i == j else (1 if (((i * 7 + j * 13 + i * j * s_t + s_t * s_t) % 11) < 5) else -1) for j in range(n_t)] for i in range(n_t)]
            for i in range(n_t):
                for j in range(i + 1, n_t):
                    At[j][i] = At[i][j]
            Ak = [row[:] for row in At]
            for k_ord in range(2, 11):
                Ak = mat_mul_int(Ak, At)
                if k_ord >= 3:
                    df = abs(sum(Ak[i][i] for i in range(n_t)) - n_t**k_ord)
                    if n_t % 2 == 0:
                        emp_even_gcd[k_ord] = math.gcd(emp_even_gcd[k_ord], df)
                    else:
                        emp_odd_gcd[k_ord] = math.gcd(emp_odd_gcd[k_ord], df)
    assert emp_odd_gcd == {3: 12, 4: 16, 5: 20, 6: 24, 7: 28, 8: 32, 9: 12, 10: 40}
    assert emp_even_gcd == {3: 24, 4: 64, 5: 160, 6: 192, 7: 896, 8: 1024, 9: 1536, 10: 5120}
    assertions += 2

    # -------------------------------------------------------------------------
    # PART E: Exact Q[y]/(f(y)) Cubic-Lattice Separations Beyond BOTH F_mu > 0 AND E_mu > 0
    # -------------------------------------------------------------------------
    # 1) D_7 at d = 11, N_0 = 15 (ell = 4, m = 3, r = 3, T = [3, 4, 24, 88])
    nf_d7 = OrderedNF([8, -4, -4, 1])
    y_d7 = nf_d7.gen_y()
    N0, d0, ell0 = 15, 11, 4
    S1, S2 = N0 - ell0 * 4, N0 * N0 - ell0 * 24  # -1, 129
    e1, e2 = S1, (S1 * S1 - S2) // 2  # -1, -64
    assert 3 * S2 - S1 * S1 == 386 > 0  # Master CS F_mu > 0 passes!
    # Check E_mu > 0 strictly in Q[y]/(Q_7)
    y_d7_sq = nf_d7.mul(y_d7, y_d7)
    E_d7 = nf_d7.add(
        nf_d7.sub(nf_d7.mul(nf_d7.from_int(6), y_d7_sq), nf_d7.mul(nf_d7.from_int(4 * S1), y_d7)),
        nf_d7.from_int(S1 * S1 - S2),
    )
    assert nf_d7.sign(E_d7) > 0  # Galois-Rayleigh E_mu > 0 ALSO passes!
    # Check cubic discriminant disc(e3) = -27 e3^2 + B e3 + C:
    B_d7 = 18 * e1 * e2 - 4 * e1**3  # 1156
    C_d7 = e1**2 * e2**2 - 4 * e2**3  # 1052672
    assert -27 * (-178) ** 2 + B_d7 * (-178) + C_d7 < 0  # e3 <= -178 fails disc >= 0!
    assert -27 * (-177) ** 2 + B_d7 * (-177) + C_d7 > 0  # e3 = -177 passes disc >= 0!
    # Check cubic upper bound f(mu) = mu^3 - e1 mu^2 + e2 mu < -176 strictly in Q[y]/(Q_7):
    f_mu_d7 = nf_d7.add(
        nf_d7.sub(nf_d7.mul(y_d7_sq, y_d7), nf_d7.mul(nf_d7.from_int(e1), y_d7_sq)),
        nf_d7.mul(nf_d7.from_int(e2), y_d7),
    )
    assert nf_d7.sign(nf_d7.sub(f_mu_d7, nf_d7.from_int(-176))) < 0  # forces e3 <= -177!
    # Unique integer survivor e3 = -177 gives Tr(A^3) = 4*88 + ((-1)^3 - 3*(-1)*(-64) + 3*(-177)) = -372 === 0 (mod 12) != 3 === 15^3 (mod 12)!
    tr3_d7_cand = ell0 * 88 + (e1**3 - 3 * e1 * e2 + 3 * (-177))
    assert tr3_d7_cand == -372 and (tr3_d7_cand - N0**3) % 12 != 0
    assertions += 6

    # 2) Non-abelian F_21 (S_3) at d = 25, N_0 = 36 (ell = 11, m = 3, r = 3, T = [3, 4, 72, 160])
    N1, d1, ell1 = 36, 25, 11
    S1_f, S2_f = N1 - ell1 * 4, N1 * N1 - ell1 * 72  # -8, 504
    e1_f, e2_f = S1_f, (S1_f * S1_f - S2_f) // 2  # -8, -220
    assert 3 * S2_f - S1_f * S1_f == 1448 > 0  # Master CS F_mu > 0 passes!
    y21_sq = nf21.mul(y21, y21)
    E_f21 = nf21.add(
        nf21.sub(nf21.mul(nf21.from_int(6), y21_sq), nf21.mul(nf21.from_int(4 * S1_f), y21)),
        nf21.from_int(S1_f * S1_f - S2_f),
    )
    assert nf21.sign(E_f21) > 0  # Galois-Rayleigh E_mu > 0 ALSO passes!
    B_f = 18 * e1_f * e2_f - 4 * e1_f**3
    C_f = e1_f**2 * e2_f**2 - 4 * e2_f**3
    assert -27 * (-819) ** 2 + B_f * (-819) + C_f < 0  # forces e3 >= -818!
    f_mu_21 = nf21.add(
        nf21.sub(nf21.mul(y21_sq, y21), nf21.mul(nf21.from_int(e1_f), y21_sq)),
        nf21.mul(nf21.from_int(e2_f), y21),
    )
    assert nf21.sign(nf21.sub(f_mu_21, nf21.from_int(-818))) < 0  # forces e3 <= -819 -> EMPTY INTEGER INTERVAL!
    assertions += 5

    report = {
        "ast_audit": audit,
        "frobenius_nonabelian_certs": frob_certs,
        "f21_s3_schur_border_t2_u2_cert": f21_schur_cert,
        "converse_abelian_collapse_F21_verified": True,
        "seidel_trace_tower_k345_matrices_verified": len(trace_checks),
        "seidel_empirical_gcd_k3_to_k10": {"odd_N": emp_odd_gcd, "even_N": emp_even_gcd},
        "k9_breakdown_counterexample": {"N": 5, "tr9": tr9, "diff9_mod_12": diff9 % 12, "diff9_mod_36": diff9 % 36},
        "beyond_rayleigh_cubic_lattice_certs": {
            "D7_d11_N15": {
                "F_mu": 386,
                "E_mu_positive": True,
                "unique_integer_e3": -177,
                "tr3_cand": tr3_d7_cand,
                "N0_cubed_mod_12": (N0**3) % 12,
                "tr3_cand_mod_12": tr3_d7_cand % 12,
                "certified_cap": 14,
            },
            "F21_S3_d25_N36": {
                "F_mu": 1448,
                "E_mu_positive": True,
                "disc_forces_e3_ge": -818,
                "mu_bound_forces_e3_le": -819,
                "empty_integer_interval": True,
                "certified_cap": 35,
            },
        },
        "total_exact_assertions": assertions,
        "status": "ALL_PASS_ZERO_FLOAT",
    }

    out_dir = script_path.parent.parent.joinpath("data")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir.joinpath("verification_report.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"STATUS: {report['status']}")
    print(f"AST: float_literals={audit['float_literals']}, float_calls={audit['float_calls']}, ast_div_nodes={audit['ast_div_nodes']}")
    print(f"Total exact assertions: {assertions}")
    print(f"Frobenius full LDL^T certs: {list(frob_certs.keys())} + F21_S3_t2_u2_Schur (N=44, d=38)")
    print(f"Saved: {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
