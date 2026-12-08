"""Adversarial pytest suite for Mission #4 (Non-Abelian Frobenius & Seidel Higher-Trace Tower)."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))
import verify_nonabelian_seidel as v


def test_ast_zero_float_zero_div():
    audit = v.ast_self_audit(ROOT.joinpath("scripts", "verify_nonabelian_seidel.py"))
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["ast_div_nodes"] == 0


def test_unsolvable_s5_and_s6_dedekind_certificates():
    q55 = v.FROBENIUS_SEEDS["F55_S5_UNSOLVABLE"]["Q_asc"]
    assert v.fq_ddf_pattern(q55, 5) == [5]
    assert v.fq_ddf_pattern(q55, 7) == [2, 3]
    q42 = v.FROBENIUS_SEEDS["F42_S6_UNSOLVABLE"]["Q_asc"]
    assert v.fq_ddf_pattern(q42, 11) == [6]
    assert v.fq_ddf_pattern(q42, 29) == [1, 2, 3]
    assert v.fq_ddf_pattern(q42, 37) == [1, 5]


def test_zp_constant_coset_rule_collapses_to_rational_abelian():
    const_cosets = [[1] * 7, [-1] * 7, [-1] * 7]
    A_const = v.build_frobenius_matrix(7, 3, 2, const_cosets)
    ann = v.mat_poly_eval_int(A_const, [0, -98, -7, 1])
    assert all(ann[i][j] == 0 for i in range(21) for j in range(21))


def test_k9_trace_congruence_sharp_breakdown():
    A_k9 = [[1] * 5 for _ in range(5)]
    for i_, j_ in [(0, 1), (1, 2), (2, 0)]:
        A_k9[i_][j_] = A_k9[j_][i_] = -1
    v.verify_trace_congruences_on_matrix(A_k9)
    Ap = [row[:] for row in A_k9]
    for _ in range(8):
        Ap = v.mat_mul_int(Ap, A_k9)
    diff9 = sum(Ap[i][i] for i in range(5)) - 5**9
    assert diff9 == -1898076
    assert diff9 % 12 == 0
    assert diff9 % 36 == 24


def test_d7_d11_singleton_killed_by_mod12_beyond_rayleigh():
    nf = v.OrderedNF([8, -4, -4, 1])
    y = nf.gen_y()
    ysq = nf.mul(y, y)
    # N0=15, d=11, ell=4, r=3, S1=-1, S2=129, e1=-1, e2=-64
    assert 3 * 129 - 1 == 386 > 0
    E = nf.add(nf.sub(nf.mul(nf.from_int(6), ysq), nf.mul(nf.from_int(-4), y)), nf.from_int(1 - 129))
    assert nf.sign(E) > 0
    f_mu = nf.add(nf.sub(nf.mul(ysq, y), nf.mul(nf.from_int(-1), ysq)), nf.mul(nf.from_int(-64), y))
    assert nf.sign(nf.sub(f_mu, nf.from_int(-176))) < 0
    assert (4 * 88 + (-1 - 192 - 531) - 15**3) % 12 != 0


def test_f21_s3_d25_empty_cubic_interval_beyond_rayleigh():
    nf = v.OrderedNF([80, -28, -4, 1])
    y = nf.gen_y()
    ysq = nf.mul(y, y)
    # N0=36, d=25, ell=11, r=3, S1=-8, S2=504, e1=-8, e2=-220
    assert 3 * 504 - 64 == 1448 > 0
    E = nf.add(nf.sub(nf.mul(nf.from_int(6), ysq), nf.mul(nf.from_int(-32), y)), nf.from_int(64 - 504))
    assert nf.sign(E) > 0
    f_mu = nf.add(nf.sub(nf.mul(ysq, y), nf.mul(nf.from_int(-8), ysq)), nf.mul(nf.from_int(-220), y))
    assert nf.sign(nf.sub(f_mu, nf.from_int(-818))) < 0
    B = 18 * (-8) * (-220) - 4 * ((-8) ** 3)
    C = ((-8) ** 2) * ((-220) ** 2) - 4 * ((-220) ** 3)
    assert -27 * ((-819) ** 2) + B * (-819) + C < 0
