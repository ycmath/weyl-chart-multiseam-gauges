#!/usr/bin/env python3
"""Deterministic stdlib-only exact verification: Fixed Two-Seam Charts, Bruhat Strata & Queries."""

from __future__ import annotations

import itertools
import random

from multiseam_common import (
    alt_mats,
    dense_weyl_chart,
    gen_Gt,
    hadamard_S_mat,
    low_weight_masks,
    matmul_f2,
    matmul_int,
    moebius_from_ball,
    eval_anf,
    phase_gate_mat,
    pm1,
    poppar,
    rank_f2,
    rm_dim,
    symp_H,
    symp_U,
)


def prop_chart_eval(
    q: int,
    S1: set[int],
    S2: set[int],
    a1: int,
    P1: dict[int, int],
    a2: int,
    P2: dict[int, int],
    a3: int,
    P3: dict[int, int],
    u: int,
    x: int,
) -> int:
    """Exact two-seam Weyl chart formula (reducing U3 via right-action)."""
    ext_sign = pm1(eval_anf(P3, x) ^ poppar(u & a3))
    xp = x ^ a3
    I_wires = sorted(S1 & S2)
    A_wires = sorted(S1 - S2)
    B_wires = sorted(S2 - S1)
    Z_wires = sorted(set(range(q)) - (S1 | S2))

    def pack(bits: int, wires: list[int]) -> int:
        out = 0
        for idx, w in enumerate(wires):
            if (bits >> idx) & 1:
                out |= 1 << w
        return out

    def mask_of(wires: list[int]) -> int:
        m = 0
        for w in wires:
            m |= 1 << w
        return m

    mI, mA, mB, mZ = mask_of(I_wires), mask_of(A_wires), mask_of(B_wires), mask_of(Z_wires)
    uI, uA, uB, uZ = u & mI, u & mA, u & mB, u & mZ
    xI, xA, xB, xZ = xp & mI, xp & mA, xp & mB, xp & mZ
    a2I, a2A, a2B, a2Z = a2 & mI, a2 & mA, a2 & mB, a2 & mZ

    chi0 = (
        poppar(u & a1)
        ^ poppar(uB & a2B)
        ^ poppar(uZ & a2Z)
        ^ poppar(uI & xI)
        ^ poppar(uA & xA)
        ^ poppar(uB & xB)
    )
    tot = 0
    for yI_idx in range(1 << len(I_wires)):
        yI = pack(yI_idx, I_wires)
        for zI_idx in range(1 << len(I_wires)):
            zI = pack(zI_idx, I_wires)
            for yB_idx in range(1 << len(B_wires)):
                yB = pack(yB_idx, B_wires)
                for zA_idx in range(1 << len(A_wires)):
                    zA = pack(zA_idx, A_wires)
                    in2 = yI | xA | yB | xZ
                    in1 = zI | zA | (yB ^ a2B) | (xZ ^ a2Z)
                    e = (
                        eval_anf(P2, in2)
                        ^ eval_anf(P1, in1)
                        ^ poppar(yI & (xI ^ zI))
                        ^ poppar(zI & (uI ^ a2I))
                        ^ poppar(yB & (xB ^ uB))
                        ^ poppar(zA & (xA ^ a2A ^ uA))
                    )
                    tot += pm1(chi0 ^ e)
    return ext_sign * tot


def prop_closed_u1_id(
    q: int,
    S1: set[int],
    S2: set[int],
    a2: int,
    P2: dict[int, int],
    u: int,
    x: int,
) -> int:
    """Closed-form two-seam Weyl chart for U1 = I, U3 = I."""
    I_wires = sorted(S1 & S2)
    A_wires = sorted(S1 - S2)
    B_wires = sorted(S2 - S1)
    Z_wires = sorted(set(range(q)) - (S1 | S2))

    def mask_of(wires: list[int]) -> int:
        m = 0
        for w in wires:
            m |= 1 << w
        return m

    mI, mA, mB, mZ = mask_of(I_wires), mask_of(A_wires), mask_of(B_wires), mask_of(Z_wires)
    if (u & mA) ^ (x & mA) != (a2 & mA):
        return 0
    pref = (
        poppar((a2 & mI) & (x & mI))
        ^ poppar((a2 & mB) & (u & mB))
        ^ poppar((a2 & mZ) & (u & mZ))
        ^ poppar((u & mA) & (x & mA))
        ^ poppar((u & mB) & (x & mB))
    )
    yI = (u & mI) ^ (a2 & mI)
    xA = x & mA
    xZ = x & mZ
    ub_xb = (u & mB) ^ (x & mB)
    s = 0
    for yB_idx in range(1 << len(B_wires)):
        yB = 0
        for idx, w in enumerate(B_wires):
            if (yB_idx >> idx) & 1:
                yB |= 1 << w
        s += pm1(eval_anf(P2, yI | xA | yB | xZ) ^ poppar(ub_xb & yB))
    return (1 << (len(I_wires) + len(A_wires))) * pm1(pref) * s


def main() -> None:
    rng = random.Random(2026120902)
    checked_entries = 0
    for q in (3, 4):
        masks3 = low_weight_masks(q, 3)
        H_configs = [({0}, {0}), ({0}, {1}), ({0, 1}, {1, 2}), (set(), {0, 1}), ({0, 1, 2}, {0})]
        for S1, S2 in H_configs:
            a1, a2, a3 = rng.randrange(1 << q), rng.randrange(1 << q), rng.randrange(1 << q)
            P1 = {m: 1 for m in masks3 if rng.randrange(2)}
            P2 = {m: 1 for m in masks3 if rng.randrange(2)}
            P3 = {m: 1 for m in masks3 if rng.randrange(2)}
            W = matmul_int(
                phase_gate_mat(a1, P1, q),
                matmul_int(
                    hadamard_S_mat(S1, q),
                    matmul_int(
                        phase_gate_mat(a2, P2, q),
                        matmul_int(hadamard_S_mat(S2, q), phase_gate_mat(a3, P3, q)),
                    ),
                ),
            )
            K_dense = dense_weyl_chart(W, q)
            for u in range(1 << q):
                for x in range(1 << q):
                    assert K_dense[u][x] == prop_chart_eval(q, S1, S2, a1, P1, a2, P2, a3, P3, u, x)
                    checked_entries += 1
            W0 = matmul_int(hadamard_S_mat(S1, q), matmul_int(phase_gate_mat(a2, P2, q), hadamard_S_mat(S2, q)))
            K0 = dense_weyl_chart(W0, q)
            for u in range(1 << q):
                for x in range(1 << q):
                    assert K0[u][x] == prop_closed_u1_id(q, S1, S2, a2, P2, u, x)
                    checked_entries += 1

    for q in (2, 3, 4):
        def gl_size(n: int) -> int:
            p = 1
            for j in range(n):
                p *= (1 << n) - (1 << j)
            return p

        def qbinom2(n: int, r: int) -> int:
            num, den = 1, 1
            for j in range(r):
                num *= (1 << (n - j)) - 1
                den *= (1 << (j + 1)) - 1
            return num // den

        o_plus_size = 2 * (1 << (q * (q - 1))) * ((1 << q) - 1)
        for k in range(1, q):
            o_plus_size *= (1 << (2 * k)) - 1
        sum_bruhat = sum(
            qbinom2(q, r) * gl_size(q) * (1 << (q * (q - 1) // 2 + r * (r - 1) // 2))
            for r in range(q + 1)
        )
        assert sum_bruhat == o_plus_size
        if q == 3:
            assert o_plus_size == 40320

    q = 3
    alts3 = alt_mats(q)
    # [U2] Exact joint Bruhat-rank / support-codimension law across all 548 (q, S1, S2, M2) cases for q=1..3
    alt_rank_counts: dict[int, dict[int, int]] = {}
    for r_sz in range(4):
        hist_r: dict[int, int] = {}
        for Mr in alt_mats(r_sz):
            d_r = rank_f2(Mr)
            hist_r[d_r] = hist_r.get(d_r, 0) + 1
        alt_rank_counts[r_sz] = hist_r
    joint_cases = 0
    for q_j in (1, 2, 3):
        alts_j = alt_mats(q_j)
        subsets_j = [set(c) for k_s in range(q_j + 1) for c in itertools.combinations(range(q_j), k_s)]
        for S1_j in subsets_j:
            H1_j = symp_H(S1_j, q_j)
            for S2_j in subsets_j:
                H2_j = symp_H(S2_j, q_j)
                for M2_j in alts_j:
                    G0_j = matmul_f2(H1_j, matmul_f2(symp_U(M2_j, q_j), H2_j))
                    B0_j = [row[q_j:] for row in G0_j[:q_j]]
                    E0_j = [row[q_j:] for row in G0_j[q_j:]]
                    r_j = rank_f2(B0_j)
                    k_hist_j: dict[int, int] = {}
                    for M1_j in alts_j:
                        dW_j = matmul_f2(M1_j, B0_j)
                        dW_j = [[dW_j[i][c] ^ E0_j[i][c] for c in range(q_j)] for i in range(q_j)]
                        k_j = q_j - rank_f2(dW_j)
                        k_hist_j[k_j] = k_hist_j.get(k_j, 0) + 1
                    mult_j = 1 << (q_j * (q_j - 1) // 2 - r_j * (r_j - 1) // 2)
                    exp_hist_j = {r_j - d_r: mult_j * cnt_r for d_r, cnt_r in alt_rank_counts[r_j].items()}
                    assert k_hist_j == exp_hist_j
                    assert set(k_hist_j.keys()) == set(range(r_j % 2, r_j + 1, 2))
                    joint_cases += 1
    assert joint_cases == 548

    for S1, S2 in [({0, 1}, {1, 2}), ({0}, {1}), ({0, 1, 2}, {0, 1, 2}), ({0, 1}, {0}), ({0}, {0})]:
        I_w = S1 & S2
        A_w = S1 - S2
        B_w = S2 - S1
        nu, alpha, beta = len(I_w), len(A_w), len(B_w)
        mu_u = nu + alpha + beta
        seen_k = set()
        seen_rB = set()
        seen_k_u1id = set()
        img_full = set()
        for M2 in alts3:
            P2_anf = {(1 << i) | (1 << j): 1 for i in range(q) for j in range(i + 1, q) if M2[i][j]}
            I_list = sorted(I_w)
            M2_II = [[M2[i][j] for j in I_list] for i in I_list]
            pred_rB = alpha + beta + rank_f2(M2_II)
            for M1 in alts3:
                P1_anf = {(1 << i) | (1 << j): 1 for i in range(q) for j in range(i + 1, q) if M1[i][j]}
                G_symp = matmul_f2(symp_U(M1, q), matmul_f2(symp_H(S1, q), matmul_f2(symp_U(M2, q), symp_H(S2, q))))
                B_blk = [row[q:] for row in G_symp[:q]]
                D_blk = [row[q:] for row in G_symp[q:]]
                assert rank_f2(B_blk) == pred_rB
                pred_k = q - rank_f2(D_blk)
                W_mat = matmul_int(
                    phase_gate_mat(0, P1_anf, q),
                    matmul_int(hadamard_S_mat(S1, q), matmul_int(phase_gate_mat(0, P2_anf, q), hadamard_S_mat(S2, q))),
                )
                K_mat = dense_weyl_chart(W_mat, q)
                nz_col0 = sum(1 for u in range(1 << q) if K_mat[u][0] != 0)
                assert nz_col0 == (1 << (q - pred_k))
                seen_k.add(pred_k)
                seen_rB.add(pred_rB)
                if M1 == [[0] * q for _ in range(q)]:
                    seen_k_u1id.add(pred_k)
                if S1 == {0, 1, 2} and S2 == {0, 1, 2}:
                    for M3 in alts3:
                        G3 = matmul_f2(G_symp, symp_U(M3, q))
                        img_full.add(tuple(tuple(r) for r in G3))
        expected_k = {k for k in range(mu_u + 1) if (k - (alpha + beta)) % 2 == 0}
        expected_rB = {alpha + beta + 2 * s for s in range(nu // 2 + 1)}
        expected_k_u1id = {k for k in range(alpha, alpha + beta + 1) if (k - (alpha + beta)) % 2 == 0}
        assert seen_k == expected_k and seen_rB == expected_rB and seen_k_u1id == expected_k_u1id
        if S1 == {0, 1, 2} and S2 == {0, 1, 2}:
            pred_img = sum(
                1 << (2 * (q * (q - 1) // 2) - ((q - rank_f2(M2)) * (q - rank_f2(M2) - 1) // 2))
                for M2 in alts3
            )
            assert len(img_full) == pred_img == 456

    def run_interior_recovery(
        q: int,
        S1: set[int],
        S2: set[int],
        t: int,
        a1: int,
        P1_lin: dict[int, int],
        a2: int,
        P2: dict[int, int],
        a3: int,
        P3: dict[int, int],
    ) -> tuple[int, int]:
        b1_grad = sum(P1_lin.get(1 << i, 0) << i for i in range(q))
        c1_const = P1_lin.get(0, 0)

        def oracle(u: int, x: int) -> int:
            uq = u ^ b1_grad
            xq = x ^ a3
            s_out = c1_const ^ poppar(uq & a1) ^ poppar(b1_grad & xq) ^ eval_anf(P3, xq) ^ poppar(u & a3)
            return pm1(s_out) * prop_chart_eval(q, S1, S2, a1, P1_lin, a2, P2, a3, P3, uq, xq)

        I_w = sorted(S1 & S2)
        A_w = sorted(S1 - S2)
        B_w = sorted(S2 - S1)
        Z_w = sorted(set(range(q)) - (S1 | S2))
        nu, alpha, beta, zeta = len(I_w), len(A_w), len(B_w), len(Z_w)

        def pack_w(idx_bits: int, wires: list[int]) -> int:
            out = 0
            for j, w in enumerate(wires):
                if (idx_bits >> j) & 1:
                    out |= 1 << w
            return out

        nz_dim = q - beta

        def unpack_z(z_val: int) -> tuple[int, int, int]:
            uI = sum((((z_val >> j) & 1) << I_w[j]) for j in range(nu))
            xA = sum((((z_val >> (nu + j)) & 1) << A_w[j]) for j in range(alpha))
            xZ = sum((((z_val >> (nu + alpha + j)) & 1) << Z_w[j]) for j in range(zeta))
            return uI, xA, xZ

        z_masks_t = low_weight_masks(nz_dim, t)
        pred_queries = 0
        resp_slices: dict[tuple[int, int, int], int] = {}
        resp_shifts: dict[tuple[int, int], dict[int, int]] = {}
        for gA_idx in range(1 << alpha):
            gA = pack_w(gA_idx, A_w)
            for gB_idx in range(1 << beta):
                gB = pack_w(gB_idx, B_w)
                for zv in z_masks_t:
                    uI, xA, xZ = unpack_z(zv)
                    resp_slices[(gA, gB, zv)] = oracle(uI | (xA ^ gA) | gB, xA | xZ)
                    pred_queries += 1
                sh_map: dict[int, int] = {}
                for w in I_w:
                    sh_map[w] = oracle(gA | gB, 1 << w)
                    pred_queries += 1
                for w in Z_w:
                    sh_map[w] = oracle(gA | gB | (1 << w), 0)
                    pred_queries += 1
                for w in B_w:
                    sh_map[w] = oracle(gA | (gB ^ (1 << w)), 1 << w)
                    pred_queries += 1
                resp_shifts[(gA, gB)] = sh_map
        assert pred_queries == (1 << (alpha + beta)) * ((q - alpha) + rm_dim(t, nz_dim))

        gA_star, gB_star = next(
            (pack_w(gA_idx, A_w), pack_w(gB_idx, B_w))
            for gA_idx in range(1 << alpha)
            for gB_idx in range(1 << beta)
            if resp_slices[(pack_w(gA_idx, A_w), pack_w(gB_idx, B_w), 0)] != 0
        )
        base_sgn = 0 if resp_slices[(gA_star, gB_star, 0)] > 0 else 1
        rec_a2 = gA_star
        for w in I_w:
            if (0 if resp_shifts[(gA_star, gB_star)][w] > 0 else 1) ^ base_sgn:
                rec_a2 |= 1 << w
        for w in Z_w:
            if (0 if resp_shifts[(gA_star, gB_star)][w] > 0 else 1) ^ base_sgn:
                rec_a2 |= 1 << w
        for w in B_w:
            gBw = (gB_star >> w) & 1
            diff_bit = (0 if resp_shifts[(gA_star, gB_star)][w] > 0 else 1) ^ base_sgn
            if diff_bit ^ gBw ^ 1:
                rec_a2 |= 1 << w
        assert rec_a2 == a2

        # [C17] Predetermined phase decoder strictly from resp_slices and rec_a2 (full truth-table check)
        rec_a2I_pr = rec_a2 & sum(1 << w for w in I_w)
        rec_a2B_pr = rec_a2 & sum(1 << w for w in B_w)
        pred_ball_vals: dict[int, dict[int, int]] = {yB_idx: {} for yB_idx in range(1 << beta)}
        for zv in z_masks_t:
            _, xA, _ = unpack_z(zv)
            for yB_idx in range(1 << beta):
                yB = pack_w(yB_idx, B_w)
                w_sum = 0
                for gB_idx in range(1 << beta):
                    gB = pack_w(gB_idx, B_w)
                    pref = poppar(rec_a2B_pr & gB) ^ poppar((xA ^ gA_star) & xA)
                    unchirped = pm1(pref) * resp_slices[(gA_star, gB, zv)]
                    w_sum += unchirped * pm1(poppar(gB & yB))
                assert abs(w_sum) == (1 << (nu + alpha + beta))
                pred_ball_vals[yB_idx][zv] = 0 if w_sum > 0 else 1
        pred_P2_anf = {
            yB_idx: moebius_from_ball(pred_ball_vals[yB_idx], z_masks_t)
            for yB_idx in range(1 << beta)
        }
        for x_full in range(1 << q):
            yI_val = x_full & sum(1 << w for w in I_w)
            uI_val = yI_val ^ rec_a2I_pr
            xA_val = x_full & sum(1 << w for w in A_w)
            xZ_val = x_full & sum(1 << w for w in Z_w)
            zv_val = 0
            for j, w in enumerate(I_w):
                if (uI_val >> w) & 1:
                    zv_val |= 1 << j
            for j, w in enumerate(A_w):
                if (xA_val >> w) & 1:
                    zv_val |= 1 << (nu + j)
            for j, w in enumerate(Z_w):
                if (xZ_val >> w) & 1:
                    zv_val |= 1 << (nu + alpha + j)
            yB_val = x_full & sum(1 << w for w in B_w)
            yB_idx = sum((((yB_val >> w) & 1) << j) for j, w in enumerate(B_w))
            assert eval_anf(pred_P2_anf[yB_idx], zv_val) == eval_anf(P2, x_full)

        adapt_queries = 0
        found_gA = None
        slice0_vals: dict[int, int] = {}
        for gA_idx in range(1 << alpha):
            gA = pack_w(gA_idx, A_w)
            is_last = gA_idx == (1 << alpha) - 1
            if is_last and found_gA is None:
                found_gA = gA
            cur_vals = {}
            any_nz = False
            for gB_idx in range(1 << beta):
                gB = pack_w(gB_idx, B_w)
                val = oracle(gA | gB, 0)
                adapt_queries += 1
                cur_vals[gB] = val
                if val != 0:
                    any_nz = True
            if any_nz:
                found_gA = gA
                slice0_vals = cur_vals
                break
        assert found_gA == a2 & sum(1 << w for w in A_w)
        gB_star_ad = next(gB for gB, val in slice0_vals.items() if val != 0)
        base_sgn_ad = 0 if slice0_vals[gB_star_ad] > 0 else 1
        rec_a2_ad = found_gA
        for w in I_w:
            v = oracle(found_gA | gB_star_ad, 1 << w)
            adapt_queries += 1
            if (0 if v > 0 else 1) ^ base_sgn_ad:
                rec_a2_ad |= 1 << w
        for w in Z_w:
            v = oracle(found_gA | gB_star_ad | (1 << w), 0)
            adapt_queries += 1
            if (0 if v > 0 else 1) ^ base_sgn_ad:
                rec_a2_ad |= 1 << w
        for w in B_w:
            v = oracle(found_gA | (gB_star_ad ^ (1 << w)), 1 << w)
            adapt_queries += 1
            gBw = (gB_star_ad >> w) & 1
            if (0 if v > 0 else 1) ^ base_sgn_ad ^ gBw ^ 1:
                rec_a2_ad |= 1 << w
        assert rec_a2_ad == a2

        z_masks_tm1 = low_weight_masks(nz_dim, t - 1)
        low_ball_vals: dict[int, dict[int, int]] = {yB_idx: {} for yB_idx in range(1 << beta)}
        rec_a2I_ad = rec_a2_ad & sum(1 << w for w in I_w)
        rec_a2B_ad = rec_a2_ad & sum(1 << w for w in B_w)
        for zv in z_masks_tm1:
            uI, xA, xZ = unpack_z(zv)
            if zv == 0:
                gB_vals = slice0_vals
            else:
                gB_vals = {}
                for gB_idx in range(1 << beta):
                    gB = pack_w(gB_idx, B_w)
                    gB_vals[gB] = oracle(uI | (xA ^ found_gA) | gB, xA | xZ)
                    adapt_queries += 1
            for yB_idx in range(1 << beta):
                yB = pack_w(yB_idx, B_w)
                w_sum = 0
                for gB_idx in range(1 << beta):
                    gB = pack_w(gB_idx, B_w)
                    pref = poppar(rec_a2B_ad & gB) ^ poppar((xA ^ found_gA) & xA)
                    unchirped = pm1(pref) * gB_vals[gB]
                    w_sum += unchirped * pm1(poppar(gB & yB))
                assert abs(w_sum) == (1 << (nu + alpha + beta))
                low_ball_vals[yB_idx][zv] = 0 if w_sum > 0 else 1

        P_tilde_anf: dict[int, dict[int, int]] = {}
        R_tilde_ball = low_ball_vals[0]
        for yB_idx in range(1 << beta):
            diff_ball = {zv: low_ball_vals[yB_idx][zv] ^ R_tilde_ball[zv] for zv in z_masks_tm1}
            P_tilde_anf[yB_idx] = moebius_from_ball(diff_ball, z_masks_tm1)

        for zv in z_masks_t:
            if zv.bit_count() != t:
                continue
            uI, xA, xZ = unpack_z(zv)
            gB_star_z = None
            known_ws = 0
            pt_vals = [eval_anf(P_tilde_anf[yB_idx], zv) for yB_idx in range(1 << beta)]
            for gB_idx in range(1 << beta):
                gB = pack_w(gB_idx, B_w)
                ws = sum(pm1(pt_vals[yB_idx] ^ poppar(gB & pack_w(yB_idx, B_w))) for yB_idx in range(1 << beta))
                if ws != 0:
                    gB_star_z = gB
                    known_ws = ws
                    break
            assert gB_star_z is not None
            ans = oracle(uI | (xA ^ found_gA) | gB_star_z, xA | xZ)
            adapt_queries += 1
            pref = poppar(rec_a2B_ad & gB_star_z) ^ poppar((xA ^ found_gA) & xA)
            unchirped = pm1(pref) * ans
            R_tilde_ball[zv] = 0 if (unchirped * known_ws > 0) else 1

        R_tilde_anf = moebius_from_ball(R_tilde_ball, z_masks_t)
        for x_full in range(1 << q):
            yI_val = x_full & sum(1 << w for w in I_w)
            uI_val = yI_val ^ rec_a2I_ad
            xA_val = x_full & sum(1 << w for w in A_w)
            xZ_val = x_full & sum(1 << w for w in Z_w)
            zv_val = 0
            for j, w in enumerate(I_w):
                if (uI_val >> w) & 1:
                    zv_val |= 1 << j
            for j, w in enumerate(A_w):
                if (xA_val >> w) & 1:
                    zv_val |= 1 << (nu + j)
            for j, w in enumerate(Z_w):
                if (xZ_val >> w) & 1:
                    zv_val |= 1 << (nu + alpha + j)
            yB_val = x_full & sum(1 << w for w in B_w)
            yB_idx = sum((((yB_val >> w) & 1) << j) for j, w in enumerate(B_w))
            rec_bit = eval_anf(R_tilde_anf, zv_val) ^ eval_anf(P_tilde_anf[yB_idx], zv_val)
            assert rec_bit == eval_anf(P2, x_full)
        max_ad = (
            (q - alpha)
            + rm_dim(t, nz_dim)
            + ((1 << beta) - 1) * rm_dim(t - 1, nz_dim)
            + ((1 << alpha) - 1) * (1 << beta)
        )
        assert adapt_queries <= max_ad
        return pred_queries, adapt_queries

    interior_cases = [
        (3, {0}, {0}, 2),
        (3, {0}, {1}, 2),
        (4, {0, 1}, {1, 2}, 2),
        (5, {0, 1}, {2, 3}, 2),
        (6, {0, 1, 2}, {1, 2, 3}, 3),
        (7, {0}, {1, 2}, 1),
    ]
    for q_c, S1_c, S2_c, t_c in interior_cases:
        masks_t = low_weight_masks(q_c, t_c)
        masks_1 = low_weight_masks(q_c, 1)
        for _ in range(4):
            a1 = rng.randrange(1 << q_c)
            P1 = {m: 1 for m in masks_1 if rng.randrange(2)}
            a2 = rng.randrange(1 << q_c)
            P2 = {m: 1 for m in masks_t if rng.randrange(2)}
            a3 = rng.randrange(1 << q_c)
            P3 = {m: 1 for m in masks_t if rng.randrange(2)}
            run_interior_recovery(q_c, S1_c, S2_c, t_c, a1, P1, a2, P2, a3, P3)

    # [U3] Right-anchored single-wire S1=S2={r} all-degree t >= 1 predetermined optimal recovery
    # Exact formula: Q_ad* = Q_na* = D_{t, q-1} + 2 D_{t-1, q-1} + (q - 1)
    def verify_singlewire_all_t(q_r: int, t_r: int, n_inst: int) -> int:
        r = 0
        n_z = q_r - 1
        Z_w = list(range(1, q_r))
        R_masks = low_weight_masks(n_z, t_r)
        B_masks = low_weight_masks(n_z, t_r - 1)
        C_masks = [m for m in B_masks if m != 0]
        exp_q = rm_dim(t_r, n_z) + 2 * rm_dim(t_r - 1, n_z) + n_z
        assert exp_q == (q_r - 1) + 2 * rm_dim(t_r, q_r) - rm_dim(t_r, n_z)
        if t_r == 2:
            assert exp_q == rm_dim(2, q_r) + 2 * q_r - 1
        for _ in range(n_inst):
            c_anf = {m: 1 for m in C_masks if rng.randrange(2)}
            a2 = rng.randrange(1 << q_r)
            d_anf = {m: 1 for m in B_masks if rng.randrange(2)}
            R2_anf = {m: 1 for m in R_masks if rng.randrange(2)}
            P1_star = {1 | (m << 1): 1 for m in c_anf}
            P2_full = {m << 1: 1 for m in R2_anf}
            for m in d_anf:
                P2_full[1 | (m << 1)] = 1

            def eval_S(u: int, x: int) -> int:
                val = prop_chart_eval(q_r, {r}, {r}, 0, P1_star, a2, P2_full, 0, {}, u, x)
                assert abs(val) == 2
                return 0 if val > 0 else 1

            used: set[tuple[int, int]] = set()

            def probe(u: int, x: int) -> int:
                assert (u, x) not in used
                used.add((u, x))
                return eval_S(u, x)

            s000 = {mZ: probe(0, mZ << 1) for mZ in R_masks}
            b_ball = {mZ: probe(0, 1 | (mZ << 1)) ^ s000[mZ] for mZ in B_masks}
            d_ball = {mZ: probe(1, mZ << 1) ^ s000[mZ] for mZ in B_masks}
            rec_a2Z = 0
            for j in range(n_z):
                if probe(1 << Z_w[j], 0) ^ s000[0]:
                    rec_a2Z |= 1 << j
            assert len(used) == exp_q

            b_anf = moebius_from_ball(b_ball, B_masks)
            rec_d_anf = moebius_from_ball(d_ball, B_masks)
            rec_a2r = eval_anf(b_anf, rec_a2Z)
            assert rec_d_anf == d_anf and ((rec_a2Z << 1) | rec_a2r) == a2
            for z in range(1 << n_z):
                assert (eval_anf(b_anf, z ^ rec_a2Z) ^ rec_a2r) == eval_anf(c_anf, z)
            R2_ball = {mZ: s000[mZ] ^ (eval_anf(b_anf, mZ) & eval_anf(rec_d_anf, mZ)) for mZ in R_masks}
            assert moebius_from_ball(R2_ball, R_masks) == R2_anf
        return n_inst

    sw_t2_cnt = 0
    for q_r in range(1, 8):
        sw_t2_cnt += verify_singlewire_all_t(q_r, 2, 5)
    assert sw_t2_cnt == 35
    sw_allt_cnt = 0
    for q_r in range(1, 6):
        for t_r in range(1, 5):
            sw_allt_cnt += verify_singlewire_all_t(q_r, t_r, 5)
    assert sw_allt_cnt == 100

    # [C12]/[U1] Exhaustive q=2, t=2, S1={0,1} across ALL 4 second seams S2 in {empty, {0}, {1}, {0,1}}
    G2_2 = gen_Gt(2, 2)
    assert len(G2_2) == 64
    H01_mat = hadamard_S_mat({0, 1}, 2)
    s2_specs = [
        (frozenset(), [-4, -2, 0, 2, 4], 7, 16, 1, 0xFFFF),
        (frozenset({0}), [-4, 0, 4], 6, 10, 480, 0x565F),
        (frozenset({1}), [-4, 0, 4], 6, 10, 480, 0x336F),
        (frozenset({0, 1}), [-8, -4, 0, 4, 8], 7, 12, 248, 0x1BFF),
    ]
    charts_by_s2: dict[frozenset[int], list[tuple[int, ...]]] = {}
    for S2_set, exp_vals, exp_ad, exp_na, exp_opt_cnt, exp_mask in s2_specs:
        H2_mat = hadamard_S_mat(set(S2_set), 2)
        charts_map: dict[tuple[int, ...], int] = {}
        for _, _, M1 in G2_2:
            L_mat = matmul_int(M1, H01_mat)
            for _, _, M2 in G2_2:
                W_mat = matmul_int(L_mat, matmul_int(M2, H2_mat))
                K_flat = tuple(v for row in dense_weyl_chart(W_mat, 2) for v in row)
                charts_map[K_flat] = charts_map.get(K_flat, 0) + 1
        assert len(charts_map) == 128 and set(charts_map.values()) == {32}
        keys_s2 = sorted(charts_map.keys())
        charts_by_s2[S2_set] = keys_s2
        assert sorted({v for ch in keys_s2 for v in ch}) == exp_vals

        memo_s2: dict[tuple[int, ...], int] = {}

        def min_adapt_s2(idxs: tuple[int, ...]) -> int:
            if len(idxs) <= 1:
                return 0
            if idxs in memo_s2:
                return memo_s2[idxs]
            best = 99
            for coord in range(16):
                buckets: dict[int, list[int]] = {}
                for i in idxs:
                    buckets.setdefault(keys_s2[i][coord], []).append(i)
                if len(buckets) <= 1:
                    continue
                worst = 0
                for b in buckets.values():
                    d = min_adapt_s2(tuple(b))
                    if d > worst:
                        worst = d
                    if 1 + worst >= best:
                        break
                if 1 + worst < best:
                    best = 1 + worst
            memo_s2[idxs] = best
            return best

        assert min_adapt_s2(tuple(range(128))) == exp_ad

        na_found = None
        opt_cnt = 0
        for Q_sz in range(exp_ad, 17):
            cnt_sz = 0
            for comb in itertools.combinations(range(16), Q_sz):
                if len({tuple(keys_s2[i][c] for c in comb) for i in range(128)}) == 128:
                    cnt_sz += 1
            if cnt_sz > 0:
                na_found = Q_sz
                opt_cnt = cnt_sz
                break
        assert na_found == exp_na and opt_cnt == exp_opt_cnt
        mask_coords = [c for c in range(16) if (exp_mask >> c) & 1]
        assert len(mask_coords) == exp_na
        assert len({tuple(keys_s2[i][c] for c in mask_coords) for i in range(128)}) == 128

    # Verify the 6 binary-valued lower-bound subfamilies ([U1])
    for S2_set, exp_n_supp, exp_slen, exp_scnt, exp_svals in [
        (frozenset(), 4, 4, 16, {-4, 4}),
        (frozenset({0}), 2, 8, 32, {-4, 4}),
        (frozenset({0, 1}), 4, 4, 8, {-8, 8}),
    ]:
        by_supp: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
        for ch in charts_by_s2[S2_set]:
            supp = tuple(i for i in range(16) if ch[i] != 0)
            by_supp.setdefault(supp, []).append(ch)
        sel = {s: lst for s, lst in by_supp.items() if len(s) == exp_slen and len(lst) == exp_scnt}
        assert len(sel) == exp_n_supp
        assert len(set().union(*sel.keys())) == 16 and sum(len(s) for s in sel) == 16
        for s, lst in sel.items():
            assert {ch[i] for ch in lst for i in s} == exp_svals
        if S2_set == frozenset({0, 1}):
            full16 = [lst for s, lst in by_supp.items() if len(s) == 16]
            assert len(full16) == 1 and len(full16[0]) == 96
            assert {v for ch in full16[0] for v in ch} == {-4, 4}

    # Verify explicit 4-branch depth-6 adaptive tree for S2={0} separates 128/128 charts ([U1])
    tree_transcripts = set()
    for ch in charts_by_s2[frozenset({0})]:
        if ch[0] != 0:
            tr = ("B1", tuple(ch[p] for p in (0, 1, 4, 9, 10, 15)))
        elif ch[2] == 0:
            tr = ("B2", tuple(ch[p] for p in (0, 2, 1, 3, 5, 8)))
        elif ch[3] == 0:
            tr = ("B3", tuple(ch[p] for p in (0, 2, 3, 1, 5, 8)))
        else:
            tr = ("B4", tuple(ch[p] for p in (0, 2, 3, 6, 8, 12)))
        assert len(tr[1]) == 6
        tree_transcripts.add(tr)
    assert len(tree_transcripts) == 128

    # Pauli left-action sign check at q=3 (Remark 4.2)
    H_r1 = hadamard_S_mat({0, 1}, 3)
    H_r2 = hadamard_S_mat({1, 2}, 3)
    U2_rem = phase_gate_mat(0b011, {0b011: 1, 0b101: 1, 0b001: 1}, 3)
    T_rem = matmul_int(H_r1, matmul_int(U2_rem, H_r2))
    KT_rem = dense_weyl_chart(T_rem, 3)
    for ell0 in (0, 1):
        for a1 in range(8):
            for b1 in range(8):
                anf_u1 = {1 << i: 1 for i in range(3) if (b1 >> i) & 1}
                if ell0:
                    anf_u1[0] = 1
                U1_rem = phase_gate_mat(a1, anf_u1, 3)
                KU1T = dense_weyl_chart(matmul_int(U1_rem, T_rem), 3)
                for u in range(8):
                    for x in range(8):
                        exp_sgn = pm1(ell0 ^ poppar(u & a1) ^ poppar(b1 & x))
                        assert KU1T[u][x] == exp_sgn * KT_rem[u ^ b1][x]
                anf_zx = {1 << i: 1 for i in range(3) if (b1 >> i) & 1}
                if ell0 ^ poppar(a1 & b1):
                    anf_zx[0] = 1
                U1_zx = phase_gate_mat(a1, anf_zx, 3)
                KZXT = dense_weyl_chart(matmul_int(U1_zx, T_rem), 3)
                for u in range(8):
                    for x in range(8):
                        exp_sgn = pm1(ell0 ^ poppar((u ^ b1) & a1) ^ poppar(b1 & x))
                        assert KZXT[u][x] == exp_sgn * KT_rem[u ^ b1][x]

    print(
        f"[PASS] Two-Seam Bruhat & Queries: exact chart expansion ({checked_entries} dense/formula entries) "
        f"& Pauli left-action sign (128x2x64), Bruhat double cosets q=2..4 & joint (r,k) law ({joint_cases} cases q=1..3, q=3 image=456<40320), "
        f"full-table interior recovery (pred+adapt, 6 configs x 4 seeded instances, q=3..7), "
        f"single-wire all-t D_{{t,q-1}}+2D_{{t-1,q-1}}+q-1 ({sw_t2_cnt} t=2 q=1..7 + {sw_allt_cnt} t=1..4 q=1..5) "
        f"& q=2 all-4-S2 minimax DP ((7,16)/(6,10)/(6,10)/(7,12), masks 1/480/480/248, depth-6 tree 128/128)."
    )


if __name__ == "__main__":
    main()
