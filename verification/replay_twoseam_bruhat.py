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
        a2I = a2 & sum(1 << w for w in I_w)
        a2B = a2 & sum(1 << w for w in B_w)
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
                    pref = poppar(a2B & gB) ^ poppar((xA ^ found_gA) & xA)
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
            pref = poppar(a2B & gB_star_z) ^ poppar((xA ^ found_gA) & xA)
            unchirped = pm1(pref) * ans
            R_tilde_ball[zv] = 0 if (unchirped * known_ws > 0) else 1

        R_tilde_anf = moebius_from_ball(R_tilde_ball, z_masks_t)
        test_xs = list(range(1 << q)) if q <= 5 else [rng.randrange(1 << q) for _ in range(30)]
        for x_full in test_xs:
            yI_val = x_full & sum(1 << w for w in I_w)
            uI_val = yI_val ^ a2I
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

    # Right-anchored single-wire S1=S2={r}, t=2 predetermined optimal recovery (q=1..7)
    for q_r in range(1, 8):
        r = 0
        Z_w = list(range(1, q_r))
        for _ in range(5):
            c1 = [rng.randrange(2) for _ in Z_w]
            a2 = rng.randrange(1 << q_r)
            d0 = rng.randrange(2)
            d1 = [rng.randrange(2) for _ in Z_w]
            R2_masks = low_weight_masks(q_r - 1, 2)
            R2_anf = {m: 1 for m in R2_masks if rng.randrange(2)}
            P1_star = {1 | (1 << Z_w[j]): 1 for j, bit in enumerate(c1) if bit}
            P2_full = {m << 1: bit for m, bit in R2_anf.items()}
            if d0:
                P2_full[1] = 1
            for j, bit in enumerate(d1):
                if bit:
                    P2_full[1 | (1 << Z_w[j])] = 1

            def eval_S(u: int, x: int) -> int:
                val = prop_chart_eval(q_r, {r}, {r}, 0, P1_star, a2, P2_full, 0, {}, u, x)
                assert abs(val) == 2
                return 0 if val > 0 else 1

            q_cnt = 0
            s000 = {}
            for mZ in R2_masks:
                s000[mZ] = eval_S(0, mZ << 1)
                q_cnt += 1
            s001_0 = eval_S(0, 1)
            q_cnt += 1
            s001_e = []
            for j in range(q_r - 1):
                s001_e.append(eval_S(0, 1 | (1 << Z_w[j])))
                q_cnt += 1
            s100_0 = eval_S(1, 0)
            q_cnt += 1
            s100_e = []
            for j in range(q_r - 1):
                s100_e.append(eval_S(1, 1 << Z_w[j]))
                q_cnt += 1
            rec_a2Z = 0
            for j in range(q_r - 1):
                bit = eval_S(1 << Z_w[j], 0) ^ s000[0]
                q_cnt += 1
                if bit:
                    rec_a2Z |= 1 << j
            assert q_cnt == rm_dim(2, q_r) + 2 * q_r - 1

            rec_c1 = [s001_e[j] ^ s000[1 << j] ^ s001_0 ^ s000[0] for j in range(q_r - 1)]
            rec_d0 = s100_0 ^ s000[0]
            rec_d1 = [s100_e[j] ^ s000[1 << j] ^ rec_d0 for j in range(q_r - 1)]
            rec_a2r = (s001_0 ^ s000[0]) ^ sum(rec_c1[j] & ((rec_a2Z >> j) & 1) for j in range(q_r - 1)) & 1
            assert rec_c1 == c1 and rec_d0 == d0 and rec_d1 == d1 and ((rec_a2Z << 1) | rec_a2r) == a2

            R2_ball = {}
            for mZ in R2_masks:
                c1_term = sum(rec_c1[j] & (((mZ ^ rec_a2Z) >> j) & 1) for j in range(q_r - 1)) & 1
                d_term = (rec_d0 ^ sum(rec_d1[j] & ((mZ >> j) & 1) for j in range(q_r - 1))) & 1
                R2_ball[mZ] = s000[mZ] ^ ((rec_a2r ^ c1_term) & d_term)
            assert moebius_from_ball(R2_ball, R2_masks) == R2_anf

    # Exhaustive q=2, t=2, S1={0,1}, S2={0} amplitude compression (Q_adapt*=6 < 7, Q_nonadapt*=10)
    G2_2 = gen_Gt(2, 2)
    H01_mat = hadamard_S_mat({0, 1}, 2)
    H0_mat = hadamard_S_mat({0}, 2)
    charts_24 = {}
    for CZ1 in [{}, {0b11: 1}]:
        L_mat = matmul_int(phase_gate_mat(0, CZ1, 2), H01_mat)
        for _, _, M2 in G2_2:
            W_mat = matmul_int(L_mat, matmul_int(M2, H0_mat))
            K_flat = tuple(v for row in dense_weyl_chart(W_mat, 2) for v in row)
            charts_24[K_flat] = charts_24.get(K_flat, 0) + 1
    assert len(charts_24) == 128 and set(charts_24.values()) == {1}
    keys_24 = list(charts_24.keys())
    memo_24: dict[tuple[int, ...], int] = {}

    def min_adapt_24(idxs: tuple[int, ...]) -> int:
        if len(idxs) <= 1:
            return 0
        if idxs in memo_24:
            return memo_24[idxs]
        best = 99
        for coord in range(16):
            buckets: dict[int, list[int]] = {}
            for i in idxs:
                buckets.setdefault(keys_24[i][coord], []).append(i)
            if len(buckets) <= 1:
                continue
            worst = 0
            for b in buckets.values():
                if len(b) == len(idxs):
                    worst = 99
                    break
                d = min_adapt_24(tuple(b))
                if d > worst:
                    worst = d
                if 1 + worst >= best:
                    break
            if 1 + worst < best:
                best = 1 + worst
        memo_24[idxs] = best
        return best

    assert min_adapt_24(tuple(range(128))) == 6
    na_24 = None
    for Q_sz in range(6, 17):
        for comb in itertools.combinations(range(16), Q_sz):
            if len({tuple(keys_24[i][c] for c in comb) for i in range(128)}) == 128:
                na_24 = Q_sz
                break
        if na_24 is not None:
            break
    assert na_24 == 10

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
        f"& Pauli left-action sign, Bruhat double cosets q=2..4 & q=3 codimensions/image=456, "
        f"interior recovery (6 configurations x 4 seeded instances, q=3..7), single-wire t=2 D_{{2,q}}+2q-1 (5 seeded instances per q=1..7) & q=2 compression (6<7, na=10)."
    )


if __name__ == "__main__":
    main()
